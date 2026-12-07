import ForShor.ShorVerification.Model.Precision.Halving

/-!
# The decay of the semiclassical circuit, round by round

`Halving.lean` shows that one readout round divides a modulus bound by two, given that the
round's second Hadamard acts on a `QDisjoint` qubit. This file carries that through the
branch tree of `evalMR`: after `t` rounds every branch of the run has every amplitude below
`M / 2^t`, and under truncation toward zero every branch is exactly zero once that drops
below one grid step.

## The shape of a round

`evalMR` indexes a state family by the measurement record. The four unitary steps of a round
act inside one branch, and the final measure-and-reset sends branch `rec` to a function of
branch `rec.dropLast`. So the induction relates round `t + 1` at `rec` to round `t` at
`rec.dropLast`, and the feed-forward angle of the round is the one of `rec.dropLast`.

`roundPre` names the state the second Hadamard acts on. The disjointness that the halving
needs is a property of that state, so it appears here as the hypothesis `RoundDisjoint`.
`Orbit.lean` is what discharges it for a concrete circuit, and
`Orbit.pow_mod_ne_of_msb_oddPart` is the form that ForShor's own multiplier order needs.

## The results

* `fresh_measureResetBranch`: a reset leaves the control qubit at zero, so the next round's
  first Hadamard again acts on a fresh qubit. This is what makes the induction close.
* `ampAbs_round_branch`: one round on one branch, from `M` to `M / 2`.
* `ampAbs_readoutRounds`: after `t` rounds every branch is bounded by `M / 2^t`.
* `evalMR_eq_zero_of_ampAbs_lt`: under truncation, a branch bounded below one grid step is
  the zero vector.
* `truncated_readoutRounds_eq_zero`: so every branch of the rounded run dies once
  `M / 2^t` falls below `2^-b`.

## What this does and does not settle

Together with `Orbit.lean` this gives the decay for as long as the disjointness holds, which
is about `log₂ r` rounds, so the modulus reaches about `1/r`. The floor therefore kills the
circuit when the order exceeds about `2^b`, as Part L of `PRECISION.md` records. The
remaining gap is not the induction but the bookkeeping that discharges `RoundDisjoint` for
ForShor's circuit: tracking, separately for each value of the control qubit, which residues
the data register can hold.
-/

namespace Shor
namespace Model
namespace Precision

open Classical

/-! ## A reset makes the control fresh -/

/-- **A reset leaves the control at zero.** -/
theorem fresh_measureResetBranch (c : ℕ) (o : Bool) (φ : State) :
    Fresh c (measureResetBranch (qs := qs) c o φ) := by
  unfold measureResetBranch
  split_ifs with ho
  · intro β hβ
    show β c = false
    have hx : evalG (Gate.X c) (MeasureClass.measProj (qs := qs) (qubitReg c) 1 φ) = _ := rfl
    rw [show (qs.eval (Gate.X c) (MeasureClass.measProj (qs := qs) (qubitReg c) 1 φ))
      = Model.permLift (xPerm c) (Model.measFilter (qubitReg c) 1 φ) from rfl] at hβ
    rw [Finsupp.mem_support_iff, permLift_apply] at hβ
    have hmem : (xPerm c).symm β ∈ (Model.measFilter (qubitReg c) 1 φ).support :=
      Finsupp.mem_support_iff.mpr hβ
    have hbit : mToNat (qubitReg c) ((xPerm c).symm β) = 1 := by
      by_contra hne
      rw [Finsupp.mem_support_iff, measFilter_apply, ite_eq_right hne] at hmem
      exact hmem rfl
    rw [mToNat_qubitReg] at hbit
    have hval : ((xPerm c).symm β) c = true := by
      by_contra hfalse
      rw [Bool.not_eq_true] at hfalse
      rw [hfalse] at hbit
      exact absurd hbit (by norm_num)
    have hsymm : (xPerm c).symm β = xBasis c β := rfl
    rw [hsymm, xBasis_eq, Function.update_self] at hval
    rw [← Bool.not_eq_true, ← hval]
    simp
  · intro β hβ
    show β c = false
    rw [show (MeasureClass.measProj (qs := qs) (qubitReg c) 0 φ)
      = Model.measFilter (qubitReg c) 0 φ from rfl] at hβ
    have hbit : mToNat (qubitReg c) β = 0 := by
      by_contra hne
      rw [Finsupp.mem_support_iff, measFilter_apply, ite_eq_right hne] at hβ
      exact hβ rfl
    rw [mToNat_qubitReg] at hbit
    by_contra hfalse
    rw [Bool.not_eq_false] at hfalse
    rw [hfalse] at hbit
    exact absurd hbit (by norm_num)

/-! ## One round on one branch -/

/-- The controlled multiplier and the feed-forward phase of round `j`, in branch `rec`. -/
noncomputable def roundMid (R : State → State) (c : ℕ) (U : ℕ → Gate) (j : ℕ) (rec : Record)
    (φ : State) : State :=
  R (evalLG (LowGate.Phase c (ffAngle j rec)) (evalR R (U j) φ))

/-- The state the second Hadamard of round `j` acts on, in branch `rec`. -/
noncomputable def roundPre (R : State → State) (c : ℕ) (U : ℕ → Gate) (j : ℕ) (rec : Record)
    (φ : State) : State :=
  roundMid R c U j rec (evalR R (Gate.H c) φ)

/-- `R` and the gates of a round all keep a modulus bound. -/
structure RoundOK (R : State → State) (U : ℕ → Gate) : Prop where
  ramp : ∀ (M : ℝ) (φ : State), AmpAbs M φ → AmpAbs M (R φ)
  rfresh : ∀ (q : ℕ) (φ : State), Fresh q φ → Fresh q (R φ)
  uamp : ∀ (j : ℕ) (M : ℝ) (φ : State), AmpAbs M φ → AmpAbs M (evalR R (U j) φ)

theorem RoundOK.mid_amp {R : State → State} {U : ℕ → Gate} (h : RoundOK R U) (c : ℕ) (j : ℕ)
    (rec : Record) (M : ℝ) (φ : State) (hM : AmpAbs M φ) :
    AmpAbs M (roundMid R c U j rec φ) := by
  unfold roundMid
  refine h.ramp _ _ ?_
  show AmpAbs M (Model.diagLift (lowPhaseDiag c (ffAngle j rec)) (lowPhaseDiag_norm _ _) _)
  refine AmpAbs.diagLift ?_ _ (lowPhaseDiag_norm _ _)
  exact h.uamp j M φ hM

theorem RoundOK.post_amp {R : State → State} {U : ℕ → Gate} (h : RoundOK R U) (c : ℕ)
    (o : Bool) (M : ℝ) (φ : State) (hM : AmpAbs M φ) :
    AmpAbs M (R (measureResetBranch (qs := qs) c o φ)) := by
  refine h.ramp _ _ ?_
  unfold measureResetBranch
  split_ifs
  · show AmpAbs M (Model.permLift (xPerm c) (Model.measFilter (qubitReg c) 1 φ))
    exact (hM.measFilter _ _).permLift _
  · exact hM.measFilter _ _

/-- **One round on one branch takes `M` to `M / 2`.** -/
theorem ampAbs_round_branch {R : State → State} {U : ℕ → Gate} (h : RoundOK R U) (c : ℕ)
    (j : ℕ) (rec : Record) (o : Bool) {M : ℝ} {φ : State} (hM : AmpAbs M φ)
    (hfresh : Fresh c φ) (hq : QDisjoint c (roundPre R c U j rec φ)) :
    AmpAbs (M / 2) (R (measureResetBranch (qs := qs) c o
      (evalR R (Gate.H c) (roundPre R c U j rec φ)))) := by
  have hmid : ∀ (M' : ℝ) (ψ : State), AmpAbs M' ψ →
      AmpAbs M' (roundMid R c U j rec (R ψ)) :=
    fun M' ψ hψ => h.mid_amp c j rec M' _ (h.ramp _ _ hψ)
  have hpost : ∀ (M' : ℝ) (ψ : State), AmpAbs M' ψ →
      AmpAbs M' (R (measureResetBranch (qs := qs) c o (R ψ))) :=
    fun M' ψ hψ => h.post_amp c o M' _ (h.ramp _ _ hψ)
  exact ampAbs_round (fun ψ => roundMid R c U j rec (R ψ))
    (fun ψ => R (measureResetBranch (qs := qs) c o (R ψ))) hmid hpost hM hfresh hq

/-! ## The induction over records -/

/-- The hypothesis the halving needs at every round: the state the second Hadamard acts on
is `QDisjoint` in the control. `Orbit.lean` is what discharges this. -/
def RoundDisjoint (R : State → State) (c : ℕ) (U : ℕ → Gate) (ψ0 : MState qs) (t : ℕ) : Prop :=
  ∀ j < t, ∀ rec : Record,
    QDisjoint c (roundPre R c U j rec (evalMR R (readoutRounds U c j) ψ0 rec))

/-- Unfolding one round of the rounded run on a nonempty record. -/
theorem evalMR_readoutRounds_succ_fun (R : State → State) (c : ℕ) (U : ℕ → Gate) (t : ℕ)
    (ψ0 : MState qs) :
    evalMR R (readoutRounds U c (t + 1)) ψ0
      = fun rec => if hh : rec = [] then 0
        else R (measureResetBranch (qs := qs) c (rec.getLast hh)
          (evalR R (Gate.H c) (roundPre R c U t rec.dropLast
            (evalMR R (readoutRounds U c t) ψ0 rec.dropLast)))) := rfl

theorem evalMR_readoutRounds_nil (R : State → State) (c : ℕ) (U : ℕ → Gate) (t : ℕ)
    (ψ0 : MState qs) : evalMR R (readoutRounds U c (t + 1)) ψ0 [] = 0 := by
  rw [evalMR_readoutRounds_succ_fun]
  exact dite_eq_left rfl

theorem evalMR_readoutRounds_succ (R : State → State) (c : ℕ) (U : ℕ → Gate) (t : ℕ)
    (ψ0 : MState qs) (rec : Record) (hrec : rec ≠ []) :
    evalMR R (readoutRounds U c (t + 1)) ψ0 rec
      = R (measureResetBranch (qs := qs) c (rec.getLast hrec)
          (evalR R (Gate.H c) (roundPre R c U t rec.dropLast
            (evalMR R (readoutRounds U c t) ψ0 rec.dropLast)))) := by
  rw [evalMR_readoutRounds_succ_fun]
  exact dite_eq_right hrec

/-- **After `t` rounds every branch is bounded by `M / 2^t`,** and its control is fresh. -/
theorem ampAbs_readoutRounds {R : State → State} {U : ℕ → Gate} (h : RoundOK R U) (c : ℕ)
    {M : ℝ} (hM0 : 0 ≤ M) :
    ∀ (t : ℕ) (ψ0 : MState qs), (∀ rec, AmpAbs M (ψ0 rec)) → (∀ rec, Fresh c (ψ0 rec)) →
      RoundDisjoint R c U ψ0 t →
      ∀ rec, AmpAbs (M / 2 ^ t) (evalMR R (readoutRounds U c t) ψ0 rec)
        ∧ Fresh c (evalMR R (readoutRounds U c t) ψ0 rec)
  | 0, ψ0, hamp, hfr, _ => by
      intro rec
      refine ⟨?_, ?_⟩
      · show AmpAbs (M / 2 ^ 0) (evalR R Gate.id (ψ0 rec))
        rw [pow_zero, div_one]
        exact hamp rec
      · show Fresh c (evalR R Gate.id (ψ0 rec))
        exact hfr rec
  | t + 1, ψ0, hamp, hfr, hdis => by
      intro rec
      have hIH := ampAbs_readoutRounds h c hM0 t ψ0 hamp hfr
        (fun j hj => hdis j (by omega))
      by_cases hrec : rec = []
      · subst hrec
        rw [evalMR_readoutRounds_nil]
        refine ⟨?_, ?_⟩
        · intro β
          simpa using by positivity
        · intro β hβ
          simp at hβ
      · rw [evalMR_readoutRounds_succ R c U t ψ0 rec hrec]
        obtain ⟨hA, hF⟩ := hIH rec.dropLast
        refine ⟨?_, h.rfresh c _ (fresh_measureResetBranch c _ _)⟩
        have hstep := ampAbs_round_branch h c t rec.dropLast (rec.getLast hrec) hA hF
          (hdis t (by omega) rec.dropLast)
        refine hstep.mono ?_
        rw [div_div, pow_succ]

/-! ## Death under truncation -/

theorem abs_re_le_norm (z : ℂ) : |z.re| ≤ ‖z‖ := by
  have h : z.re ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith [sq_nonneg z.im]
  exact (pow_le_pow_iff_left₀ (abs_nonneg _) (norm_nonneg _) two_ne_zero).mp (by
    rw [sq_abs]; exact h)

theorem abs_im_le_norm (z : ℂ) : |z.im| ≤ ‖z‖ := by
  have h : z.im ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith [sq_nonneg z.re]
  exact (pow_le_pow_iff_left₀ (abs_nonneg _) (norm_nonneg _) two_ne_zero).mp (by
    rw [sq_abs]; exact h)

/-- **A branch below one grid step is deleted by truncation.** -/
theorem roundState_eq_zero_of_ampAbs {b : ℕ} {M : ℝ} {φ : State} (hM : AmpAbs M φ)
    (hlt : M < 1 / 2 ^ b) : Precision.roundState b φ = 0 := by
  refine roundState_eq_zero_of_ampBound (c := M) (fun β => ⟨?_, ?_⟩) b hlt
  · exact (abs_re_le_norm _).trans (hM β)
  · exact (abs_im_le_norm _).trans (hM β)

/-- **Every branch of the truncated run dies** once the bound falls below a grid step. -/
theorem truncated_readoutRounds_eq_zero {U : ℕ → Gate} (b : ℕ)
    (h : RoundOK (Precision.roundState b) U) (c : ℕ) {M : ℝ} (hM0 : 0 ≤ M) (t : ℕ)
    (ψ0 : MState qs) (hamp : ∀ rec, AmpAbs M (ψ0 rec)) (hfr : ∀ rec, Fresh c (ψ0 rec))
    (hdis : RoundDisjoint (Precision.roundState b) c U ψ0 t)
    (hlt : M / 2 ^ t < 1 / 2 ^ b) (rec : Record) :
    Precision.roundState b
        (evalMR (Precision.roundState b) (readoutRounds U c t) ψ0 rec) = 0 :=
  roundState_eq_zero_of_ampAbs
    ((ampAbs_readoutRounds h c hM0 t ψ0 hamp hfr hdis rec).1) hlt

#print axioms ampAbs_readoutRounds
#print axioms truncated_readoutRounds_eq_zero

end Precision
end Model
end Shor
