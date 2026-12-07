import ForShor.ShorVerification.Model.Precision.Underflow
import ForShor.ShorVerification.Implementation.Readout.Statement

/-!
# The semiclassical circuit: a rounded evaluator and a support bound

The circuits of the other files in this folder are `Gate` programs run on a single state.
The semiclassical order-finding circuit of `Implementation/Readout/` is an `MGate` program:
one recycled control qubit, a measurement and reset in every round, and a phase that
depends on the record of past outcomes. Its state is a family of unnormalised branches, one
per record, and the branches are never normalised again. So none of Parts A, B or J applies
to it, and in particular it has no `H_reg` layer for Part A to kill.

This file supplies the first two pieces of the analysis.

## The rounded evaluator

`evalMR R` is the `MGate` evaluator of `Framework/Semantics/MSemantics.lean` with the
rounding `R` applied after every step: after a unitary gate, after a feed-forward phase, and
after each measure-and-reset. `evalMR_zero_of` records that an all-zero family stays all
zero, so once every branch dies it stays dead.

## The support bound

`MInCube Q b0 ψ` says every branch of `ψ` is supported on basis states that agree with `b0`
outside the qubit set `Q`. The theorem `mInCube_semiclassicalIdeal` shows the rounded run of
`semiclassicalIdeal` keeps that property, with `Q` the data register plus the control qubit.
With `InCube.card_le` from `Underflow.lean`, every branch therefore has at most `2^(n+1)`
nonzero amplitudes, where `n` is the width of the data register.

That bound is what any precision argument needs. A branch of norm `λ` spread over at most
`2^(n+1)` basis states has an amplitude of at least `λ / 2^((n+1)/2)`, which is the quantity
an absolute floor compares against its grid step.

## What is still open

The decay itself. After `t` rounds a typical record has probability about `2^-t`, so its
branch has norm about `2^(-t/2)`, and the branch is supported on the orbit of `a`, of size
`r`. Its largest amplitude is then about `2^(-t/2)/√r`, which falls below a `b`-bit grid
step at about `t = 2b - log₂ r` rounds. Proving the halving per round needs the supports of
`ψ` and of `a^(2^j) · ψ` to be disjoint, which fails exactly when `r` divides `2^j`, as in
`PowTwo.lean`. A maximum-amplitude bound alone gives no decay at all: the second Hadamard of
a round can raise an amplitude by `√2`, and the projector only deletes.
-/

namespace Shor
namespace Model
namespace Precision

open Classical

/-! ## The rounded `MGate` evaluator -/

/-- The `MGate` evaluator with the rounding `R` after every step. -/
noncomputable def evalMR (R : State → State) : MGate → MState qs → MState qs
  | .unitary g, ψ => fun rec => evalR R g (ψ rec)
  | .seq a c, ψ => evalMR R c (evalMR R a ψ)
  | .measureReset q, ψ => fun rec =>
      if h : rec = [] then 0
      else R (measureResetBranch q (rec.getLast h) (ψ rec.dropLast))
  | .ffPhase q j, ψ => fun rec => R (evalLG (LowGate.Phase q (ffAngle j rec)) (ψ rec))

theorem evalR_zero_of {R : State → State} (hR0 : R 0 = 0) (U : Gate) : evalR R U 0 = 0 := by
  induction U with
  | id => rfl
  | seq U V ihU ihV =>
      show evalR R V (evalR R U 0) = 0
      rw [ihU, ihV]
  | _ => exact (congrArg R (map_zero _)).trans hR0

theorem measureResetBranch_zero {R : State → State} (hR0 : R 0 = 0) (q : ℕ) (bt : Bool) :
    R (measureResetBranch (qs := qs) q bt 0) = 0 := by
  unfold measureResetBranch
  split_ifs
  · rw [map_zero]
    show R (evalG (Gate.X q) 0) = 0
    rw [map_zero]
    exact hR0
  · rw [map_zero]
    exact hR0

/-- An all-zero family stays all zero. -/
theorem evalMR_zero_of {R : State → State} (hR0 : R 0 = 0) (P : MGate) :
    ∀ ψ : MState qs, (∀ rec, ψ rec = 0) → ∀ rec, evalMR R P ψ rec = 0 := by
  induction P with
  | unitary g =>
      intro ψ h rec
      show evalR R g (ψ rec) = 0
      rw [h rec]
      exact evalR_zero_of hR0 g
  | seq a c iha ihc =>
      intro ψ h rec
      exact ihc _ (iha ψ h) rec
  | measureReset q =>
      intro ψ h rec
      show (if hr : rec = [] then 0 else R _) = 0
      split_ifs with hr
      · rfl
      · rw [h rec.dropLast]
        exact measureResetBranch_zero hR0 q _
  | ffPhase q j =>
      intro ψ h rec
      show R (evalLG _ (ψ rec)) = 0
      rw [h rec, map_zero, hR0]

/-! ## Branch support -/

/-- Every branch of `ψ` lives in the cube of `Q` around `b0`. -/
def MInCube (Q : Finset ℕ) (b0 : ModelBasis) (ψ : MState qs) : Prop :=
  ∀ rec, InCube Q b0 (ψ rec)

theorem mInCube_init (Q : Finset ℕ) (b0 : ModelBasis) :
    MInCube Q b0 (MState.init (qs := qs) (ket b0)) := by
  intro rec
  show InCube Q b0 (if rec = [] then ket b0 else 0)
  split_ifs
  · exact inCube_ket Q b0
  · intro γ hγ
    simp at hγ

/-- A gate built from local primitives keeps a state in the cube. -/
theorem LocalGate.inCube {Q : Finset ℕ} {b0 : ModelBasis} {R : State → State}
    (hRc : ∀ φ, InCube Q b0 φ → InCube Q b0 (R φ)) {U : Gate} (hU : LocalGate Q U) :
    ∀ φ, InCube Q b0 φ → InCube Q b0 (evalR R U φ) := by
  induction hU with
  | id => exact fun φ h => h
  | seq _ _ ihU ihV => exact fun φ h => ihV _ (ihU φ h)
  | prim U hev _ hloc =>
      intro φ h
      rw [hev]
      exact hRc _ (hloc b0 φ h)

/-- A diagonal phase keeps a state in the cube. -/
theorem inCube_diagLift {Q : Finset ℕ} {b0 : ModelBasis} (d : ModelBasis → ℂ)
    (hd : ∀ b, ‖d b‖ = 1) {φ : State} (h : InCube Q b0 φ) :
    InCube Q b0 (diagLift d hd φ) := by
  have hloc : LocalIn Q (diagLift d hd) := by
    intro β γ hγ q hq
    rw [diagLift_ket] at hγ
    have := Finset.mem_singleton.mp (Finsupp.support_single_subset (Finsupp.support_smul hγ))
    rw [this]
  exact hloc.map h

/-- Measuring and resetting keeps a state in the cube, provided the measured qubit is in
`Q`. -/
theorem inCube_measureResetBranch {Q : Finset ℕ} {b0 : ModelBasis} {q : ℕ} (hq : q ∈ Q)
    (bt : Bool) {φ : State} (h : InCube Q b0 φ) :
    InCube Q b0 (measureResetBranch (qs := qs) q bt φ) := by
  have hfilt : InCube Q b0 (MeasureClass.measProj (qs := qs) (qubitReg q) (if bt then 1 else 0) φ) := by
    intro γ hγ
    refine h γ ?_
    exact measFilter_support _ _ _ hγ
  unfold measureResetBranch
  split_ifs with hbt
  · exact (localGate_X Q q hq).inCube (fun _ hh => hh) _ (by simpa [hbt] using hfilt)
  · simpa [hbt] using hfilt

/-- **The rounded semiclassical run stays in its cube.** -/
theorem mInCube_readoutRounds {Q : Finset ℕ} {b0 : ModelBasis} {R : State → State}
    (hRc : ∀ φ, InCube Q b0 φ → InCube Q b0 (R φ)) (c : ℕ) (hc : c ∈ Q)
    (U : ℕ → Gate) (hU : ∀ j, LocalGate Q (U j)) :
    ∀ (t : ℕ) (ψ : MState qs), MInCube Q b0 ψ → MInCube Q b0 (evalMR R (readoutRounds U c t) ψ)
  | 0, ψ, h => by
      intro rec
      show InCube Q b0 (evalR R Gate.id (ψ rec))
      exact h rec
  | t + 1, ψ, h => by
      have hstep := mInCube_readoutRounds hRc c hc U hU t ψ h
      intro rec
      -- the round is H c, then U t, then the phase, then H c, then measure and reset
      show InCube Q b0 (if hr : rec = [] then 0 else R _)
      split_ifs with hr
      · intro γ hγ
        simp at hγ
      · refine hRc _ (inCube_measureResetBranch hc _ ?_)
        refine (localGate_H Q c hc).inCube hRc _ ?_
        refine hRc _ (inCube_diagLift _ _ ?_)
        refine (hU t).inCube hRc _ ?_
        exact (localGate_H Q c hc).inCube hRc _ (hstep rec.dropLast)

/-- The qubits the ideal semiclassical readout touches: the data register and the control. -/
noncomputable def scQubits (data : Reg) (c : ℕ) : Finset ℕ :=
  insert c data.qubits.toFinset

theorem scQubits_card_le (data : Reg) (c : ℕ) :
    (scQubits data c).card ≤ regSize data + 1 := by
  refine (Finset.card_insert_le _ _).trans ?_
  have := List.toFinset_card_le data.qubits
  simp only [regSize, Reg.width]
  omega

/-- **Every branch of the rounded ideal semiclassical run has at most `2^(n+1)` nonzero
amplitudes**, with `n` the width of the data register. -/
theorem card_support_semiclassicalIdeal_le {R : State → State} {b0 : ModelBasis}
    (a N m : ℕ) (data : Reg) (c : ℕ)
    (hRc : ∀ φ, InCube (scQubits data c) b0 φ → InCube (scQubits data c) b0 (R φ))
    (rec : Record) :
    (evalMR R (semiclassicalIdeal a N m data c) (MState.init (qs := qs) (ket b0)) rec).support.card
      ≤ 2 ^ (regSize data + 1) := by
  set Q := scQubits data c
  have hcQ : c ∈ Q := Finset.mem_insert_self _ _
  have hdQ : ∀ q ∈ data.qubits, q ∈ Q := fun q hq =>
    Finset.mem_insert_of_mem (List.mem_toFinset.mpr hq)
  have hU : ∀ j, LocalGate Q (Gate.idealCtrlModMul ((a ^ (2 ^ (m - 1 - j))) % N) N data c) :=
    fun j => localGate_mul Q _ _ _ _ hdQ
  have hrun := mInCube_readoutRounds hRc c hcQ _ hU m _ (mInCube_init Q b0) rec
  exact hrun.card_le.trans (Nat.pow_le_pow_right (by norm_num) (scQubits_card_le data c))

#print axioms evalMR_zero_of
#print axioms card_support_semiclassicalIdeal_le

end Precision
end Model
end Shor
