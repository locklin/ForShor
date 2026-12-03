import ForShor.ShorVerification.Model.Precision.Relative
import ForShor.ShorVerification.Implementation.Shor.Proofs.Measurement

/-!
# An absolute floor with round-to-nearest

`Truncation.lean` rounds toward zero, and then the Hadamard layer sends the state to zero.
This file rounds to the nearest grid point of `2^-b · ℤ[i]` (`round`, ties up). Then the
state does not vanish. It grows.

## The results

* `cube_H_reg`: after the rounded Hadamard layer on `m` qubits that start at `0`, every
  one of the `2^m` basis states of the register has the same real amplitude `c`, and
  `c ≥ 2^-b`. A value `c ≥ 2^-b` gives `c / √2 > 2^-b / 2`, which rounds back up to at
  least one grid step, so the amplitudes never fall to zero.
* `norm_sq_H_reg_ge`: so the squared norm of that state is at least `2^m / 4^b`.
* `norm_sq_before_IQFT_ge`: the ideal circuit then applies only permutation gates (`X`
  and the exact modular multiplications) before the inverse QFT. A permutation keeps a
  grid state on the grid, and rounding does not change a grid state. So the state that
  enters the inverse QFT has the same squared norm, at least `2^m / 4^b`.
* `outcome_mass_before_IQFT_ge`: the outcome probabilities of the exponent register in
  that state add up to at least `2^m / 4^b`. For `m > 2b` this is more than `1`, so the
  machine state is not a probability distribution.
* `beforeIQFT_eq_smul`: more exactly, the state that enters the inverse QFT is
  `λ = c · √2^m` times the exact state at that point.
* `evalR_nearest_orderFindingIdeal`: so the whole rounded run equals the exact run,
  multiplied by `λ`, and then rounded once to the nearest grid point.

## What this does NOT show

The last rounding moves each amplitude by up to half a grid step. The output of the inverse
QFT can have up to `2^m · r` nonzero amplitudes, so a bound from the norm alone is about
`√r` times larger than the state, and says nothing. A statement about the final success
probability needs the size of each amplitude of the exact output (the Fourier peaks),
not only the norm. This file does not do that.
-/

namespace Shor
namespace Model
namespace Precision

open Classical

/-! ## Round to nearest -/

/-- Round `x` to the nearest point of `2^-b · ℤ`. -/
noncomputable def rnR (b : ℕ) (x : ℝ) : ℝ := (round (x * 2 ^ b) : ℝ) / 2 ^ b

@[simp] theorem rnR_zero (b : ℕ) : rnR b 0 = 0 := by simp [rnR]

/-- Half a grid step or more rounds to at least one grid step. -/
theorem rnR_ge (b : ℕ) {x : ℝ} (hx : 1 / 2 ^ b / 2 ≤ x) : 1 / 2 ^ b ≤ rnR b x := by
  have h2 : (0 : ℝ) < 2 ^ b := by positivity
  have hy : (1 : ℝ) / 2 ≤ x * 2 ^ b := by
    have := mul_le_mul_of_nonneg_right hx h2.le
    rwa [show 1 / 2 ^ b / 2 * (2 : ℝ) ^ b = 1 / 2 by field_simp] at this
  have hr : (1 : ℤ) ≤ round (x * 2 ^ b) := by
    rw [round_eq, Int.le_floor]
    push_cast
    linarith
  have hr' : (1 : ℝ) ≤ (round (x * 2 ^ b) : ℝ) := by exact_mod_cast hr
  unfold rnR
  exact div_le_div_of_nonneg_right hr' h2.le

/-- Grid points are fixed. -/
theorem rnR_grid (b : ℕ) (m : ℤ) : rnR b (m / 2 ^ b) = m / 2 ^ b := by
  have h2 : (2 : ℝ) ^ b ≠ 0 := by positivity
  unfold rnR
  rw [div_mul_cancel₀ _ h2, round_intCast]

theorem rnR_mem_grid (b : ℕ) (x : ℝ) : ∃ m : ℤ, rnR b x = m / 2 ^ b := ⟨_, rfl⟩

/-- Round both parts of a complex number to the nearest grid point. -/
noncomputable def rnC (b : ℕ) (z : ℂ) : ℂ := ⟨rnR b z.re, rnR b z.im⟩

@[simp] theorem rnC_zero (b : ℕ) : rnC b 0 = 0 := by
  apply Complex.ext <;> simp [rnC]

theorem rnC_ofReal (b : ℕ) (x : ℝ) : rnC b (x : ℂ) = ((rnR b x : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [rnC]

/-- Round every amplitude to the nearest grid point. -/
noncomputable def roundN (b : ℕ) (ψ : State) : State :=
  Finsupp.mapRange (rnC b) (rnC_zero b) ψ

@[simp] theorem roundN_apply (b : ℕ) (ψ : State) (β : ModelBasis) :
    roundN b ψ β = rnC b (ψ β) := Finsupp.mapRange_apply ..

theorem roundN_of_onGrid {b : ℕ} {ψ : State} (h : OnGrid b ψ) : roundN b ψ = ψ := by
  ext β
  obtain ⟨m, n, hmn⟩ := h β
  rw [roundN_apply, hmn]
  apply Complex.ext <;> simp [rnC, rnR_grid]

/-! ## The Hadamard layer -/

theorem evalR_H (R : State → State) (q : ℕ) (ψ : State) :
    evalR R (Gate.H q) ψ = R (evalG (Gate.H q) ψ) := rfl

theorem evalR_foldl_H (R : State → State) (l : List ℕ) (acc : Gate) (ψ : State) :
    evalR R (l.foldl (fun acc q => Gate.H q ;; acc) acc) ψ
      = evalR R acc (l.reverse.foldl (fun φ q => evalR R (Gate.H q) φ) ψ) := by
  induction l generalizing acc with
  | nil => rfl
  | cons q l ih =>
      rw [List.foldl_cons, ih, List.reverse_cons, List.foldl_append]
      rfl

/-- `ψ` is `c` on every basis state that agrees with `b0` off the qubits in `S`, and `0`
elsewhere. -/
def Cube (b0 : ModelBasis) (S : ℕ → Prop) (c : ℝ) (ψ : State) : Prop :=
  ∀ β, ψ β = if (∀ q, ¬ S q → β q = b0 q) then (c : ℂ) else 0

theorem Cube.congr {b0 : ModelBasis} {S S' : ℕ → Prop} {c : ℝ} {ψ : State}
    (h : Cube b0 S c ψ) (hS : ∀ q, S q ↔ S' q) : Cube b0 S' c ψ := by
  intro β
  rw [h β]
  congr 1
  exact propext ⟨fun h' q hq => h' q ((hS q).not.mpr hq),
    fun h' q hq => h' q ((hS q).not.mp hq)⟩

theorem cube_ket (b0 : ModelBasis) : Cube b0 (fun _ => False) 1 (ket b0) := by
  intro β
  have : (∀ q, ¬ False → β q = b0 q) ↔ b0 = β :=
    ⟨fun h => (funext fun q => h q id).symm, fun h q _ => by rw [h]⟩
  rw [ket, Finsupp.single_apply, propext this]
  simp

theorem Cube.fresh {b0 : ModelBasis} {S : ℕ → Prop} {c : ℝ} {ψ : State}
    (h : Cube b0 S c ψ) {q : ℕ} (hq : ¬ S q) (hb : b0 q = false) : Fresh q ψ := by
  intro β hβ
  rw [Finsupp.mem_support_iff, h β] at hβ
  by_cases hc : ∀ q, ¬ S q → β q = b0 q
  · rw [hc q hq, hb]
  · exact absurd (by rw [ite_eq_right hc]) hβ

/-- One rounded Hadamard on a fresh qubit doubles the cube and maps `c` to
`rnR b (c / √2)`. -/
theorem cube_step (b : ℕ) {b0 : ModelBasis} {S : ℕ → Prop} {c : ℝ} {ψ : State}
    (h : Cube b0 S c ψ) {q : ℕ} (hq : ¬ S q) (hb : b0 q = false) :
    Cube b0 (fun q' => q' = q ∨ S q') (rnR b (c / Real.sqrt 2))
      (evalR (roundN b) (Gate.H q) ψ) := by
  intro γ
  rw [evalR_H, roundN_apply, hadamard_apply_of_fresh q (h.fresh hq hb) γ, h]
  have hiff : (∀ q', ¬ S q' → Function.update γ q false q' = b0 q')
      ↔ (∀ q', ¬ (q' = q ∨ S q') → γ q' = b0 q') := by
    constructor
    · intro h' q' hq'
      push Not at hq'
      have := h' q' hq'.2
      rwa [Function.update_of_ne hq'.1] at this
    · intro h' q' hq'
      by_cases hqq : q' = q
      · subst hqq
        rw [Function.update_self, hb]
      · rw [Function.update_of_ne hqq]
        exact h' q' (by push Not; exact ⟨hqq, hq'⟩)
  rw [propext hiff]
  split_ifs
  · have : (1 / Real.sqrt 2 : ℂ) * (c : ℂ) = ((c / Real.sqrt 2 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [this, rnC_ofReal]
  · simp

/-- The chain of rounded Hadamards keeps a cube with value at least one grid step. -/
theorem cube_chain (b : ℕ) (b0 : ModelBasis) :
    ∀ (l : List ℕ) (S : ℕ → Prop) (c : ℝ) (ψ : State), l.Nodup →
      (∀ q ∈ l, ¬ S q ∧ b0 q = false) → Cube b0 S c ψ → 1 / 2 ^ b ≤ c →
      (∃ m : ℤ, c = m / 2 ^ b) →
      ∃ c' : ℝ, 1 / 2 ^ b ≤ c' ∧ (∃ m : ℤ, c' = m / 2 ^ b) ∧
        Cube b0 (fun q => q ∈ l ∨ S q) c'
          (l.foldl (fun φ q => evalR (roundN b) (Gate.H q) φ) ψ)
  | [], S, c, ψ, _, _, h, hc, hg => ⟨c, hc, hg, h.congr (by simp)⟩
  | q :: l, S, c, ψ, hnd, hl, h, hc, _ => by
      rw [List.foldl_cons]
      have hq := hl q (by simp)
      have hstep := cube_step b h hq.1 hq.2
      have hc' : 1 / 2 ^ b ≤ rnR b (c / Real.sqrt 2) := by
        apply rnR_ge
        have hs : Real.sqrt 2 ≤ 2 := by
          rw [show (2 : ℝ) = Real.sqrt 4 by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
          exact Real.sqrt_le_sqrt (by norm_num)
        have hs0 : 0 < Real.sqrt 2 := by positivity
        rw [div_le_div_iff₀ (by norm_num) hs0]
        nlinarith [show (0 : ℝ) < 1 / 2 ^ b by positivity]
      have hqnot : q ∉ l := (List.nodup_cons.mp hnd).1
      obtain ⟨c', hc'', hg', hcube⟩ := cube_chain b b0 l _ _ _ (List.nodup_cons.mp hnd).2
        (fun q' hq' => ⟨by
            rintro (rfl | hS)
            · exact hqnot hq'
            · exact (hl q' (by simp [hq'])).1 hS,
          (hl q' (by simp [hq'])).2⟩) hstep hc' (rnR_mem_grid b _)
      refine ⟨c', hc'', hg', hcube.congr fun q' => ?_⟩
      simp only [List.mem_cons]
      tauto

/-- **The Hadamard layer with round-to-nearest.** -/
theorem cube_H_reg (b : ℕ) (x : Reg) (b0 : ModelBasis) (hb0 : mToNat x b0 = 0) :
    ∃ c : ℝ, 1 / 2 ^ b ≤ c ∧ (∃ m : ℤ, c = m / 2 ^ b) ∧
      Cube b0 (fun q => q ∈ x.qubits) c (evalR (roundN b) (H_reg x) (ket b0)) := by
  unfold H_reg regQubits
  rw [evalR_foldl_H]
  obtain ⟨c, hc, hg, hcube⟩ := cube_chain b b0 x.qubits.reverse (fun _ => False) 1 (ket b0)
    (List.nodup_reverse.mpr x.nodup)
    (fun q hq => ⟨id, bit_eq_false_of_mToNat_eq_zero hb0 (List.mem_reverse.mp hq)⟩)
    (cube_ket b0) (by
      rw [div_le_one (by positivity)]
      exact one_le_pow₀ (by norm_num))
    ⟨2 ^ b, by push_cast; field_simp⟩
  exact ⟨c, hc, hg, hcube.congr fun q => by simp⟩

/-- A cube over the qubits of `x` has squared norm at least `2^m · c²`. -/
theorem norm_sq_ge_of_cube {x : Reg} {b0 : ModelBasis} {c : ℝ} {ψ : State} (hc : c ≠ 0)
    (h : Cube b0 (fun q => q ∈ x.qubits) c ψ) :
    (2 : ℝ) ^ regSize x * c ^ 2 ≤ ‖ψ‖ ^ 2 := by
  set f : ℕ → ModelBasis := fun v => mWriteNat x v b0
  have hval : ∀ v, ψ (f v) = (c : ℂ) := by
    intro v
    rw [h]
    exact ite_eq_left fun q hq => mWriteNat_agree_off x v b0 q hq
  have hinj : Set.InjOn f (Finset.range (ASize x) : Set ℕ) := by
    intro v hv v' hv' hvv
    exact ((mWriteNat_eq_iff (Finset.mem_range.mp hv) (Finset.mem_range.mp hv')).mp hvv).1
  have hsub : (Finset.range (ASize x)).image f ⊆ ψ.support := by
    intro β hβ
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hβ
    rw [Finsupp.mem_support_iff, hval]
    exact_mod_cast hc
  rw [norm_sq_eq_sum]
  calc (2 : ℝ) ^ regSize x * c ^ 2
      = ∑ β ∈ (Finset.range (ASize x)).image f, Complex.normSq (ψ β) := by
        rw [Finset.sum_image hinj]
        simp only [hval, Complex.normSq_ofReal, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul, ASize]
        push_cast
        ring
    _ ≤ ∑ β ∈ ψ.support, Complex.normSq (ψ β) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Complex.normSq_nonneg _

theorem norm_sq_H_reg_ge (b : ℕ) (x : Reg) (b0 : ModelBasis) (hb0 : mToNat x b0 = 0) :
    (2 : ℝ) ^ regSize x / 4 ^ b ≤ ‖evalR (roundN b) (H_reg x) (ket b0)‖ ^ 2 := by
  obtain ⟨c, hc, _, hcube⟩ := cube_H_reg b x b0 hb0
  have hc0 : 0 < c := lt_of_lt_of_le (by positivity) hc
  refine le_trans ?_ (norm_sq_ge_of_cube hc0.ne' hcube)
  have h4 : (4 : ℝ) ^ b = (2 ^ b) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [h4, div_eq_mul_one_div]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← one_div_pow]
  exact pow_le_pow_left₀ (by positivity) hc 2

/-! ## Permutation gates keep a grid state -/

theorem permLift_apply (σ : Equiv.Perm ModelBasis) (ψ : State) (β : ModelBasis) :
    permLift σ ψ β = ψ (σ.symm β) := by
  induction ψ using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, Finsupp.add_apply, hf, hg, Finsupp.add_apply]
  | single a c =>
      have hs : Finsupp.single a c = c • ket a := by
        rw [ket, Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hs, map_smul, permLift_ket, Finsupp.smul_apply, Finsupp.smul_apply, ket, ket,
        Finsupp.single_apply, Finsupp.single_apply]
      simp only [Equiv.eq_symm_apply]

theorem OnGrid.permLift {b : ℕ} {ψ : State} (h : OnGrid b ψ) (σ : Equiv.Perm ModelBasis) :
    OnGrid b (permLift σ ψ) := fun β => by
  rw [permLift_apply]
  exact h _

theorem OnGrid.roundN {b : ℕ} {ψ : State} (h : OnGrid b ψ) : OnGrid b (roundN b ψ) := by
  rwa [roundN_of_onGrid h]

theorem cube_onGrid {b0 : ModelBasis} {S : ℕ → Prop} {b : ℕ} {c : ℝ} {ψ : State}
    (h : Cube b0 S c ψ) (hc : ∃ m : ℤ, c = m / 2 ^ b) : OnGrid b ψ := by
  obtain ⟨m, rfl⟩ := hc
  intro β
  rw [h β]
  split_ifs
  · exact ⟨m, 0, by
      apply Complex.ext <;> simp only [Complex.ofReal_re, Complex.ofReal_im, Int.cast_zero,
        zero_div]⟩
  · exact ⟨0, 0, by apply Complex.ext <;> simp⟩

/-- A gate built from `seq`, `id`, `X` and exact modular multiplications. -/
inductive PermGate : Gate → Prop
  | id : PermGate Gate.id
  | seq {U V : Gate} : PermGate U → PermGate V → PermGate (U ;; V)
  | X (q : ℕ) : PermGate (Gate.X q)
  | mul (c N : ℕ) (data : Reg) (ctrl : ℕ) : PermGate (Gate.idealCtrlModMul c N data ctrl)

/-- On a grid state, the rounded run of a permutation gate is exact, stays on the grid,
and keeps the norm. -/
theorem PermGate.evalR {b : ℕ} {U : Gate} (hU : PermGate U) :
    ∀ ψ : State, OnGrid b ψ →
      OnGrid b (Precision.evalR (roundN b) U ψ) ∧
        ‖Precision.evalR (roundN b) U ψ‖ = ‖ψ‖ := by
  induction hU with
  | id => exact fun ψ h => ⟨h, rfl⟩
  | seq _ _ ihU ihV =>
      intro ψ h
      obtain ⟨hU1, hU2⟩ := ihU ψ h
      obtain ⟨hV1, hV2⟩ := ihV _ hU1
      exact ⟨hV1, hV2.trans hU2⟩
  | X q =>
      intro ψ h
      have hg : OnGrid b (evalG (Gate.X q) ψ) := h.permLift _
      refine ⟨hg.roundN, ?_⟩
      show ‖roundN b (evalG (Gate.X q) ψ)‖ = ‖ψ‖
      rw [roundN_of_onGrid hg, LinearIsometryEquiv.norm_map]
  | mul c N data ctrl =>
      intro ψ h
      have hg : OnGrid b (evalG (Gate.idealCtrlModMul c N data ctrl) ψ) := h.permLift _
      refine ⟨hg.roundN, ?_⟩
      show ‖roundN b (evalG (Gate.idealCtrlModMul c N data ctrl) ψ)‖ = ‖ψ‖
      rw [roundN_of_onGrid hg, LinearIsometryEquiv.norm_map]

theorem permGate_modExpIdealSteps (a N : ℕ) (data : Reg) :
    ∀ (e : ℕ) (l : List ℕ), PermGate (modExpIdealSteps qs a N data e l)
  | _, [] => PermGate.id
  | e, _ :: l => PermGate.seq (PermGate.mul _ _ _ _) (permGate_modExpIdealSteps a N data (e + 1) l)

theorem permGate_initY1 (y : Reg) : PermGate (initY1 y) := by
  unfold initY1
  split
  · exact PermGate.id
  · exact PermGate.X _

/-- The state that enters the final inverse QFT of the ideal circuit. -/
noncomputable def beforeIQFT (b a N : ℕ) (x y : ExtReg) (b0 : ModelBasis) : State :=
  evalR (roundN b) (modExpIdeal' qs a N x.active y.active)
    (evalR (roundN b) (initY1 y.active) (evalR (roundN b) (H_reg x.active) (ket b0)))

theorem evalR_orderFindingIdeal (b a N : ℕ) (x y : ExtReg) (b0 : ModelBasis) :
    evalR (roundN b) (orderFindingIdeal qs a N x y) (ket b0)
      = evalR (roundN b) (IQFT x) (beforeIQFT b a N x y b0) := rfl

/-- **The state before the inverse QFT has squared norm at least `2^m / 4^b`.** -/
theorem norm_sq_before_IQFT_ge (b a N : ℕ) (x y : ExtReg) (b0 : ModelBasis)
    (hb0 : mToNat x.active b0 = 0) :
    (2 : ℝ) ^ regSize x.active / 4 ^ b ≤ ‖beforeIQFT b a N x y b0‖ ^ 2 := by
  obtain ⟨_, _, hg, hcube⟩ := cube_H_reg b x.active b0 hb0
  set φ := evalR (roundN b) (H_reg x.active) (ket b0)
  have hgrid : OnGrid b φ := cube_onGrid hcube hg
  have h1 := (permGate_initY1 y.active).evalR φ hgrid
  have h2 := (permGate_modExpIdealSteps a N y.active 0 x.active.qubits).evalR _ h1.1
  have hn : ‖beforeIQFT b a N x y b0‖ = ‖φ‖ := by
    unfold beforeIQFT modExpIdeal'
    rw [h2.2, h1.2]
  rw [hn]
  exact norm_sq_H_reg_ge b x.active b0 hb0

/-- **The outcome probabilities add up to more than one.** The Born-rule probabilities of
all outcomes of the exponent register, in the state that enters the inverse QFT, add up
to at least `2^m / 4^b`. -/
theorem outcome_mass_before_IQFT_ge (b a N : ℕ) (x y : ExtReg) (b0 : ModelBasis)
    (hb0 : mToNat x.active b0 = 0) :
    (2 : ℝ) ^ regSize x.active / 4 ^ b
      ≤ ∑ o : Fin (2 ^ regSize x.active),
          MeasureClass.probMeas (qs := qs) x.active o.1 (beforeIQFT b a N x y b0) := by
  have h := measProj_full_norm_sq_sum (qs := qs) x.active (beforeIQFT b a N x y b0)
  simp only [MeasureClass.probMeas]
  rw [h]
  exact norm_sq_before_IQFT_ge b a N x y b0 hb0

/-- With more than `2b` exponent qubits, that sum is more than `1`. -/
theorem outcome_mass_before_IQFT_gt_one (b a N : ℕ) (x y : ExtReg) (b0 : ModelBasis)
    (hb0 : mToNat x.active b0 = 0) (hx : 2 * b < regSize x.active) :
    1 < ∑ o : Fin (2 ^ regSize x.active),
          MeasureClass.probMeas (qs := qs) x.active o.1 (beforeIQFT b a N x y b0) := by
  refine lt_of_lt_of_le ?_ (outcome_mass_before_IQFT_ge b a N x y b0 hb0)
  rw [one_lt_div (by positivity)]
  have h4 : (4 : ℝ) ^ b = 2 ^ (2 * b) := by rw [pow_mul]; norm_num
  rw [h4]
  exact pow_lt_pow_right₀ (by norm_num) hx

#print axioms outcome_mass_before_IQFT_gt_one

/-! ## The rounded run is a multiple of the exact run

The exact Hadamard layer gives the value `2^(-m/2)` on the same cube on which the rounded
layer gives `c`. Permutations act the same on both, and on a grid state rounding does
nothing. So up to the inverse QFT, the rounded state is `λ = c · √2^m` times the exact
one. The whole run is therefore: run the exact circuit, multiply by `λ`, round once. -/

theorem evalR_id (U : Gate) (ψ : State) : evalR id U ψ = evalG U ψ := by
  induction U generalizing ψ <;> simp_all [evalR, evalG]

/-- One exact Hadamard on a fresh qubit. -/
theorem cube_step_exact {b0 : ModelBasis} {S : ℕ → Prop} {c : ℝ} {ψ : State}
    (h : Cube b0 S c ψ) {q : ℕ} (hq : ¬ S q) (hb : b0 q = false) :
    Cube b0 (fun q' => q' = q ∨ S q') (c / Real.sqrt 2) (evalG (Gate.H q) ψ) := by
  intro γ
  rw [hadamard_apply_of_fresh q (h.fresh hq hb) γ, h]
  have hiff : (∀ q', ¬ S q' → Function.update γ q false q' = b0 q')
      ↔ (∀ q', ¬ (q' = q ∨ S q') → γ q' = b0 q') := by
    constructor
    · intro h' q' hq'
      push Not at hq'
      have := h' q' hq'.2
      rwa [Function.update_of_ne hq'.1] at this
    · intro h' q' hq'
      by_cases hqq : q' = q
      · subst hqq
        rw [Function.update_self, hb]
      · rw [Function.update_of_ne hqq]
        exact h' q' (by push Not; exact ⟨hqq, hq'⟩)
  rw [propext hiff]
  split_ifs
  · push_cast
    ring
  · simp

theorem cube_chain_exact (b0 : ModelBasis) :
    ∀ (l : List ℕ) (S : ℕ → Prop) (c : ℝ) (ψ : State), l.Nodup →
      (∀ q ∈ l, ¬ S q ∧ b0 q = false) → Cube b0 S c ψ →
      Cube b0 (fun q => q ∈ l ∨ S q) (c / Real.sqrt 2 ^ l.length)
        (l.foldl (fun φ q => evalR id (Gate.H q) φ) ψ)
  | [], S, c, ψ, _, _, h => by
      simpa using h.congr (by simp)
  | q :: l, S, c, ψ, hnd, hl, h => by
      rw [List.foldl_cons]
      have hq := hl q (by simp)
      have hstep : Cube b0 (fun q' => q' = q ∨ S q') (c / Real.sqrt 2)
          (evalR id (Gate.H q) ψ) := by
        rw [evalR_id]
        exact cube_step_exact h hq.1 hq.2
      have hqnot : q ∉ l := (List.nodup_cons.mp hnd).1
      have hc := cube_chain_exact b0 l _ _ _ (List.nodup_cons.mp hnd).2
        (fun q' hq' => ⟨by
            rintro (rfl | hS)
            · exact hqnot hq'
            · exact (hl q' (by simp [hq'])).1 hS,
          (hl q' (by simp [hq'])).2⟩) hstep
      have hv : c / Real.sqrt 2 / Real.sqrt 2 ^ l.length
          = c / Real.sqrt 2 ^ (q :: l).length := by
        rw [List.length_cons, pow_succ, div_div, mul_comm]
      rw [hv] at hc
      exact hc.congr fun q' => by simp only [List.mem_cons]; tauto

/-- **The exact Hadamard layer** is the cube with value `1/√2^m`. -/
theorem cube_H_reg_exact (x : Reg) (b0 : ModelBasis) (hb0 : mToNat x b0 = 0) :
    Cube b0 (fun q => q ∈ x.qubits) (1 / Real.sqrt 2 ^ regSize x)
      (evalG (H_reg x) (ket b0)) := by
  rw [← evalR_id]
  unfold H_reg regQubits
  rw [evalR_foldl_H]
  have h := cube_chain_exact b0 x.qubits.reverse (fun _ => False) 1 (ket b0)
    (List.nodup_reverse.mpr x.nodup)
    (fun q hq => ⟨id, bit_eq_false_of_mToNat_eq_zero hb0 (List.mem_reverse.mp hq)⟩)
    (cube_ket b0)
  rw [List.length_reverse] at h
  exact h.congr fun q => by simp

/-- Two cubes on the same qubits are multiples of each other. -/
theorem Cube.eq_smul {b0 : ModelBasis} {S : ℕ → Prop} {c d : ℝ} {ψ φ : State}
    (hψ : Cube b0 S c ψ) (hφ : Cube b0 S d φ) (hd : d ≠ 0) :
    ψ = ((c / d : ℝ) : ℂ) • φ := by
  ext β
  rw [Finsupp.smul_apply, hψ, hφ]
  split_ifs
  · rw [smul_eq_mul, ← Complex.ofReal_mul, div_mul_cancel₀ c hd]
  · simp

/-- On a grid state, the rounded run of a permutation gate is the exact run. -/
theorem PermGate.evalR_eq {b : ℕ} {U : Gate} (hU : PermGate U) :
    ∀ ψ : State, OnGrid b ψ → Precision.evalR (roundN b) U ψ = evalG U ψ := by
  induction hU with
  | id => exact fun ψ _ => rfl
  | @seq U V hU' _ ihU ihV =>
      intro ψ h
      show Precision.evalR (roundN b) V (Precision.evalR (roundN b) U ψ)
        = evalG V (evalG U ψ)
      have hg := (hU'.evalR ψ h).1
      rw [ihU ψ h] at hg ⊢
      exact ihV _ hg
  | X q =>
      intro ψ h
      exact roundN_of_onGrid (h.permLift _)
  | mul c N data ctrl =>
      intro ψ h
      exact roundN_of_onGrid (h.permLift _)

/-- The exact state that enters the inverse QFT. -/
noncomputable def idealBeforeIQFT (a N : ℕ) (x y : ExtReg) (b0 : ModelBasis) : State :=
  evalG (modExpIdeal' qs a N x.active y.active)
    (evalG (initY1 y.active) (evalG (H_reg x.active) (ket b0)))

/-- **Before the inverse QFT, the rounded state is `λ` times the exact one**, with
`λ = c · √2^m` and `c ≥ 2^-b` the value that the rounded Hadamard layer reaches. -/
theorem beforeIQFT_eq_smul (b a N : ℕ) (x y : ExtReg) (b0 : ModelBasis)
    (hb0 : mToNat x.active b0 = 0) :
    ∃ c : ℝ, 1 / 2 ^ b ≤ c ∧
      beforeIQFT b a N x y b0
        = ((c * Real.sqrt 2 ^ regSize x.active : ℝ) : ℂ) • idealBeforeIQFT a N x y b0 := by
  obtain ⟨c, hc, hg, hcube⟩ := cube_H_reg b x.active b0 hb0
  refine ⟨c, hc, ?_⟩
  set φ := evalR (roundN b) (H_reg x.active) (ket b0)
  set lam : ℝ := c * Real.sqrt 2 ^ regSize x.active
  have hd : (1 / Real.sqrt 2 ^ regSize x.active) ≠ 0 := by positivity
  have hφ : φ = (lam : ℂ) • evalG (H_reg x.active) (ket b0) := by
    rw [hcube.eq_smul (cube_H_reg_exact x.active b0 hb0) hd]
    congr 2
    simp only [lam]
    field_simp
  have hgrid : OnGrid b φ := cube_onGrid hcube hg
  have h1 := (permGate_initY1 y.active).evalR_eq φ hgrid
  have hgrid1 : OnGrid b (evalG (initY1 y.active) φ) := by
    rw [← h1]
    exact ((permGate_initY1 y.active).evalR φ hgrid).1
  have h2 := (permGate_modExpIdealSteps a N y.active 0 x.active.qubits).evalR_eq _ hgrid1
  unfold beforeIQFT idealBeforeIQFT modExpIdeal'
  rw [h1, h2, hφ, map_smul, map_smul]

/-- **The whole round-to-nearest run.** It equals the exact run, multiplied by
`λ = c · √2^m` with `c ≥ 2^-b`, and then rounded once. -/
theorem evalR_nearest_orderFindingIdeal (b a N : ℕ) (x y : ExtReg) (b0 : ModelBasis)
    (hb0 : mToNat x.active b0 = 0) :
    ∃ c : ℝ, 1 / 2 ^ b ≤ c ∧
      evalR (roundN b) (orderFindingIdeal qs a N x y) (ket b0)
        = roundN b (((c * Real.sqrt 2 ^ regSize x.active : ℝ) : ℂ)
            • evalG (orderFindingIdeal qs a N x y) (ket b0)) := by
  obtain ⟨c, hc, heq⟩ := beforeIQFT_eq_smul b a N x y b0 hb0
  refine ⟨c, hc, ?_⟩
  rw [evalR_orderFindingIdeal, heq]
  show roundN b (evalG (IQFT x) (_ • idealBeforeIQFT a N x y b0)) = _
  rw [map_smul]
  rfl

#print axioms evalR_nearest_orderFindingIdeal

end Precision
end Model
end Shor
