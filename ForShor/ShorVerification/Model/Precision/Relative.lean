import ForShor.ShorVerification.Model.Precision.Truncation
import ForShor.ShorVerification.Implementation.Shor.Proofs.NaiveShor.Correctness
import ForShor.ShorVerification.Implementation.Shor.Proofs.Measurement

/-!
# Shor's algorithm with floating-point amplitudes

`Truncation.lean` showed that an *absolute* precision floor kills Shor once the exponent
register has more than `2b` qubits. This file is the other half: a *relative* error per
gate, as in floating point, costs only about `log₂` of the gate count in bits.

## The model

* A rounding `R : State → State` has relative error `ε` if `‖R ψ - ψ‖ ≤ ε · ‖ψ‖` for
  every state. `evalR R` is the gate evaluator with `R` applied after every gate (the same
  rule as `evalT` in `Truncation.lean`). `nRound U` counts the rounding events.
* `roundF b` is a concrete rounding: every real and imaginary part goes to `b` mantissa
  bits, truncated, with an unbounded exponent. Its relative error is at most `2^(1-b)`
  (`roundF_relErr`).

## The results

* `evalR_dist`: after the rounded run of `U` the state is within
  `((1 + ε)^nRound U - 1) · ‖ψ‖` of the exact one. Gates are unitary, so the errors add
  instead of multiplying, and the bound is about `nRound U · ε` while that is small
  (`one_add_pow_sub_one_le`).
* `rounded_orderFindingIdeal_success_ge`: for every rounding with relative error `ε`, the
  ideal order-finding circuit succeeds with probability at least
  `κ / log(log₂ N + 1) - D · (2 + D)`, where `D = (1 + ε)^(2m+2) - 1` and `m` is the
  number of exponent qubits.
* `float_orderFindingIdeal_success_ge_half`: so with `b` mantissa bits, if
  `(2m + 2) · 2^(3-b) ≤ κ / (6 · log(log₂ N + 1))`, the success probability is at least
  half of the exact bound. The number of bits needed grows like `log₂ m`, not like `m`.

## Scope

* The count `2m + 2` treats the high-level gates `idealCtrlModMul` and `QFT` as one gate
  each. `evalR_dist` holds for any `Gate`, so a circuit written with finer gates gets the
  same bound with its own `nRound`. A decomposition into `n^(2+ε)` elementary gates
  needs about `2 log₂ n` more bits. `Lowered.lean` proves this for the lowered `LowGate`
  circuit at ForShor's own gate count.
* The exponent is unbounded. The smallest amplitude in Shor's circuit is about
  `2^(-m/2)`, so the exponent field needs about `log₂ m` bits, e.g. 12 bits for
  RSA-2048. `Underflow.lean` proves a bound with a fixed exponent floor.
* Probabilities are read with the Born rule on the unnormalised rounded state, the same
  convention as `Truncation.lean`.
-/

namespace Shor
namespace Model
namespace Precision

open Classical

/-! ## Rounded evaluation with any rounding -/

/-- Evaluate a gate, applying `R` after every gate. -/
noncomputable def evalR (R : State → State) : Gate → State → State
  | Gate.id, ψ => ψ
  | Gate.seq U V, ψ => evalR R V (evalR R U ψ)
  | U, ψ => R (evalG U ψ)

/-- The number of rounding events in `evalR`. -/
def nRound : Gate → ℕ
  | Gate.id => 0
  | Gate.seq U V => nRound U + nRound V
  | _ => 1

theorem evalT_eq_evalR (b : ℕ) (U : Gate) (ψ : State) :
    evalT b U ψ = evalR (roundState b) U ψ := by
  induction U generalizing ψ <;> simp_all [evalT, evalR]

/-- One rounded gate. -/
theorem evalR_dist_prim {R : State → State} {ε : ℝ}
    (hR : ∀ ψ, ‖R ψ - ψ‖ ≤ ε * ‖ψ‖) (U : Gate) (ψ : State) :
    ‖R (evalG U ψ) - evalG U ψ‖ ≤ ((1 + ε) ^ 1 - 1) * ‖ψ‖ := by
  have := hR (evalG U ψ)
  rw [LinearIsometryEquiv.norm_map] at this
  simpa using this

/-- **Errors add.** The rounded run stays within `((1 + ε)^nRound U - 1) · ‖ψ‖` of the
exact run. -/
theorem evalR_dist {R : State → State} {ε : ℝ} (hε : 0 ≤ ε)
    (hR : ∀ ψ, ‖R ψ - ψ‖ ≤ ε * ‖ψ‖) (U : Gate) (ψ : State) :
    ‖evalR R U ψ - evalG U ψ‖ ≤ ((1 + ε) ^ nRound U - 1) * ‖ψ‖ := by
  induction U generalizing ψ
  case id => simp [evalR, nRound, evalG]
  case seq U V ihU ihV =>
    set φ := evalR R U ψ
    set φ0 := evalG U ψ
    have hU := ihU ψ
    have hV := ihV φ
    have hφ : ‖φ‖ ≤ (1 + ε) ^ nRound U * ‖ψ‖ := by
      have h1 : ‖φ‖ ≤ ‖φ0‖ + ‖φ - φ0‖ := by
        calc ‖φ‖ = ‖φ0 + (φ - φ0)‖ := by congr 1; abel
          _ ≤ _ := norm_add_le _ _
      rw [show ‖φ0‖ = ‖ψ‖ from LinearIsometryEquiv.norm_map _ _] at h1
      nlinarith
    have hiso : ‖evalG V φ - evalG V φ0‖ = ‖φ - φ0‖ := by
      rw [← map_sub, LinearIsometryEquiv.norm_map]
    have haV : 0 ≤ (1 + ε) ^ nRound V - 1 := by
      have := one_le_pow₀ (n := nRound V) (by linarith : (1 : ℝ) ≤ 1 + ε)
      linarith
    have hstep : evalR R (U ;; V) ψ - evalG (U ;; V) ψ
        = (evalR R V φ - evalG V φ) + (evalG V φ - evalG V φ0) := by
      show evalR R V φ - evalG V φ0 = _
      abel
    rw [hstep, nRound, pow_add]
    calc ‖(evalR R V φ - evalG V φ) + (evalG V φ - evalG V φ0)‖
        ≤ ‖evalR R V φ - evalG V φ‖ + ‖evalG V φ - evalG V φ0‖ := norm_add_le _ _
      _ ≤ ((1 + ε) ^ nRound V - 1) * ((1 + ε) ^ nRound U * ‖ψ‖)
            + ((1 + ε) ^ nRound U - 1) * ‖ψ‖ := by
          rw [hiso]
          exact add_le_add (hV.trans (mul_le_mul_of_nonneg_left hφ haV)) hU
      _ = ((1 + ε) ^ nRound U * (1 + ε) ^ nRound V - 1) * ‖ψ‖ := by ring
  all_goals exact evalR_dist_prim hR _ ψ

/-- `(1 + ε)^g - 1 ≤ 2 g ε` while `g ε ≤ 1/2`. -/
theorem one_add_pow_sub_one_le {ε : ℝ} (hε : 0 ≤ ε) :
    ∀ g : ℕ, (g : ℝ) * ε ≤ 1 / 2 → (1 + ε) ^ g - 1 ≤ 2 * g * ε
  | 0, _ => by simp
  | g + 1, h => by
      have hg : (g : ℝ) * ε ≤ 1 / 2 := by push_cast at h; nlinarith
      have ih := one_add_pow_sub_one_le hε g hg
      push_cast at h ⊢
      rw [pow_succ]
      nlinarith

/-! ## Floating-point rounding with `b` mantissa bits -/

theorem abs_truncR_sub_le (b : ℕ) (y : ℝ) : |truncR b y - y| ≤ 1 / 2 ^ b := by
  have h2 : (0 : ℝ) < 2 ^ b := by positivity
  unfold truncR
  split_ifs with hy
  · have hf : (⌊y * 2 ^ b⌋₊ : ℝ) ≤ y * 2 ^ b := Nat.floor_le (by positivity)
    have hl : y * 2 ^ b < ⌊y * 2 ^ b⌋₊ + 1 := Nat.lt_floor_add_one _
    rw [abs_sub_comm, abs_of_nonneg (by rw [sub_nonneg, div_le_iff₀ h2]; exact hf),
      sub_le_iff_le_add, ← add_div, le_div_iff₀ h2]
    linarith
  · have hy' : 0 ≤ -y := by linarith
    have hf : (⌊-y * 2 ^ b⌋₊ : ℝ) ≤ -y * 2 ^ b := Nat.floor_le (by positivity)
    have hl : -y * 2 ^ b < ⌊-y * 2 ^ b⌋₊ + 1 := Nat.lt_floor_add_one _
    have he : -((⌊-y * 2 ^ b⌋₊ : ℝ) / 2 ^ b) - y = -y - (⌊-y * 2 ^ b⌋₊ : ℝ) / 2 ^ b := by ring
    rw [he, abs_of_nonneg (by rw [sub_nonneg, div_le_iff₀ h2]; exact hf),
      sub_le_iff_le_add, ← add_div, le_div_iff₀ h2]
    linarith

/-- Round `x` to `b` mantissa bits: scale by `2^e` with `|x| < 2^e ≤ 2|x|`, truncate the
mantissa onto `2^-b · ℤ`, scale back. -/
noncomputable def flR (b : ℕ) (x : ℝ) : ℝ :=
  if x = 0 then 0 else
    (2 : ℝ) ^ (Int.log 2 |x| + 1) * truncR b (x / (2 : ℝ) ^ (Int.log 2 |x| + 1))

/-- The relative error of `flR b` is at most `2^(1-b)`. -/
theorem abs_flR_sub_le (b : ℕ) (x : ℝ) : |flR b x - x| ≤ 2 / 2 ^ b * |x| := by
  unfold flR
  split_ifs with hx
  · simp [hx]
  · have hax : 0 < |x| := abs_pos.mpr hx
    set e := Int.log 2 |x| + 1
    have he : (0 : ℝ) < 2 ^ e := by positivity
    have hlow : (2 : ℝ) ^ Int.log 2 |x| ≤ |x| := Int.zpow_log_le_self (by norm_num) hax
    have hE : (2 : ℝ) ^ e = 2 * 2 ^ Int.log 2 |x| := by
      rw [zpow_add₀ (by norm_num), zpow_one, mul_comm]
    have hsplit : 2 ^ e * truncR b (x / 2 ^ e) - x = 2 ^ e * (truncR b (x / 2 ^ e) - x / 2 ^ e) := by
      field_simp
    rw [hsplit, abs_mul, abs_of_pos he]
    calc 2 ^ e * |truncR b (x / 2 ^ e) - x / 2 ^ e| ≤ 2 ^ e * (1 / 2 ^ b) :=
          mul_le_mul_of_nonneg_left (abs_truncR_sub_le b _) he.le
      _ ≤ 2 * |x| * (1 / 2 ^ b) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rw [hE]
          linarith
      _ = 2 / 2 ^ b * |x| := by ring

@[simp] theorem flR_zero (b : ℕ) : flR b 0 = 0 := by simp [flR]

/-- Round both parts of a complex number to `b` mantissa bits. -/
noncomputable def flC (b : ℕ) (z : ℂ) : ℂ := ⟨flR b z.re, flR b z.im⟩

@[simp] theorem flC_zero (b : ℕ) : flC b 0 = 0 := by
  apply Complex.ext <;> simp [flC]

theorem normSq_flC_sub_le (b : ℕ) (z : ℂ) :
    Complex.normSq (flC b z - z) ≤ (2 / 2 ^ b) ^ 2 * Complex.normSq z := by
  have h1 := abs_flR_sub_le b z.re
  have h2 := abs_flR_sub_le b z.im
  have hc : 0 ≤ 2 / (2 : ℝ) ^ b := by positivity
  have s1 : (flR b z.re - z.re) ^ 2 ≤ (2 / 2 ^ b) ^ 2 * z.re ^ 2 := by
    rw [← sq_abs (flR b z.re - z.re), ← sq_abs z.re, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have s2 : (flR b z.im - z.im) ^ 2 ≤ (2 / 2 ^ b) ^ 2 * z.im ^ 2 := by
    rw [← sq_abs (flR b z.im - z.im), ← sq_abs z.im, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  rw [Complex.normSq_apply, Complex.normSq_apply]
  simp only [flC, Complex.sub_re, Complex.sub_im]
  nlinarith

/-- Round every amplitude to `b` mantissa bits. -/
noncomputable def roundF (b : ℕ) (ψ : State) : State :=
  Finsupp.mapRange (flC b) (flC_zero b) ψ

theorem norm_sq_eq_sum_of_subset (f : State) {s : Finset ModelBasis} (hs : f.support ⊆ s) :
    ‖f‖ ^ 2 = ∑ β ∈ s, Complex.normSq (f β) := by
  rw [norm_sq_eq_sum]
  apply Finset.sum_subset hs
  intro β _ hβ
  rw [Finsupp.notMem_support_iff.mp hβ, map_zero]

/-- **`b` mantissa bits give relative error `2^(1-b)`.** -/
theorem roundF_relErr (b : ℕ) (ψ : State) : ‖roundF b ψ - ψ‖ ≤ 2 / 2 ^ b * ‖ψ‖ := by
  have hsub : (roundF b ψ - ψ).support ⊆ ψ.support := by
    intro β hβ
    rw [Finsupp.mem_support_iff] at hβ ⊢
    intro h0
    apply hβ
    simp [roundF, h0]
  have hsq : ‖roundF b ψ - ψ‖ ^ 2 ≤ (2 / 2 ^ b * ‖ψ‖) ^ 2 := by
    rw [norm_sq_eq_sum_of_subset _ hsub, mul_pow, norm_sq_eq_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro β _
    simpa [roundF] using normSq_flC_sub_le b (ψ β)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq

/-! ## Measurement with an unnormalised state -/

/-- A weighted outcome probability moves by at most `(‖φ‖ + ‖φ0‖) · ‖φ - φ0‖`. -/
theorem probability_of_success_sub_le {Circ Circ0 : Type} (T : ℕ → ℕ) (verify : ℕ → Bool)
    (x : Reg) (r Q : ℕ) (C : Circ) (C0 : Circ0) (ev : Circ → State → State)
    (ev0 : Circ0 → State → State) (ψ : State) :
    |probability_of_success (qs := qs) ev T verify x r Q C ψ
        - probability_of_success (qs := qs) ev0 T verify x r Q C0 ψ|
      ≤ (‖ev C ψ‖ + ‖ev0 C0 ψ‖) * ‖ev C ψ - ev0 C0 ψ‖ := by
  set φ := ev C ψ
  set φ0 := ev0 C0 ψ
  unfold probability_of_success
  rw [← Finset.sum_sub_distrib]
  calc |∑ o : Fin Q, (r_found (T := T) verify o.1 Q r * MeasureClass.probMeas (qs := qs) x o.1 φ
          - r_found (T := T) verify o.1 Q r * MeasureClass.probMeas (qs := qs) x o.1 φ0)|
      ≤ ∑ o : Fin Q, ‖MeasureClass.measProj (qs := qs) x o.1 (φ + φ0)‖
            * ‖MeasureClass.measProj (qs := qs) x o.1 (φ - φ0)‖ := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun o _ => ?_)
        rw [← mul_sub, abs_mul]
        have hw : |r_found (T := T) verify o.1 Q r| ≤ 1 := by
          unfold r_found
          split_ifs <;> simp
        have hd := measProj_sqdiff_le (qs := qs) x o.1 φ φ0
        simp only [MeasureClass.probMeas]
        calc _ ≤ 1 * |‖MeasureClass.measProj (qs := qs) x o.1 φ‖ ^ 2
                  - ‖MeasureClass.measProj (qs := qs) x o.1 φ0‖ ^ 2| :=
              mul_le_mul_of_nonneg_right hw (abs_nonneg _)
          _ ≤ _ := by rw [one_mul]; exact hd
    _ ≤ ‖φ + φ0‖ * ‖φ - φ0‖ := measProj_cauchy_prefix (qs := qs) x Q _ _
    _ ≤ (‖φ‖ + ‖φ0‖) * ‖φ - φ0‖ :=
        mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)

/-! ## Shor with relative rounding -/

@[simp] theorem nRound_H (q : ℕ) : nRound (Gate.H q) = 1 := rfl
@[simp] theorem nRound_seq (U V : Gate) : nRound (U ;; V) = nRound U + nRound V := rfl
@[simp] theorem nRound_id : nRound Gate.id = 0 := rfl
@[simp] theorem nRound_idealCtrlModMul (c N : ℕ) (data : Reg) (ctrl : ℕ) :
    nRound (Gate.idealCtrlModMul c N data ctrl) = 1 := rfl
@[simp] theorem nRound_adj (U : Gate) : nRound (Gate.adj U) = 1 := rfl
@[simp] theorem nRound_X (q : ℕ) : nRound (Gate.X q) = 1 := rfl

theorem nRound_foldl_H (l : List ℕ) (acc : Gate) :
    nRound (l.foldl (fun acc q => Gate.H q ;; acc) acc) = l.length + nRound acc := by
  induction l generalizing acc with
  | nil => simp
  | cons q l ih =>
      rw [List.foldl_cons, ih, nRound_seq, nRound_H, List.length_cons]
      ring

theorem nRound_modExpIdealSteps (a N : ℕ) (data : Reg) :
    ∀ (e : ℕ) (l : List ℕ), nRound (modExpIdealSteps qs a N data e l) = l.length
  | _, [] => rfl
  | e, c :: l => by
      rw [modExpIdealSteps, nRound_seq, nRound_modExpIdealSteps a N data (e + 1) l,
        List.length_cons, nRound_idealCtrlModMul]
      ring

theorem nRound_initY1_le (y : Reg) : nRound (initY1 y) ≤ 1 := by
  unfold initY1
  split <;> simp

/-- The ideal circuit has at most `2m + 2` rounding events, `m` the exponent width. -/
theorem nRound_orderFindingIdeal_le (a N : ℕ) (x y : ExtReg) :
    nRound (orderFindingIdeal qs a N x y) ≤ 2 * regSize x.active + 2 := by
  have h1 := nRound_initY1_le y.active
  have hH : nRound (H_reg x.active) = regSize x.active := by
    unfold H_reg regQubits
    rw [nRound_foldl_H]
    simp [nRound, regSize, Reg.width]
  have hM : nRound (modExpIdeal' qs a N x.active y.active) = regSize x.active := by
    unfold modExpIdeal'
    rw [nRound_modExpIdealSteps]
    rfl
  show nRound (H_reg x.active) + (nRound (initY1 y.active)
      + (nRound (modExpIdeal' qs a N x.active y.active) + nRound (IQFT x))) ≤ _
  rw [hH, hM]
  simp only [IQFT, nRound_adj]
  omega

/-- **Shor with any relative-error rounding.** With `D = (1 + ε)^(2m+2) - 1`, the rounded
ideal circuit succeeds with probability at least `κ / log(log₂ N + 1) - D · (2 + D)`. -/
theorem rounded_orderFindingIdeal_success_ge {R : State → State} {ε : ℝ} (hε : 0 ≤ ε)
    (hR : ∀ ψ, ‖R ψ - ψ‖ ≤ ε * ‖ψ‖)
    (T : ℕ → ℕ) (hT : ContinuedFractionSearchComplete T) (inst : ShorOrderFindingInstance)
    (x y : ExtReg) (b0 : ModelBasis)
    (hm : regSize x.active = Nat.log2 (2 * inst.N ^ 2))
    (hn : regSize y.active = Nat.log2 (2 * inst.N))
    (hinput : IdealOrderFindingInput qs x y b0) :
    probability_of_success (qs := qs) (evalR R) T
        (fun d => decide ((inst.a ^ d) % inst.N = 1)) x.active
        (ord inst.a inst.N inst.coprime) (ASize x.active)
        (orderFindingIdeal qs inst.a inst.N x y) (ket b0)
      ≥ κ / Real.log ((Nat.log2 inst.N : ℝ) + 1)
        - ((1 + ε) ^ (2 * regSize x.active + 2) - 1)
          * (2 + ((1 + ε) ^ (2 * regSize x.active + 2) - 1)) := by
  set C := orderFindingIdeal qs inst.a inst.N x y
  set D := (1 + ε) ^ (2 * regSize x.active + 2) - 1
  have hideal := Shor_correct (qs := qs) T hT inst x y b0 hm hn hinput
  unfold ShorCorrect at hideal
  have hket : ‖ket b0‖ = 1 := by
    have h := norm_sq_eq_sum_of_subset (ket b0) (s := {b0}) Finsupp.support_single_subset
    rw [Finset.sum_singleton, ket, Finsupp.single_eq_same, map_one] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h
  have hD0 : 0 ≤ D := by
    have := one_le_pow₀ (n := 2 * regSize x.active + 2) (by linarith : (1 : ℝ) ≤ 1 + ε)
    simp only [D]
    linarith
  have hdist : ‖evalR R C (ket b0) - evalG C (ket b0)‖ ≤ D := by
    have h := evalR_dist hε hR C (ket b0)
    rw [hket, mul_one] at h
    refine h.trans ?_
    have := pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ 1 + ε) (nRound_orderFindingIdeal_le
      inst.a inst.N x y)
    simp only [D]
    linarith
  have hexact : ‖evalG C (ket b0)‖ = 1 := by rw [LinearIsometryEquiv.norm_map, hket]
  have hround : ‖evalR R C (ket b0)‖ ≤ 1 + D := by
    have : ‖evalR R C (ket b0)‖ ≤ ‖evalG C (ket b0)‖ + ‖evalR R C (ket b0) - evalG C (ket b0)‖ :=
      by
        calc _ = ‖evalG C (ket b0) + (evalR R C (ket b0) - evalG C (ket b0))‖ := by
              congr 1; abel
          _ ≤ _ := norm_add_le _ _
    linarith
  have hsub := probability_of_success_sub_le T (fun d => decide ((inst.a ^ d) % inst.N = 1))
    x.active (ord inst.a inst.N inst.coprime) (ASize x.active) C C (evalR R)
    (fun U ψ => evalG U ψ) (ket b0)
  have hfac : (‖evalR R C (ket b0)‖ + ‖evalG C (ket b0)‖)
      * ‖evalR R C (ket b0) - evalG C (ket b0)‖ ≤ (2 + D) * D := by
    rw [hexact]
    apply mul_le_mul (by linarith) hdist (norm_nonneg _) (by linarith)
  have hle := (abs_le.mp (hsub.trans hfac)).1
  have hid : probability_of_success (qs := qs) (fun U ψ => evalG U ψ) T
      (fun d => decide ((inst.a ^ d) % inst.N = 1)) x.active
      (ord inst.a inst.N inst.coprime) (ASize x.active) C (ket b0)
      ≥ κ / Real.log ((Nat.log2 inst.N : ℝ) + 1) := hideal
  have h1 := neg_le_sub_iff_le_add.mp hle
  rw [mul_comm] at h1
  exact sub_le_iff_le_add.mpr (le_trans hid h1)

/-- **`O(log m)` mantissa bits suffice.** If
`(2m + 2) · 2^(3-b) ≤ κ / (6 · log(log₂ N + 1))`, the floating-point run with `b`
mantissa bits succeeds with at least half the exact bound. -/
theorem float_orderFindingIdeal_success_ge_half (b : ℕ)
    (T : ℕ → ℕ) (hT : ContinuedFractionSearchComplete T) (inst : ShorOrderFindingInstance)
    (x y : ExtReg) (b0 : ModelBasis)
    (hm : regSize x.active = Nat.log2 (2 * inst.N ^ 2))
    (hn : regSize y.active = Nat.log2 (2 * inst.N))
    (hinput : IdealOrderFindingInput qs x y b0)
    (hbits : ((2 * regSize x.active + 2 : ℕ) : ℝ) * (8 / 2 ^ b)
      ≤ κ / (6 * Real.log ((Nat.log2 inst.N : ℝ) + 1))) :
    probability_of_success (qs := qs) (evalR (roundF b)) T
        (fun d => decide ((inst.a ^ d) % inst.N = 1)) x.active
        (ord inst.a inst.N inst.coprime) (ASize x.active)
        (orderFindingIdeal qs inst.a inst.N x y) (ket b0)
      ≥ κ / (2 * Real.log ((Nat.log2 inst.N : ℝ) + 1)) := by
  set g := 2 * regSize x.active + 2
  set ε : ℝ := 2 / 2 ^ b
  set L := Real.log ((Nat.log2 inst.N : ℝ) + 1)
  have hε : 0 ≤ ε := by positivity
  have hmain := rounded_orderFindingIdeal_success_ge hε (roundF_relErr b) T hT inst x y b0
    hm hn hinput
  -- κ / L ≤ 1, since the success probability is at most one; we only need κ / (6L) ≤ 1/2.
  have hκ : 0 < κ := by unfold κ; positivity
  have hN : 2 ≤ inst.N := by have := inst.range; omega
  have hL : 0 < L := by
    apply Real.log_pos
    have : (1 : ℝ) ≤ (Nat.log2 inst.N : ℝ) := by
      have : 1 ≤ Nat.log2 inst.N := by
        rw [Nat.log2_eq_log_two]
        exact Nat.le_log_of_pow_le (by norm_num) (by simpa using hN)
      exact_mod_cast this
    linarith
  have hκL : κ / L ≤ 3 := by
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hκ1 : κ ≤ 1 / 9 := by
      unfold κ
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    -- L ≥ log 2 > 0.69 when log₂ N ≥ 1
    have hL2 : Real.log 2 ≤ L := by
      apply Real.log_le_log (by norm_num)
      have : 1 ≤ Nat.log2 inst.N := by
        rw [Nat.log2_eq_log_two]
        exact Nat.le_log_of_pow_le (by norm_num) (by simpa using hN)
      have : (1 : ℝ) ≤ (Nat.log2 inst.N : ℝ) := by exact_mod_cast this
      linarith
    have hlog2 : (0.69 : ℝ) < Real.log 2 := by
      have := Real.log_two_gt_d9
      linarith
    rw [div_le_iff₀ hL]
    linarith
  have hsmall : (g : ℝ) * ε ≤ 1 / 2 := by
    have h1 : (g : ℝ) * (8 / 2 ^ b) ≤ κ / (6 * L) := by simpa [g] using hbits
    have h2 : κ / (6 * L) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have := (div_le_iff₀ hL).mp hκL
      linarith
    have h3 : (g : ℝ) * ε = (g : ℝ) * (8 / 2 ^ b) / 4 := by simp only [ε]; ring
    rw [h3]
    have : 0 ≤ (g : ℝ) * (8 / 2 ^ b) := by positivity
    linarith
  have hD := one_add_pow_sub_one_le hε g hsmall
  set D := (1 + ε) ^ g - 1
  have hD0 : 0 ≤ D := by
    have := one_le_pow₀ (n := g) (by linarith : (1 : ℝ) ≤ 1 + ε)
    simp only [D]
    linarith
  have hD1 : D ≤ 1 := by linarith
  have hDκ : D ≤ κ / (6 * L) := by
    have : 2 * (g : ℝ) * ε = (g : ℝ) * (8 / 2 ^ b) / 2 := by simp only [ε]; ring
    have h1 : (g : ℝ) * (8 / 2 ^ b) ≤ κ / (6 * L) := by simpa [g] using hbits
    have : 0 ≤ (g : ℝ) * (8 / 2 ^ b) := by positivity
    linarith
  have hloss : D * (2 + D) ≤ κ / (2 * L) := by
    have h3 : D * (2 + D) ≤ 3 * D := by nlinarith
    have : 3 * (κ / (6 * L)) = κ / (2 * L) := by field_simp; ring
    linarith
  have hhalf : κ / L - κ / (2 * L) = κ / (2 * L) := by field_simp; ring
  simp only [g, ε, D] at hmain hloss
  linarith

#print axioms rounded_orderFindingIdeal_success_ge
#print axioms float_orderFindingIdeal_success_ge_half

end Precision
end Model
end Shor
