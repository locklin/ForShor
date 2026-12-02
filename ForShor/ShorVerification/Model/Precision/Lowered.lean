import ForShor.ShorVerification.Model.Precision.Relative
import ForShor.ShorVerification.Model.Standard.LowGates
import ForShor.ShorVerification.Implementation.Shor.Main

/-!
# Floating-point amplitudes on the lowered circuit

`Relative.lean` counts one rounding per high-level gate, so a whole modular
multiplication is rounded once. This file uses the lowered circuit of
`Shor_correct_approx_lowered` and ForShor's own gate count.

## The model

`evalRL M R` runs a `LowGate` circuit in the model. After a primitive gate `U` it applies
the rounding `R` exactly `gateCount M U` times. Elementary gates (`H`, `X`, `Phase`,
`CNOT`, `Toffoli`) have cost `1`. An arithmetic gate such as `AddScaled` has the cost
that the model `M` gives it, so it gets one rounding for each elementary gate it stands
for. A gate of cost `0` does not round.

## The results

* `evalRL_dist`: the rounded run is within `((1 + ε)^gateCount M U - 1) · ‖ψ‖` of the
  exact run.
* `rounded_lowered_success_ge`: with the hypotheses of ForShor's lowered correctness
  theorem, at the precision `shorPrecision`, the rounded run succeeds with probability at
  least `κ / (2 · log(log₂ N + 1)) - D · (2 + D)`, with `D = (1 + ε)^g - 1` and `g` the
  gate count of the lowered circuit.
* `float_lowered_success_ge_quarter`: with `b` mantissa bits and
  `g · 2^(3-b) ≤ κ / (6 · log(log₂ N + 1))`, the success probability is at least
  `κ / (4 · log(log₂ N + 1))`.
* `float_lowered_success_asymptotic`: combined with ForShor's `O(n^(2+ε))` gate count.
  For an admissible policy with exponent at most `1 + ε`, there are `C > 0` and `n₀` such
  that `C · n^(2+ε) · 2^(3-b) ≤ κ / (6 · log(log₂ N + 1))` is sufficient for every
  `n ≥ n₀`. So about `(2 + ε) · log₂ n + log₂ log₂ n + const` mantissa bits are enough.
  The constant `C` is not explicit, so this gives no number for RSA-2048.
-/

namespace Shor
namespace Model
namespace Precision

open Classical

/-! ## Rounded evaluation of low gates -/

/-- Evaluate a low gate. After a primitive gate of cost `w`, apply `R` `w` times. -/
noncomputable def evalRL (M : LowGateCostModel) (R : State → State) : LowGate → State → State
  | LowGate.id, ψ => ψ
  | LowGate.seq U V, ψ => evalRL M R V (evalRL M R U ψ)
  | U, ψ => R^[LowGate.gateCount M U] (evalLG U ψ)

/-- `w` roundings in a row. -/
theorem iterate_dist {R : State → State} {ε : ℝ} (hε : 0 ≤ ε)
    (hR : ∀ ψ, ‖R ψ - ψ‖ ≤ ε * ‖ψ‖) :
    ∀ (w : ℕ) (φ : State), ‖R^[w] φ - φ‖ ≤ ((1 + ε) ^ w - 1) * ‖φ‖
  | 0, φ => by simp
  | w + 1, φ => by
      rw [Function.iterate_succ_apply']
      set z := R^[w] φ
      have ih := iterate_dist hε hR w φ
      have hz : ‖z‖ ≤ (1 + ε) ^ w * ‖φ‖ := by
        have : ‖z‖ ≤ ‖φ‖ + ‖z - φ‖ := by
          calc ‖z‖ = ‖φ + (z - φ)‖ := by congr 1; abel
            _ ≤ _ := norm_add_le _ _
        nlinarith
      calc ‖R z - φ‖ = ‖(R z - z) + (z - φ)‖ := by congr 1; abel
        _ ≤ ‖R z - z‖ + ‖z - φ‖ := norm_add_le _ _
        _ ≤ ε * ((1 + ε) ^ w * ‖φ‖) + ((1 + ε) ^ w - 1) * ‖φ‖ :=
            add_le_add ((hR z).trans (mul_le_mul_of_nonneg_left hz hε)) ih
        _ = ((1 + ε) ^ (w + 1) - 1) * ‖φ‖ := by ring

theorem evalRL_dist_prim {M : LowGateCostModel} {R : State → State} {ε : ℝ} (hε : 0 ≤ ε)
    (hR : ∀ ψ, ‖R ψ - ψ‖ ≤ ε * ‖ψ‖) (U : LowGate) (ψ : State) :
    ‖R^[LowGate.gateCount M U] (evalLG U ψ) - evalLG U ψ‖
      ≤ ((1 + ε) ^ LowGate.gateCount M U - 1) * ‖ψ‖ := by
  have := iterate_dist hε hR (LowGate.gateCount M U) (evalLG U ψ)
  rwa [LinearIsometryEquiv.norm_map] at this

/-- **Errors add, at ForShor's gate count.** -/
theorem evalRL_dist {M : LowGateCostModel} {R : State → State} {ε : ℝ} (hε : 0 ≤ ε)
    (hR : ∀ ψ, ‖R ψ - ψ‖ ≤ ε * ‖ψ‖) (U : LowGate) (ψ : State) :
    ‖evalRL M R U ψ - evalLG U ψ‖ ≤ ((1 + ε) ^ LowGate.gateCount M U - 1) * ‖ψ‖ := by
  induction U generalizing ψ
  case id => simp [evalRL, evalLG, LowGate.gateCount]
  case seq U V ihU ihV =>
    set φ := evalRL M R U ψ
    set φ0 := evalLG U ψ
    have hU := ihU ψ
    have hV := ihV φ
    have hφ : ‖φ‖ ≤ (1 + ε) ^ LowGate.gateCount M U * ‖ψ‖ := by
      have h1 : ‖φ‖ ≤ ‖φ0‖ + ‖φ - φ0‖ := by
        calc ‖φ‖ = ‖φ0 + (φ - φ0)‖ := by congr 1; abel
          _ ≤ _ := norm_add_le _ _
      rw [show ‖φ0‖ = ‖ψ‖ from LinearIsometryEquiv.norm_map _ _] at h1
      nlinarith
    have hiso : ‖evalLG V φ - evalLG V φ0‖ = ‖φ - φ0‖ := by
      rw [← map_sub, LinearIsometryEquiv.norm_map]
    have haV : 0 ≤ (1 + ε) ^ LowGate.gateCount M V - 1 := by
      have := one_le_pow₀ (n := LowGate.gateCount M V) (by linarith : (1 : ℝ) ≤ 1 + ε)
      linarith
    have hstep : evalRL M R (U ;; V) ψ - evalLG (U ;; V) ψ
        = (evalRL M R V φ - evalLG V φ) + (evalLG V φ - evalLG V φ0) := by
      show evalRL M R V φ - evalLG V φ0 = _
      abel
    rw [hstep, LowGate.gateCount, pow_add]
    calc ‖(evalRL M R V φ - evalLG V φ) + (evalLG V φ - evalLG V φ0)‖
        ≤ ‖evalRL M R V φ - evalLG V φ‖ + ‖evalLG V φ - evalLG V φ0‖ := norm_add_le _ _
      _ ≤ ((1 + ε) ^ LowGate.gateCount M V - 1)
              * ((1 + ε) ^ LowGate.gateCount M U * ‖ψ‖)
            + ((1 + ε) ^ LowGate.gateCount M U - 1) * ‖ψ‖ := by
          rw [hiso]
          exact add_le_add (hV.trans (mul_le_mul_of_nonneg_left hφ haV)) hU
      _ = ((1 + ε) ^ LowGate.gateCount M U * (1 + ε) ^ LowGate.gateCount M V - 1)
            * ‖ψ‖ := by ring
  all_goals exact evalRL_dist_prim hε hR _ ψ

/-! ## Arithmetic shared by the corollaries -/

theorem norm_ket (b0 : ModelBasis) : ‖ket b0‖ = 1 := by
  have h := norm_sq_eq_sum_of_subset (ket b0) (s := {b0}) Finsupp.support_single_subset
  rw [Finset.sum_singleton, ket, Finsupp.single_eq_same, map_one] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h

/-- With `b` mantissa bits and `g · 2^(3-b) ≤ t ≤ 1/2`, the loss term is at most `3t/2`. -/
theorem float_loss_le {g b : ℕ} {t : ℝ} (ht : t ≤ 1 / 2) (h : (g : ℝ) * (8 / 2 ^ b) ≤ t) :
    ((1 + 2 / 2 ^ b) ^ g - 1) * (2 + ((1 + 2 / 2 ^ b) ^ g - 1)) ≤ 3 * t / 2 := by
  set ε : ℝ := 2 / 2 ^ b
  have hε : 0 ≤ ε := by positivity
  have h0 : 0 ≤ (g : ℝ) * (8 / 2 ^ b) := by positivity
  have hge : (g : ℝ) * ε = (g : ℝ) * (8 / 2 ^ b) / 4 := by simp only [ε]; ring
  have hsmall : (g : ℝ) * ε ≤ 1 / 2 := by rw [hge]; linarith
  have hD := one_add_pow_sub_one_le hε g hsmall
  set D := (1 + ε) ^ g - 1
  have hD0 : 0 ≤ D := by
    have := one_le_pow₀ (n := g) (by linarith : (1 : ℝ) ≤ 1 + ε)
    simp only [D]
    linarith
  have hDt : D ≤ t / 2 := by
    have : 2 * (g : ℝ) * ε = (g : ℝ) * (8 / 2 ^ b) / 2 := by simp only [ε]; ring
    linarith
  nlinarith

/-- `κ / log(log₂ N + 1) ≤ 3` and the logarithm is positive, for every Shor instance. -/
theorem kappa_div_log_le (inst : ShorOrderFindingInstance) :
    0 < Real.log ((Nat.log2 inst.N : ℝ) + 1)
      ∧ κ / Real.log ((Nat.log2 inst.N : ℝ) + 1) ≤ 3 := by
  set L := Real.log ((Nat.log2 inst.N : ℝ) + 1)
  have hN : 2 ≤ inst.N := by have := inst.range; omega
  have h1 : (1 : ℝ) ≤ (Nat.log2 inst.N : ℝ) := by
    have : 1 ≤ Nat.log2 inst.N := by
      rw [Nat.log2_eq_log_two]
      exact Nat.le_log_of_pow_le (by norm_num) (by simpa using hN)
    exact_mod_cast this
  have hL2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by linarith)
  have hlog2 : (0.69 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hL : 0 < L := by linarith
  refine ⟨hL, ?_⟩
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hκ1 : κ ≤ 1 / 9 := by
    unfold κ
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  rw [div_le_iff₀ hL]
  linarith

/-! ## The lowered circuit -/

/-- **Lowered Shor with any relative-error rounding.** -/
theorem rounded_lowered_success_ge {R : State → State} {ε : ℝ} (hε : 0 ≤ ε)
    (hR : ∀ ψ, ‖R ψ - ψ‖ ≤ ε * ‖ψ‖)
    (T : ℕ → ℕ) (hT : ContinuedFractionSearchComplete T) (inst : ShorOrderFindingInstance)
    (P : ShorLoweringPolicy) (hP : P.Admissible) (x y work scratch : ExtReg) (flag : ℕ)
    (b0 : ModelBasis)
    (hm : regSize x.active = Nat.log2 (2 * inst.N ^ 2))
    (hn : regSize y.active = Nat.log2 (2 * inst.N))
    (hready : LoweredShorReady qs P (shorPrecision inst.N x.active) inst.a inst.N x y work
      scratch flag b0)
    (hws : Policy.GateWorkspaceOK P hready.circuit) :
    probability_of_success (qs := qs) (evalRL P.resourceModel.toCostModel R) T
        (fun d => decide ((inst.a ^ d) % inst.N = 1)) x.active
        (ord inst.a inst.N inst.coprime) (ASize x.active)
        (Policy.lowerGate P hready.circuit hws) (ket b0)
      ≥ κ / (2 * Real.log ((Nat.log2 inst.N : ℝ) + 1))
        - ((1 + ε) ^ LowGate.gateCount P.resourceModel.toCostModel
              (Policy.lowerGate P hready.circuit hws) - 1)
          * (2 + ((1 + ε) ^ LowGate.gateCount P.resourceModel.toCostModel
              (Policy.lowerGate P hready.circuit hws) - 1)) := by
  set M := P.resourceModel.toCostModel
  set C := Policy.lowerGate P hready.circuit hws
  set D := (1 + ε) ^ LowGate.gateCount M C - 1
  have hideal := Shor_correct_approx_lowered (qs := qs) T hT inst P hP x y work scratch flag
    b0 hm hn (shorPrecision inst.N x.active) le_rfl hready hws
  have hket := norm_ket b0
  have hD0 : 0 ≤ D := by
    have := one_le_pow₀ (n := LowGate.gateCount M C) (by linarith : (1 : ℝ) ≤ 1 + ε)
    simp only [D]
    linarith
  have hdist : ‖evalRL M R C (ket b0) - evalLG C (ket b0)‖ ≤ D := by
    have h := evalRL_dist (M := M) hε hR C (ket b0)
    rwa [hket, mul_one] at h
  have hexact : ‖evalLG C (ket b0)‖ = 1 := by rw [LinearIsometryEquiv.norm_map, hket]
  have hround : ‖evalRL M R C (ket b0)‖ ≤ 1 + D := by
    have : ‖evalRL M R C (ket b0)‖
        ≤ ‖evalLG C (ket b0)‖ + ‖evalRL M R C (ket b0) - evalLG C (ket b0)‖ := by
      calc _ = ‖evalLG C (ket b0) + (evalRL M R C (ket b0) - evalLG C (ket b0))‖ := by
            congr 1; abel
        _ ≤ _ := norm_add_le _ _
    linarith
  have hsub := probability_of_success_sub_le T (fun d => decide ((inst.a ^ d) % inst.N = 1))
    x.active (ord inst.a inst.N inst.coprime) (ASize x.active) C C (evalRL M R)
    (fun U ψ => evalLG U ψ) (ket b0)
  have hfac : (‖evalRL M R C (ket b0)‖ + ‖evalLG C (ket b0)‖)
      * ‖evalRL M R C (ket b0) - evalLG C (ket b0)‖ ≤ (2 + D) * D := by
    rw [hexact]
    exact mul_le_mul (by linarith) hdist (norm_nonneg _) (by linarith)
  have hle := (abs_le.mp (hsub.trans hfac)).1
  have hid : probability_of_success (qs := qs) (fun U ψ => evalLG U ψ) T
      (fun d => decide ((inst.a ^ d) % inst.N = 1)) x.active
      (ord inst.a inst.N inst.coprime) (ASize x.active) C (ket b0)
      ≥ κ / (2 * Real.log ((Nat.log2 inst.N : ℝ) + 1)) := hideal
  have h1 := neg_le_sub_iff_le_add.mp hle
  rw [mul_comm] at h1
  exact sub_le_iff_le_add.mpr (le_trans hid h1)

/-- **`b` mantissa bits on the lowered circuit.** If
`g · 2^(3-b) ≤ κ / (6 · log(log₂ N + 1))`, with `g` ForShor's gate count of the lowered
circuit, the floating-point run succeeds with probability at least
`κ / (4 · log(log₂ N + 1))`. -/
theorem float_lowered_success_ge_quarter (b : ℕ)
    (T : ℕ → ℕ) (hT : ContinuedFractionSearchComplete T) (inst : ShorOrderFindingInstance)
    (P : ShorLoweringPolicy) (hP : P.Admissible) (x y work scratch : ExtReg) (flag : ℕ)
    (b0 : ModelBasis)
    (hm : regSize x.active = Nat.log2 (2 * inst.N ^ 2))
    (hn : regSize y.active = Nat.log2 (2 * inst.N))
    (hready : LoweredShorReady qs P (shorPrecision inst.N x.active) inst.a inst.N x y work
      scratch flag b0)
    (hws : Policy.GateWorkspaceOK P hready.circuit)
    (hbits : (LowGate.gateCount P.resourceModel.toCostModel
        (Policy.lowerGate P hready.circuit hws) : ℝ) * (8 / 2 ^ b)
      ≤ κ / (6 * Real.log ((Nat.log2 inst.N : ℝ) + 1))) :
    probability_of_success (qs := qs) (evalRL P.resourceModel.toCostModel (roundF b)) T
        (fun d => decide ((inst.a ^ d) % inst.N = 1)) x.active
        (ord inst.a inst.N inst.coprime) (ASize x.active)
        (Policy.lowerGate P hready.circuit hws) (ket b0)
      ≥ κ / (4 * Real.log ((Nat.log2 inst.N : ℝ) + 1)) := by
  obtain ⟨hL, hκL⟩ := kappa_div_log_le inst
  set L := Real.log ((Nat.log2 inst.N : ℝ) + 1)
  have hκ : 0 < κ := by unfold κ; positivity
  have hmain := rounded_lowered_success_ge (by positivity) (roundF_relErr b) T hT inst P hP
    x y work scratch flag b0 hm hn hready hws
  have ht : κ / (6 * L) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have := (div_le_iff₀ hL).mp hκL
    linarith
  have hloss := float_loss_le ht hbits
  have he : κ / (2 * L) - 3 * (κ / (6 * L)) / 2 = κ / (4 * L) := by field_simp; ring
  linarith

/-- **`(2 + ε) · log₂ n` bits suffice, asymptotically.** For an admissible policy whose
exponent is at most `1 + ε`, ForShor's gate count gives `C` and `n₀`. Then for every
instance with `n ≥ n₀`, the bit condition `C · n^(2+ε) · 2^(3-b) ≤ κ / (6 log(log₂ N + 1))`
makes the floating-point run succeed with probability at least `κ / (4 log(log₂ N + 1))`. -/
theorem float_lowered_success_asymptotic (ε : ℝ) (P : ShorLoweringPolicy) (hP : P.Admissible)
    (hExp : P.gateExponent ≤ 1 + ε) (T : ℕ → ℕ) (hT : ContinuedFractionSearchComplete T) :
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧
      ∀ (inst : ShorOrderFindingInstance) (x y work scratch : ExtReg) (flag : ℕ)
        (b0 : ModelBasis) (_hm : regSize x.active = Nat.log2 (2 * inst.N ^ 2))
        (_hn : regSize y.active = Nat.log2 (2 * inst.N))
        (hready : LoweredShorReady qs P (shorPrecision inst.N x.active) inst.a inst.N x y
          work scratch flag b0)
        (hws : Policy.GateWorkspaceOK P hready.circuit) (b : ℕ),
        n₀ ≤ y.width →
        C * Real.rpow (((max 1 y.width : ℕ) : ℝ)) (2 + ε) * (8 / 2 ^ b)
          ≤ κ / (6 * Real.log ((Nat.log2 inst.N : ℝ) + 1)) →
        probability_of_success (qs := qs) (evalRL P.resourceModel.toCostModel (roundF b)) T
            (fun d => decide ((inst.a ^ d) % inst.N = 1)) x.active
            (ord inst.a inst.N inst.coprime) (ASize x.active)
            (Policy.lowerGate P hready.circuit hws) (ket b0)
          ≥ κ / (4 * Real.log ((Nat.log2 inst.N : ℝ) + 1)) := by
  obtain ⟨C, hC, n₀, hn₀, hcount⟩ := Policy.shorGateCountBoundAtShorPrecision qs ε P hP hExp
  refine ⟨C, hC, n₀, hn₀, ?_⟩
  intro inst x y work scratch flag b0 hm hn hready hws b hn0 hbits
  have hg := hcount inst x y work scratch flag b0 hm hn hready hws hn0
  apply float_lowered_success_ge_quarter b T hT inst P hP x y work scratch flag b0 hm hn
    hready hws
  refine le_trans ?_ hbits
  exact mul_le_mul_of_nonneg_right hg (by positivity)

#print axioms float_lowered_success_ge_quarter
#print axioms float_lowered_success_asymptotic

end Precision
end Model
end Shor
