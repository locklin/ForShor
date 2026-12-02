import ForShor.ShorVerification.Model.Standard.Gates
import ForShor.ShorVerification.Implementation.Shor.Statement
import ForShor.ShorVerification.Implementation.Shor.Proofs.Support

/-!
# Shor's algorithm on a machine with a fixed absolute precision floor

The rest of the development works over exact `ℂ`. This file asks what happens if a
physical machine can only hold amplitudes on the grid `2^-b · ℤ[i]` — `b` bits after the
binary point for the real part and for the imaginary part — and loses whatever falls
below that grid after every gate.

## The model

* `truncR b x` truncates the real `x` toward zero onto `2^-b · ℤ`. `truncC b` does that to
  the real and the imaginary part. Truncation toward zero is the "noise floor" reading:
  an amplitude smaller than one grid unit is lost.
* `roundState b ψ` applies `truncC b` to every amplitude of `ψ`.
* `evalT b` is the gate evaluator of `Model/Standard/Gates.lean` with `roundState b`
  applied after every gate. `seq` rounds after each of its two halves, and `id` does not
  round. Every other constructor counts as one gate, including the high-level gates
  `QFT`, `SignedPhaseProd` and `idealCtrlModMul`. That is generous to the machine, because
  it rounds less often than a gate-by-gate decomposition would.

## The results

* `evalT_H_reg_eq_zero`: if a register of `m > 2b` qubits starts at `|0…0⟩`, the rounded
  Hadamard layer `H_reg` sends the whole state to the zero vector. After `k` Hadamards
  on fresh qubits no amplitude exceeds `2^(-k/2)` in either part, and once that is below
  one grid unit truncation leaves nothing. Zero is a fixed point of every later gate.
* `truncated_orderFindingIdeal_success_eq_zero` and
  `truncated_orderFindingApprox_success_eq_zero`: so the success probability of both
  order-finding circuits of this development is exactly `0` once the exponent register
  has more than `2b` qubits. For RSA-2048 the exponent register has about 4096 qubits, so
  a floor of `b < 2048` bits is fatal. A 500-bit floor fails once the exponent register
  passes 1000 qubits, i.e. for moduli above about 500 bits.
* `card_support_le_of_onGrid`: independent of any rounding rule, a unit vector whose
  amplitudes all lie on the grid has at most `4^b` nonzero amplitudes.

## What this does NOT show

* It is a statement about this rounding rule. Round-to-nearest behaves differently:
  `2^-b / √2` rounds back up to `2^-b`, so the amplitudes stall at one grid unit while
  their number keeps doubling, and the norm grows like `2^(m/2 - b)`. The state then stops
  being a probability distribution, which is a different failure (`Nearest.lean`).
* The support bound alone does not make Shor fail. One good outcome `o ≈ j·Q/r` with
  `gcd(j, r) = 1` already gives `r` by continued fractions, so a grid state concentrated
  on that outcome would succeed. The failure needs the dynamics: rounding after each gate
  of the actual circuit.
* The semiclassical circuit of `Implementation/Readout/` (one recycled control qubit) is
  not covered. Its data register still holds about `2^t` amplitudes of size `2^(-t/2)`
  after `t` rounds, so the same mechanism should apply, but that is not proved here.
-/

namespace Shor
namespace Model
namespace Precision

open scoped ComplexConjugate
open Classical

/-! ## Truncation onto the grid -/

/-- Truncate `x` toward zero onto the grid `2^-b · ℤ`. -/
noncomputable def truncR (b : ℕ) (x : ℝ) : ℝ :=
  if 0 ≤ x then (⌊x * 2 ^ b⌋₊ : ℝ) / 2 ^ b else -((⌊-x * 2 ^ b⌋₊ : ℝ) / 2 ^ b)

@[simp] theorem truncR_zero (b : ℕ) : truncR b 0 = 0 := by simp [truncR]

theorem abs_truncR_le (b : ℕ) (x : ℝ) : |truncR b x| ≤ |x| := by
  have h2 : (0 : ℝ) < 2 ^ b := by positivity
  unfold truncR
  split_ifs with hx
  · have hf : (⌊x * 2 ^ b⌋₊ : ℝ) ≤ x * 2 ^ b := Nat.floor_le (by positivity)
    have hq : (⌊x * 2 ^ b⌋₊ : ℝ) / 2 ^ b ≤ x := by rwa [div_le_iff₀ h2]
    rw [abs_of_nonneg (by positivity), abs_of_nonneg hx]
    exact hq
  · have hx' : 0 ≤ -x := by linarith
    have hf : (⌊-x * 2 ^ b⌋₊ : ℝ) ≤ -x * 2 ^ b := Nat.floor_le (by positivity)
    have hq : (⌊-x * 2 ^ b⌋₊ : ℝ) / 2 ^ b ≤ -x := by rwa [div_le_iff₀ h2]
    rw [abs_neg, abs_of_nonneg (by positivity), abs_of_neg (by linarith)]
    exact hq

/-- Anything smaller than one grid unit is lost. -/
theorem truncR_eq_zero (b : ℕ) {x : ℝ} (hx : |x| < 1 / 2 ^ b) : truncR b x = 0 := by
  have h2 : (0 : ℝ) < 2 ^ b := by positivity
  have hlt : |x| * 2 ^ b < 1 := by rwa [lt_div_iff₀ h2] at hx
  unfold truncR
  split_ifs with h
  · rw [abs_of_nonneg h] at hlt
    simp [Nat.floor_eq_zero.mpr hlt]
  · rw [abs_of_neg (by linarith)] at hlt
    have hlt' : -x * 2 ^ b < 1 := hlt
    simp only [Nat.floor_eq_zero.mpr hlt', Nat.cast_zero, zero_div, neg_zero]

/-- The truncated value is on the grid. -/
theorem truncR_mem_grid (b : ℕ) (x : ℝ) : ∃ n : ℤ, truncR b x = n / 2 ^ b := by
  unfold truncR
  split_ifs
  · exact ⟨⌊x * 2 ^ b⌋₊, by simp⟩
  · exact ⟨-(⌊-x * 2 ^ b⌋₊ : ℤ), by push_cast; ring⟩

/-- Truncate both parts of a complex number. -/
noncomputable def truncC (b : ℕ) (z : ℂ) : ℂ := ⟨truncR b z.re, truncR b z.im⟩

@[simp] theorem truncC_zero (b : ℕ) : truncC b 0 = 0 := by
  apply Complex.ext <;> simp [truncC]

/-- Truncate every amplitude of a state. -/
noncomputable def roundState (b : ℕ) (ψ : State) : State :=
  Finsupp.mapRange (truncC b) (truncC_zero b) ψ

@[simp] theorem roundState_apply (b : ℕ) (ψ : State) (β : ModelBasis) :
    roundState b ψ β = truncC b (ψ β) := Finsupp.mapRange_apply ..

@[simp] theorem roundState_zero (b : ℕ) : roundState b 0 = 0 := by
  simp [roundState]

theorem roundState_support (b : ℕ) (ψ : State) : (roundState b ψ).support ⊆ ψ.support :=
  Finsupp.support_mapRange

/-! ## The rounded evaluator -/

/-- Evaluate a gate, truncating the state after every gate. -/
noncomputable def evalT (b : ℕ) : Gate → State → State
  | Gate.id, ψ => ψ
  | Gate.seq U V, ψ => evalT b V (evalT b U ψ)
  | U, ψ => roundState b (evalG U ψ)

/-- The zero vector stays zero: every gate is linear and truncation fixes `0`. -/
@[simp] theorem evalT_zero (b : ℕ) (U : Gate) : evalT b U 0 = 0 := by
  induction U <;> simp_all [evalT]

/-! ## Amplitude bounds -/

/-- Every amplitude has real and imaginary part at most `c` in absolute value. -/
def AmpBound (c : ℝ) (ψ : State) : Prop :=
  ∀ β, |(ψ β).re| ≤ c ∧ |(ψ β).im| ≤ c

theorem AmpBound.roundState {c : ℝ} {ψ : State} (h : AmpBound c ψ) (b : ℕ) :
    AmpBound c (roundState b ψ) := fun β =>
  ⟨(abs_truncR_le b _).trans (h β).1, (abs_truncR_le b _).trans (h β).2⟩

theorem roundState_eq_zero_of_ampBound {c : ℝ} {ψ : State} (h : AmpBound c ψ) (b : ℕ)
    (hc : c < 1 / 2 ^ b) : roundState b ψ = 0 := by
  ext β
  rw [roundState_apply]
  apply Complex.ext
  · simpa [truncC] using truncR_eq_zero b (lt_of_le_of_lt (h β).1 hc)
  · simpa [truncC] using truncR_eq_zero b (lt_of_le_of_lt (h β).2 hc)

/-! ## A Hadamard on a fresh qubit -/

/-- Qubit `q` reads `0` on every ket in the support of `ψ`. -/
def Fresh (q : ℕ) (ψ : State) : Prop := ∀ β ∈ ψ.support, β q = false

theorem Fresh.roundState {q : ℕ} {ψ : State} (h : Fresh q ψ) (b : ℕ) :
    Fresh q (roundState b ψ) := fun β hβ => h β (roundState_support b ψ hβ)

theorem fresh_ket {q : ℕ} {b0 : ModelBasis} (h : b0 q = false) : Fresh q (ket b0) := by
  intro β hβ
  have hb : b0 = β := by
    by_contra hne
    rw [Finsupp.mem_support_iff, ket, Finsupp.single_apply, ite_eq_right hne] at hβ
    exact hβ rfl
  rw [← hb, h]

/-- The basis identity behind `hadamard_apply_of_fresh`. -/
theorem update_key {a γ : ModelBasis} {q : ℕ} (ha : a q = false) :
    ((if a = γ then (1 : ℂ) else 0) + if Function.update a q true = γ then 1 else 0)
      = if a = Function.update γ q false then 1 else 0 := by
  cases hγ : γ q
  · have h1 : Function.update γ q false = γ := Function.update_eq_self_iff.mpr hγ.symm
    have h2 : Function.update a q true ≠ γ := fun h => by
      have := congrFun h q
      simp [hγ] at this
    simp [h1, h2]
  · have h1 : a ≠ γ := fun h => by
      subst h
      simp [hγ] at ha
    have h2 : Function.update a q true = γ ↔ a = Function.update γ q false := by
      constructor
      · rintro rfl
        rw [Function.update_idem]
        exact (Function.update_eq_self_iff.mpr ha.symm).symm
      · rintro rfl
        rw [Function.update_idem]
        exact Function.update_eq_self_iff.mpr hγ.symm
    by_cases h : a = Function.update γ q false
    · rw [ite_eq_right h1, ite_eq_left (h2.mpr h), ite_eq_left h]
      ring
    · rw [ite_eq_right h1, ite_eq_right (mt h2.mp h), ite_eq_right h]
      ring

theorem evalG_H (q : ℕ) (ψ : State) : evalG (Gate.H q) ψ = hadamardLift q ψ := rfl

/-- On a state where qubit `q` is `0`, a Hadamard on `q` only copies every amplitude to
both values of `q` and divides it by `√2`. -/
theorem hadamard_apply_of_fresh (q : ℕ) {ψ : State} (hψ : Fresh q ψ) (γ : ModelBasis) :
    evalG (Gate.H q) ψ γ = (1 / Real.sqrt 2 : ℂ) * ψ (Function.update γ q false) := by
  revert hψ
  refine Finsupp.induction ψ ?_ ?_
  · intro _
    simp
  · intro a c f haf hc ih hfresh
    have hsupp : (Finsupp.single a c + f).support = insert a f.support := by
      rw [Finsupp.support_single_add haf hc, Finset.cons_eq_insert]
    have ha : a q = false :=
      hfresh a (by rw [hsupp]; exact Finset.mem_insert_self _ _)
    have hf : Fresh q f := fun β hβ =>
      hfresh β (by rw [hsupp]; exact Finset.mem_insert_of_mem hβ)
    have hsingle : Finsupp.single a c = c • ket a := by
      rw [ket, Finsupp.smul_single, smul_eq_mul, mul_one]
    have ha0 : Function.update a q false = a := Function.update_eq_self_iff.mpr ha.symm
    rw [map_add, Finsupp.add_apply, ih hf, Finsupp.add_apply, mul_add]
    congr 1
    rw [hsingle, map_smul, evalG_H, hadamardLift_ket, mWriteNat_qubitReg, mWriteNat_qubitReg]
    simp only [Nat.zero_testBit, Nat.testBit_one_zero, ha0, ha, Bool.false_eq_true,
      ite_false, one_smul, Finsupp.smul_apply, Finsupp.add_apply, ket,
      Finsupp.single_apply, smul_eq_mul]
    rw [update_key ha]
    ring

theorem ampBound_hadamard {q : ℕ} {ψ : State} {c : ℝ} (hψ : Fresh q ψ) (h : AmpBound c ψ) :
    AmpBound (c / Real.sqrt 2) (evalG (Gate.H q) ψ) := by
  intro γ
  rw [hadamard_apply_of_fresh q hψ γ]
  have hcoe : (1 / Real.sqrt 2 : ℂ) = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by push_cast; rfl
  have hpos : (0 : ℝ) < 1 / Real.sqrt 2 := by positivity
  rw [hcoe, Complex.re_ofReal_mul, Complex.im_ofReal_mul, abs_mul, abs_mul, abs_of_pos hpos]
  obtain ⟨h1, h2⟩ := h (Function.update γ q false)
  have he : c / Real.sqrt 2 = 1 / Real.sqrt 2 * c := by ring
  rw [he]
  exact ⟨mul_le_mul_of_nonneg_left h1 hpos.le, mul_le_mul_of_nonneg_left h2 hpos.le⟩

theorem fresh_hadamard {q q' : ℕ} (hne : q' ≠ q) {ψ : State} (hq : Fresh q ψ)
    (hq' : Fresh q' ψ) : Fresh q' (evalG (Gate.H q) ψ) := by
  intro γ hγ
  rw [Finsupp.mem_support_iff, hadamard_apply_of_fresh q hq γ] at hγ
  have hne0 : ψ (Function.update γ q false) ≠ 0 := right_ne_zero_of_mul hγ
  have := hq' _ (Finsupp.mem_support_iff.mpr hne0)
  rwa [Function.update_of_ne hne] at this

/-! ## The Hadamard layer truncates to zero -/

theorem evalT_H (b q : ℕ) (ψ : State) :
    evalT b (Gate.H q) ψ = roundState b (evalG (Gate.H q) ψ) := rfl

/-- `H_reg` is a chain of Hadamards, applied in reverse list order. -/
theorem evalT_foldl_H (b : ℕ) (l : List ℕ) (acc : Gate) (ψ : State) :
    evalT b (l.foldl (fun acc q => Gate.H q ;; acc) acc) ψ
      = evalT b acc (l.reverse.foldl (fun φ q => evalT b (Gate.H q) φ) ψ) := by
  induction l generalizing acc with
  | nil => rfl
  | cons q l ih =>
      rw [List.foldl_cons, ih, List.reverse_cons, List.foldl_append]
      rfl

/-- Rounded Hadamards on distinct fresh qubits: after the `k`-th one every amplitude is
at most `c / √2^k`, and once that is below one grid unit, truncation leaves `0`. -/
theorem foldl_H_eq_zero (b : ℕ) : ∀ (l : List ℕ) (ψ : State) (c : ℝ), l ≠ [] → l.Nodup →
    (∀ q ∈ l, Fresh q ψ) → AmpBound c ψ → c / Real.sqrt 2 ^ l.length < 1 / 2 ^ b →
    l.foldl (fun φ q => evalT b (Gate.H q) φ) ψ = 0
  | [], _, _, h, _, _, _, _ => absurd rfl h
  | [q], ψ, c, _, _, hf, hc, hlt => by
      rw [List.foldl_cons, List.foldl_nil, evalT_H]
      exact roundState_eq_zero_of_ampBound (ampBound_hadamard (hf q (by simp)) hc) b
        (by simpa using hlt)
  | q :: q2 :: l, ψ, c, _, hnd, hf, hc, hlt => by
      rw [List.foldl_cons, evalT_H]
      have hq : q ∉ q2 :: l := (List.nodup_cons.mp hnd).1
      apply foldl_H_eq_zero b (q2 :: l) _ (c / Real.sqrt 2) (List.cons_ne_nil _ _)
        (List.nodup_cons.mp hnd).2
      · intro q' hq'
        have hne : q' ≠ q := fun h => hq (h ▸ hq')
        exact (fresh_hadamard hne (hf q (by simp)) (hf q' (by simp [hq']))).roundState b
      · exact (ampBound_hadamard (hf q (by simp)) hc).roundState b
      · convert hlt using 1
        rw [List.length_cons (a := q), pow_succ]
        ring

theorem bit_eq_false_of_mToNat_eq_zero {x : Reg} {b0 : ModelBasis} (h : mToNat x b0 = 0)
    {q : ℕ} (hq : q ∈ x.qubits) : b0 q = false := by
  have hi : x.qubits.idxOf q < x.qubits.length := List.idxOf_lt_length_iff.mpr hq
  have := testBit_toNatList x.qubits b0 _ hi
  rw [show toNatList x.qubits b0 = 0 from h, Nat.zero_testBit, List.getElem_idxOf] at this
  exact this.symm

theorem ampBound_ket (b0 : ModelBasis) : AmpBound 1 (ket b0) := by
  intro β
  by_cases h : b0 = β <;> simp [ket, h]

theorem one_div_sqrt_two_pow_lt {b m : ℕ} (hm : 2 * b < m) :
    1 / Real.sqrt 2 ^ m < 1 / 2 ^ b := by
  have h1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hle : Real.sqrt 2 ^ (2 * b + 1) ≤ Real.sqrt 2 ^ m :=
    pow_le_pow_right₀ h1.le (by omega)
  have heq : Real.sqrt 2 ^ (2 * b + 1) = 2 ^ b * Real.sqrt 2 := by
    rw [pow_succ, pow_mul, Real.sq_sqrt (by norm_num)]
  have hlt : (2 : ℝ) ^ b < Real.sqrt 2 ^ m := by
    calc (2 : ℝ) ^ b < 2 ^ b * Real.sqrt 2 := lt_mul_of_one_lt_right (by positivity) h1
      _ = Real.sqrt 2 ^ (2 * b + 1) := heq.symm
      _ ≤ Real.sqrt 2 ^ m := hle
  exact one_div_lt_one_div_of_lt (by positivity) hlt

/-- **The Hadamard layer dies.** A register of more than `2b` qubits, all `0`, put through
`H_reg` with truncation after each Hadamard, is the zero vector. -/
theorem evalT_H_reg_eq_zero (b : ℕ) (x : Reg) (b0 : ModelBasis) (hb0 : mToNat x b0 = 0)
    (hx : 2 * b < regSize x) : evalT b (H_reg x) (ket b0) = 0 := by
  have hlen : x.qubits.reverse.length = regSize x := by
    simp [regSize, Reg.width]
  unfold H_reg regQubits
  rw [evalT_foldl_H]
  apply foldl_H_eq_zero b _ _ 1
  · intro h
    have := congrArg List.length h
    rw [hlen] at this
    simp at this
    omega
  · exact List.nodup_reverse.mpr x.nodup
  · intro q hq
    exact fresh_ket (bit_eq_false_of_mToNat_eq_zero hb0 (List.mem_reverse.mp hq))
  · exact ampBound_ket b0
  · rw [hlen]
    exact one_div_sqrt_two_pow_lt hx

/-! ## Shor's success probability is zero -/

theorem probability_of_success_eq_zero_of_evalT_eq_zero {b : ℕ} {T : ℕ → ℕ}
    {verify : ℕ → Bool} {x : Reg} {r Q : ℕ} {C : Gate} {ψ : State}
    (h : evalT b C ψ = 0) :
    probability_of_success (qs := qs) (evalT b) T verify x r Q C ψ = 0 := by
  unfold probability_of_success
  rw [h]
  simp [MeasureClass.probMeas]

/-- **Exact order finding fails under truncation.** With more than `2b` exponent qubits,
the ideal order-finding circuit, run with truncation onto `2^-b · ℤ[i]` after every
gate, returns the order with probability exactly `0`. -/
theorem truncated_orderFindingIdeal_success_eq_zero (b : ℕ) (T : ℕ → ℕ)
    (verify : ℕ → Bool) (a N r Q : ℕ) (x y : ExtReg) (b0 : ModelBasis)
    (hin : IdealOrderFindingInput qs x y b0) (hx : 2 * b < regSize x.active) :
    probability_of_success (qs := qs) (evalT b) T verify x.active r Q
      (orderFindingIdeal qs a N x y) (ket b0) = 0 := by
  apply probability_of_success_eq_zero_of_evalT_eq_zero
  show evalT b _ (evalT b (H_reg x.active) (ket b0)) = 0
  rw [evalT_H_reg_eq_zero b x.active b0 hin.1 hx, evalT_zero]

/-- The same for the approximate circuit that the lowering compiles. -/
theorem truncated_orderFindingApprox_success_eq_zero (b : ℕ) (T : ℕ → ℕ)
    (verify : ℕ → Bool) (a N r Q : ℕ) (x y work scratch : ExtReg) (flag : ℕ)
    (hworkspace : ModMulCircuitWorkspaceOK y work)
    (hstep4 : CmpLtNWWorkspace N (y.grow 1) work scratch flag) (b0 : ModelBasis)
    (hb0 : mToNat x.active b0 = 0) (hx : 2 * b < regSize x.active) :
    probability_of_success (qs := qs) (evalT b) T verify x.active r Q
      (orderFindingApprox a N x y work scratch flag hworkspace hstep4) (ket b0) = 0 := by
  apply probability_of_success_eq_zero_of_evalT_eq_zero
  show evalT b _ (evalT b (H_reg x.active) (ket b0)) = 0
  rw [evalT_H_reg_eq_zero b x.active b0 hb0 hx, evalT_zero]

/-! ## Grid states have small support, whatever the rounding rule -/

/-- Every amplitude of `ψ` lies on `2^-b · ℤ[i]`. -/
def OnGrid (b : ℕ) (ψ : State) : Prop :=
  ∀ β, ∃ m n : ℤ, ψ β = ⟨m / 2 ^ b, n / 2 ^ b⟩

theorem roundState_onGrid (b : ℕ) (ψ : State) : OnGrid b (roundState b ψ) := by
  intro β
  obtain ⟨m, hm⟩ := truncR_mem_grid b (ψ β).re
  obtain ⟨n, hn⟩ := truncR_mem_grid b (ψ β).im
  exact ⟨m, n, by rw [roundState_apply, truncC, hm, hn]⟩

/-- A nonzero grid amplitude carries probability at least `1 / 4^b`. -/
theorem normSq_ge_of_grid {b : ℕ} {m n : ℤ} (h : (⟨m / 2 ^ b, n / 2 ^ b⟩ : ℂ) ≠ 0) :
    1 / ((2 : ℝ) ^ b) ^ 2 ≤ Complex.normSq ⟨m / 2 ^ b, n / 2 ^ b⟩ := by
  have hmn : (1 : ℤ) ≤ m * m + n * n := by
    by_cases hm : m = 0
    · have hn : n ≠ 0 := by
        rintro rfl
        exact h (by subst hm; apply Complex.ext <;> simp)
      have := mul_self_pos.mpr hn
      nlinarith [mul_self_nonneg m]
    · have := mul_self_pos.mpr hm
      nlinarith [mul_self_nonneg n]
  have hmn' : (1 : ℝ) ≤ (m : ℝ) * m + n * n := by exact_mod_cast hmn
  rw [Complex.normSq_mk]
  have h2 : (0 : ℝ) < 2 ^ b := by positivity
  rw [div_le_iff₀ (by positivity)]
  field_simp
  linarith

/-- **At most `4^b` amplitudes.** A unit vector with every amplitude on the grid
`2^-b · ℤ[i]` has at most `4^b` nonzero amplitudes. -/
theorem card_support_le_of_onGrid {b : ℕ} {ψ : State} (hψ : OnGrid b ψ) (h1 : ‖ψ‖ = 1) :
    ψ.support.card ≤ 4 ^ b := by
  have hsum : ∑ β ∈ ψ.support, Complex.normSq (ψ β) = 1 := by
    rw [← norm_sq_eq_sum, h1, one_pow]
  have hlow : ψ.support.card • (1 / ((2 : ℝ) ^ b) ^ 2)
      ≤ ∑ β ∈ ψ.support, Complex.normSq (ψ β) := by
    apply Finset.card_nsmul_le_sum
    intro β hβ
    obtain ⟨m, n, hmn⟩ := hψ β
    rw [hmn]
    exact normSq_ge_of_grid (by rw [← hmn]; exact Finsupp.mem_support_iff.mp hβ)
  rw [hsum, nsmul_eq_mul] at hlow
  have h4 : ((2 : ℝ) ^ b) ^ 2 = (4 ^ b : ℕ) := by
    push_cast
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [h4, mul_one_div, div_le_one (by positivity)] at hlow
  exact_mod_cast hlow

/-! ## Non-vacuity and axioms

The hypotheses can be met: a three-qubit exponent register at `b = 1` (one bit after the
binary point), factoring `N = 15` with `a = 2`. -/

/-- Qubits `0, 1, 2` as the exponent register. -/
def xDemo : ExtReg := ExtReg.ofReg ⟨[0, 1, 2], by decide⟩

/-- Qubits `3, 4, 5, 6` as the data register. -/
def yDemo : ExtReg := ExtReg.ofReg ⟨[3, 4, 5, 6], by decide⟩

theorem idealInput_demo : IdealOrderFindingInput qs xDemo yDemo (fun _ => false) := by
  refine ⟨rfl, rfl, ?_⟩
  simp [ExtReg.OwnedDisjoint, ExtReg.ownedQubits, xDemo, yDemo, ExtReg.ofReg, Reg.empty,
    List.Disjoint]

example : probability_of_success (qs := qs) (evalT 1) (fun _ => 8) (fun _ => true)
    xDemo.active 4 8 (orderFindingIdeal qs 2 15 xDemo yDemo) (ket fun _ => false) = 0 :=
  truncated_orderFindingIdeal_success_eq_zero 1 _ _ 2 15 4 8 xDemo yDemo _ idealInput_demo
    (by decide)

#print axioms truncated_orderFindingIdeal_success_eq_zero
#print axioms truncated_orderFindingApprox_success_eq_zero
#print axioms card_support_le_of_onGrid

end Precision
end Model
end Shor
