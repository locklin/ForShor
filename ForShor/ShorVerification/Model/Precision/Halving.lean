import ForShor.ShorVerification.Model.Precision.Orbit
import ForShor.ShorVerification.Model.Precision.Semiclassical

/-!
# Amplitude bounds by modulus, and the halving of a readout round

Part A bounds the real and imaginary parts of an amplitude separately (`AmpBound`). That is
the wrong invariant for a readout round, and it is why a naive argument gives no decay at
all. A diagonal phase can move size from the real part into the imaginary part, so it raises
such a bound by `√2`, and the round's second Hadamard raises it by another `√2`, cancelling
the `1/√2` of the first. This file uses the modulus instead, which a phase leaves alone.

## The two Hadamards

With a modulus bound, a Hadamard on qubit `q` divides the bound by `√2` whenever, for each
basis state, at most one of its two values at `q` carries a nonzero amplitude
(`QDisjoint`). Both Hadamards of a round satisfy this, for different reasons:

* the first, because the control qubit is fresh after the previous reset, and
  `Fresh.qDisjoint` says a fresh qubit is `QDisjoint`;
* the second, because by then the two values of the control carry `ψ` and `a^(2^t) · ψ`,
  whose supports `Orbit.lean` shows to be disjoint while `2^(t+1) ≤ r`.

Everything else in a round leaves a modulus bound alone: the controlled multiplication is a
permutation, the feed-forward phase is diagonal, the projector deletes, the reset is a
permutation, and truncation only shrinks each part toward zero. So a round takes a modulus
bound `M` to `M/2`.

## The results

* `hadamard_apply`: the pointwise action of a Hadamard, with no freshness assumption:
  `(H_q ψ)(γ) = (ψ(γ[q:=0]) ± ψ(γ[q:=1]))/√2`, the sign given by `γ q`.
* `AmpAbs`, and its closure under truncation, permutations, diagonal phases and filtering.
* `ampAbs_hadamard_of_qDisjoint`: the `M → M/√2` step.
* `ampAbs_round`: one full readout round takes `M` to `M/2`, given the disjointness.

## Where this leads

A ket starts at `M = 1`, so after `t` rounds `M ≤ 2^-t`, for as long as the disjointness
holds. That is about `log₂ r` rounds, after which `M` sits at about `1/r` and this argument
stops. Truncation toward zero deletes an amplitude once its parts fall below `2^-b`, and a
modulus bound below `2^-b` is enough. So the floor kills every branch when `1/r` is below
`2^-b`, which is when the order exceeds about `2^b`.

That criterion involves the order, not the width of a register. It is a different statement
from Part A's `m > 2b` for the coherent circuit. What is left is the induction over records,
which carries `M ≤ 2^-t` and the support condition through the branch tree of `evalMR`.
-/

namespace Shor
namespace Model
namespace Precision

open Classical

/-! ## The pointwise action of a Hadamard -/

theorem update_eq_iff_left {a γ : ModelBasis} {q : ℕ} {v : Bool} :
    Function.update a q v = γ ↔ γ q = v ∧ ∀ p, p ≠ q → a p = γ p := by
  constructor
  · intro h
    refine ⟨?_, fun p hp => ?_⟩
    · rw [← h, Function.update_self]
    · rw [← h, Function.update_of_ne hp]
  · rintro ⟨hq, hoff⟩
    funext p
    by_cases hp : p = q
    · subst hp
      rw [Function.update_self, hq]
    · rw [Function.update_of_ne hp]
      exact hoff p hp

theorem eq_update_iff_right {a γ : ModelBasis} {q : ℕ} {v : Bool} :
    a = Function.update γ q v ↔ a q = v ∧ ∀ p, p ≠ q → a p = γ p := by
  constructor
  · intro h
    refine ⟨?_, fun p hp => ?_⟩
    · rw [h, Function.update_self]
    · rw [h, Function.update_of_ne hp]
  · rintro ⟨hq, hoff⟩
    funext p
    by_cases hp : p = q
    · subst hp
      rw [Function.update_self, hq]
    · rw [Function.update_of_ne hp]
      exact hoff p hp

/-- The algebraic identity behind `hadamard_apply`. -/
theorem update_key_two {a γ : ModelBasis} {q : ℕ} (cc : ℂ) :
    ((if Function.update a q false = γ then cc else 0)
        + (if a q then (-1 : ℂ) else 1) * (if Function.update a q true = γ then cc else 0))
      = ((if a = Function.update γ q false then cc else 0)
        + (if γ q then (-1 : ℂ) else 1) * (if a = Function.update γ q true then cc else 0)) := by
  by_cases hE : ∀ p, p ≠ q → a p = γ p
  · have h1 : (Function.update a q false = γ) ↔ γ q = false :=
      ⟨fun h => (update_eq_iff_left.mp h).1, fun h => update_eq_iff_left.mpr ⟨h, hE⟩⟩
    have h2 : (Function.update a q true = γ) ↔ γ q = true :=
      ⟨fun h => (update_eq_iff_left.mp h).1, fun h => update_eq_iff_left.mpr ⟨h, hE⟩⟩
    have h3 : (a = Function.update γ q false) ↔ a q = false :=
      ⟨fun h => (eq_update_iff_right.mp h).1, fun h => eq_update_iff_right.mpr ⟨h, hE⟩⟩
    have h4 : (a = Function.update γ q true) ↔ a q = true :=
      ⟨fun h => (eq_update_iff_right.mp h).1, fun h => eq_update_iff_right.mpr ⟨h, hE⟩⟩
    cases hq : a q <;> cases hg : γ q <;>
      simp [h1, h2, h3, h4, hq, hg]
  · have h1 : Function.update a q false ≠ γ := fun h => hE (update_eq_iff_left.mp h).2
    have h2 : Function.update a q true ≠ γ := fun h => hE (update_eq_iff_left.mp h).2
    have h3 : a ≠ Function.update γ q false := fun h => hE (eq_update_iff_right.mp h).2
    have h4 : a ≠ Function.update γ q true := fun h => hE (eq_update_iff_right.mp h).2
    simp [h1, h2, h3, h4]

/-- The action on one `Finsupp.single`, which is where the case analysis lives. -/
theorem hadamard_apply_single (q : ℕ) (a : ModelBasis) (cc : ℂ) (γ : ModelBasis) :
    evalG (Gate.H q) (Finsupp.single a cc) γ
      = (1 / Real.sqrt 2 : ℂ) * ((if a = Function.update γ q false then cc else 0)
          + (if γ q then (-1 : ℂ) else 1) * (if a = Function.update γ q true then cc else 0)) := by
  have hsingle : Finsupp.single a cc = cc • ket a := by
    rw [ket, Finsupp.smul_single, smul_eq_mul, mul_one]
  have h0 : mWriteNat (qubitReg q) 0 a = Function.update a q false := by
    simpa using mWriteNat_qubitReg_bool q false a
  have h1 : mWriteNat (qubitReg q) 1 a = Function.update a q true := by
    simpa using mWriteNat_qubitReg_bool q true a
  have hdist : cc * ((if Function.update a q false = γ then (1 : ℂ) else 0)
      + (if a q then (-1 : ℂ) else 1) * (if Function.update a q true = γ then 1 else 0))
      = (if Function.update a q false = γ then cc else 0)
        + (if a q then (-1 : ℂ) else 1)
          * (if Function.update a q true = γ then cc else 0) := by
    split_ifs <;> ring
  rw [hsingle, map_smul, evalG_H, hadamardLift_ket, h0, h1, Finsupp.smul_apply,
    Finsupp.smul_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, ket, ket, Finsupp.single_apply, Finsupp.single_apply, mul_left_comm]
  congr 1
  rw [hdist]
  exact update_key_two cc

/-- **The pointwise action of a Hadamard**, with no freshness assumption. -/
theorem hadamard_apply (q : ℕ) (ψ : State) (γ : ModelBasis) :
    evalG (Gate.H q) ψ γ
      = (1 / Real.sqrt 2 : ℂ) * (ψ (Function.update γ q false)
          + (if γ q then (-1 : ℂ) else 1) * ψ (Function.update γ q true)) := by
  induction ψ using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
      rw [map_add, Finsupp.add_apply, hf, hg, Finsupp.add_apply, Finsupp.add_apply]
      ring
  | single a cc =>
      rw [hadamard_apply_single q a cc γ, Finsupp.single_apply, Finsupp.single_apply]

/-! ## Bounds on the modulus -/

/-- Every amplitude of `ψ` has modulus at most `M`. -/
def AmpAbs (M : ℝ) (ψ : State) : Prop := ∀ β, ‖ψ β‖ ≤ M

theorem AmpAbs.mono {M M' : ℝ} {ψ : State} (h : AmpAbs M ψ) (hMM : M ≤ M') : AmpAbs M' ψ :=
  fun β => (h β).trans hMM

theorem ampAbs_ket_one (b0 : ModelBasis) : AmpAbs 1 (ket b0) := by
  intro β
  rw [ket, Finsupp.single_apply]
  split_ifs <;> simp

/-- Truncation toward zero only shrinks the modulus. -/
theorem AmpAbs.roundState {M : ℝ} {ψ : State} (h : AmpAbs M ψ) (b : ℕ) :
    AmpAbs M (Precision.roundState b ψ) := by
  intro β
  refine le_trans ?_ (h β)
  have h1 := abs_truncR_le b (ψ β).re
  have h2 := abs_truncR_le b (ψ β).im
  have hsq : ‖Precision.roundState b ψ β‖ ^ 2 ≤ ‖ψ β‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, roundState_apply, Complex.normSq_apply,
      Complex.normSq_apply]
    have e1 : (truncC b (ψ β)).re = truncR b (ψ β).re := rfl
    have e2 : (truncC b (ψ β)).im = truncR b (ψ β).im := rfl
    rw [e1, e2]
    nlinarith [abs_nonneg (truncR b (ψ β).re), abs_nonneg (truncR b (ψ β).im),
      sq_abs (truncR b (ψ β).re), sq_abs (truncR b (ψ β).im),
      sq_abs (ψ β).re, sq_abs (ψ β).im]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq

theorem AmpAbs.permLift {M : ℝ} {ψ : State} (h : AmpAbs M ψ) (σ : Equiv.Perm ModelBasis) :
    AmpAbs M (Model.permLift σ ψ) := by
  intro β
  rw [permLift_apply]
  exact h _

theorem diagLift_apply (d : ModelBasis → ℂ) (hd : ∀ b, ‖d b‖ = 1) (ψ : State)
    (β : ModelBasis) : Model.diagLift d hd ψ β = d β * ψ β := by
  induction ψ using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, Finsupp.add_apply, hf, hg, Finsupp.add_apply, mul_add]
  | single a c =>
      have hs : Finsupp.single a c = c • ket a := by
        rw [ket, Finsupp.smul_single, smul_eq_mul, mul_one]
      by_cases hab : a = β
      · subst hab
        rw [Finsupp.single_eq_same, hs, map_smul, diagLift_ket, Finsupp.smul_apply,
          Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, ket, Finsupp.single_eq_same]
        ring
      · rw [Finsupp.single_apply, ite_eq_right hab, hs, map_smul, diagLift_ket,
          Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, ket,
          Finsupp.single_apply, ite_eq_right hab]
        ring

theorem AmpAbs.diagLift {M : ℝ} {ψ : State} (h : AmpAbs M ψ) (d : ModelBasis → ℂ)
    (hd : ∀ b, ‖d b‖ = 1) : AmpAbs M (Model.diagLift d hd ψ) := by
  intro β
  rw [diagLift_apply d hd ψ β, norm_mul, hd]
  simpa using h β

theorem AmpAbs.measFilter {M : ℝ} {ψ : State} (h : AmpAbs M ψ) (r : Reg) (o : ℕ) :
    AmpAbs M (Model.measFilter r o ψ) := by
  intro β
  rw [measFilter_apply]
  split_ifs
  · exact h β
  · simpa using le_trans (norm_nonneg (ψ β)) (h β)

/-! ## The Hadamard step -/

/-- For every basis state, at most one of its two values at `q` carries an amplitude. -/
def QDisjoint (q : ℕ) (ψ : State) : Prop :=
  ∀ γ, ψ (Function.update γ q false) = 0 ∨ ψ (Function.update γ q true) = 0

/-- A fresh qubit is `QDisjoint`: nothing in the support has it set. -/
theorem Fresh.qDisjoint {q : ℕ} {ψ : State} (h : Fresh q ψ) : QDisjoint q ψ := by
  intro γ
  right
  by_contra hne
  have := h _ (Finsupp.mem_support_iff.mpr hne)
  rw [Function.update_self] at this
  exact Bool.noConfusion this

/-- **The halving step.** A Hadamard on a `QDisjoint` qubit divides a modulus bound by
`√2`. -/
theorem ampAbs_hadamard_of_qDisjoint {M : ℝ} {q : ℕ} {ψ : State} (hM : AmpAbs M ψ)
    (hq : QDisjoint q ψ) : AmpAbs (M / Real.sqrt 2) (evalG (Gate.H q) ψ) := by
  intro γ
  rw [hadamard_apply q ψ γ, norm_mul]
  have hs : (0 : ℝ) < Real.sqrt 2 := by positivity
  have hc : ‖(1 / Real.sqrt 2 : ℂ)‖ = 1 / Real.sqrt 2 := by
    rw [show (1 / Real.sqrt 2 : ℂ) = ((1 / Real.sqrt 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hsign : ‖(if γ q then (-1 : ℂ) else 1)‖ = 1 := by
    split_ifs <;> simp
  have hsum : ‖ψ (Function.update γ q false)
      + (if γ q then (-1 : ℂ) else 1) * ψ (Function.update γ q true)‖ ≤ M := by
    rcases hq γ with h0 | h1
    · rw [h0, zero_add, norm_mul, hsign, one_mul]
      exact hM _
    · rw [h1, mul_zero, add_zero]
      exact hM _
  rw [hc, div_eq_mul_one_div M]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right hsum (by positivity)

/-! ## One round -/

/-- **A readout round halves a modulus bound.** `mid` stands for the controlled
multiplication, the feed-forward phase and any rounding between the two Hadamards; `post`
stands for the measurement, the reset and the rounding after them. Each of those leaves a
modulus bound alone, while each Hadamard divides it by `√2`. -/
theorem ampAbs_round {M : ℝ} {c : ℕ} {ψ : State}
    (mid post : State → State)
    (hmid : ∀ (M' : ℝ) (φ : State), AmpAbs M' φ → AmpAbs M' (mid φ))
    (hpost : ∀ (M' : ℝ) (φ : State), AmpAbs M' φ → AmpAbs M' (post φ))
    (hM : AmpAbs M ψ) (hfresh : Fresh c ψ)
    (hq : QDisjoint c (mid (evalG (Gate.H c) ψ))) :
    AmpAbs (M / 2) (post (evalG (Gate.H c) (mid (evalG (Gate.H c) ψ)))) := by
  have h1 := ampAbs_hadamard_of_qDisjoint hM hfresh.qDisjoint
  have h2 := hmid _ _ h1
  have h3 := ampAbs_hadamard_of_qDisjoint h2 hq
  have h4 := hpost _ _ h3
  refine h4.mono ?_
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [div_div, hsq]

#print axioms hadamard_apply
#print axioms ampAbs_hadamard_of_qDisjoint

end Precision
end Model
end Shor
