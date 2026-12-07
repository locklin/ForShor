import ForShor.ShorVerification.Model.Precision.PhaseRes
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots

/-!
# Bounded algebraic complexity of the amplitudes

`PhaseRes.lean` bounds the *phases* a machine can hold: they form a group of `k` elements,
and the modulus then obeys `N² < k`. This file bounds the amplitudes themselves. A machine
can hold an algebraic number, but only one of bounded algebraic complexity.

## Why degree, and not denominator

"Bounded height" has two halves. A bound on the denominators is a bound of the form
`amplitudes ∈ (1/D) · ℤ[i]`, and that is the grid of Parts A and B, already settled there.
The genuinely new half is the **degree**: how many rational coefficients an amplitude needs.
So this file takes the model to be: every amplitude lies in a field of degree at most `d`
over `ℚ`.

## The result

The exact final state of the ideal circuit puts the primitive `2^m`-th root of unity
`ω(2^m)` into the amplitude field (`ExactRun.final_state_needs_omega`). A field containing
it has degree at least `φ(2^m) = 2^(m-1)` over `ℚ`. So

* `two_pow_le_finrank`: `2^(m-1) ≤ [F : ℚ]`;
* `shor_degree_bound`: hence `2^(m-1) ≤ d`;
* `shor_modulus_bound_of_degree`: hence `N² < 2d`.

A machine that can hold algebraic numbers of degree up to `d` therefore runs the exact
circuit only for moduli below about `√(2d)`. For a modulus of 2048 bits the degree must be
at least `2^4095`, which is the same kind of obstruction as Part I and just as absolute: it
is a statement about which field the amplitudes generate, with no error term in it.

## Scope

As in `ExactRun.lean`, the order `r` must not divide `2^m`; `PowTwo.lean` is the other case,
and there the amplitudes lie in `ℚ(ω(r))`, whose degree is `r/2`. So for a power-of-two
order the bound reads `r ≤ 2d` instead, which is far weaker. The hypothesis that `F` is
finite dimensional is what makes "degree at most `d`" meaningful; an infinite-dimensional
field of algebraic numbers is the subject of Part F.
-/

namespace Shor
namespace Model
namespace Precision

open Classical
open Polynomial

/-- The totient of a power of two. -/
theorem totient_two_pow {m : ℕ} (hm : 1 ≤ m) : Nat.totient (2 ^ m) = 2 ^ (m - 1) := by
  rw [Nat.totient_prime_pow Nat.prime_two (by omega)]
  simp

/-- **A field holding `ω(2^m)` has degree at least `2^(m-1)`.** -/
theorem two_pow_le_finrank (F : IntermediateField ℚ ℂ) [FiniteDimensional ℚ F] {m : ℕ}
    (hm : 1 ≤ m) (hmem : ω (2 ^ m) ∈ F) : 2 ^ (m - 1) ≤ Module.finrank ℚ F := by
  have hpos : 0 < 2 ^ m := by positivity
  -- the root of unity, seen inside `F`
  have hprim : IsPrimitiveRoot (⟨ω (2 ^ m), hmem⟩ : F) (2 ^ m) := by
    refine IsPrimitiveRoot.of_map_of_injective (f := F.val.toRingHom) ?_ ?_
    · exact isPrimitiveRoot_omega (by positivity)
    · exact F.val.injective
  have hirr : Irreducible (cyclotomic (Nat.lcm (2 ^ m) (2 ^ m)) ℚ) := by
    rw [Nat.lcm_self]
    exact cyclotomic.irreducible_rat hpos
  have key := hprim.lcm_totient_le_finrank hprim hirr
  rw [Nat.lcm_self, totient_two_pow hm] at key
  exact key

/-- **The degree bound for Shor.** If every amplitude of the exact final state lies in a
field of degree at most `d` over `ℚ`, then `2^(m-1) ≤ d`. -/
theorem shor_degree_bound (F : IntermediateField ℚ ℂ) [FiniteDimensional ℚ F] {d : ℕ}
    (hd : Module.finrank ℚ F ≤ d) (inst : ShorOrderFindingInstance) (x y : ExtReg)
    (b0 : ModelBasis)
    (hm : regSize x.active = Nat.log2 (2 * inst.N ^ 2))
    (hn : regSize y.active = Nat.log2 (2 * inst.N))
    (hinput : IdealOrderFindingInput qs x y b0)
    (hr : ¬ ord inst.a inst.N inst.coprime ∣ ASize x.active)
    (hF : FValued F.toSubfield (evalG (orderFindingIdeal qs inst.a inst.N x y) (ket b0)))
    (hm1 : 1 ≤ regSize x.active) :
    2 ^ (regSize x.active - 1) ≤ d := by
  have hmem : ω (ASize x.active) ∈ F.toSubfield :=
    final_state_needs_omega F.toSubfield inst x y b0 hm hn hinput hr hF
  exact le_trans (two_pow_le_finrank F hm1 hmem) hd

/-- **The modulus is bounded by the degree:** `N² < 2d`. So a machine that holds algebraic
numbers of degree at most `d` runs the exact circuit only for moduli below about `√(2d)`. -/
theorem shor_modulus_bound_of_degree (F : IntermediateField ℚ ℂ) [FiniteDimensional ℚ F]
    {d : ℕ} (hd : Module.finrank ℚ F ≤ d) (inst : ShorOrderFindingInstance) (x y : ExtReg)
    (b0 : ModelBasis)
    (hm : regSize x.active = Nat.log2 (2 * inst.N ^ 2))
    (hn : regSize y.active = Nat.log2 (2 * inst.N))
    (hinput : IdealOrderFindingInput qs x y b0)
    (hr : ¬ ord inst.a inst.N inst.coprime ∣ ASize x.active)
    (hF : FValued F.toSubfield (evalG (orderFindingIdeal qs inst.a inst.N x y) (ket b0))) :
    inst.N ^ 2 < 2 * d := by
  obtain ⟨_, _, _, hNQ, _, _, _⟩ := basicSetting_of_shor_instance inst _ _ hm hn
  have hm1 : 1 ≤ regSize x.active := by
    rcases Nat.eq_zero_or_pos (regSize x.active) with h | h
    · rw [h] at hNQ
      have hN : 2 ≤ inst.N := by have := inst.range; omega
      nlinarith
    · exact h
  have hdeg := shor_degree_bound F hd inst x y b0 hm hn hinput hr hF hm1
  have hsplit : (2 : ℕ) ^ regSize x.active = 2 * 2 ^ (regSize x.active - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  omega

#print axioms two_pow_le_finrank
#print axioms shor_modulus_bound_of_degree

end Precision
end Model
end Shor
