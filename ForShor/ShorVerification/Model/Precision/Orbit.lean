import ForShor.ShorVerification.Model.Precision.ExactRun

/-!
# The orbit of `a` modulo `N`, and when a round can halve amplitudes

This file is the number theory behind the decay of the semiclassical circuit
(`Semiclassical.lean`, Part L of `PRECISION.md`). One round multiplies the data register by
`a^(2^t)` under the control of a fresh qubit, so the branch state becomes
`(ψ ± e^(iφ) · U ψ)/2`. Each amplitude is halved only when `ψ` and `U ψ` are supported on
disjoint sets. Otherwise two contributions land on the same basis state and can add instead.

## Why exponent ranges, not fixed points

Multiplication by `c` on the orbit of `a` has no fixed point as soon as `c ≠ 1`, but that is
not enough. With `r = 3` and `S = {1, a}`, multiplying by `a` gives `{a, a²}`, which still
meets `S` at `a`. So the useful statement has to name the sets the circuit actually builds.
After `t` rounds the data register is supported on `{a^e mod N : e < 2^t}`, and the next
round multiplies by `a^(2^t)`, which sends it to `{a^e mod N : 2^t ≤ e < 2^(t+1)}`. Those two
are disjoint exactly when the exponents below `2^(t+1)` are still distinct modulo `r`.

## The results

* `pow_mod_inj_below_ord`: exponents below the order give distinct residues.
* `pow_mod_ne_of_lt_pow`: if `2^(t+1) ≤ r` then `a^e ≢ a^(e' + 2^t)` for `e, e' < 2^t`. This
  is the halving condition for round `t`.
* `orbitPrefix_disjoint`: the same as a disjointness of finite sets, in the form a support
  argument needs.
* `orbitPrefix_card`: the prefix has exactly `2^t` members while `2^t ≤ r`, so the support
  doubles every round until the orbit wraps.
* `pow_two_pow_mod_eq_one_iff`: the multiplier of round `j` is the identity exactly when `r`
  divides `2^j`. So the halving fails only once `2^t` reaches `r`, and for an `r` that is not
  a power of two the multiplier is never the identity. That is the same dividing condition as
  in `PowTwo.lean`.

Together these say the support doubles, and the amplitudes halve, for about `log₂ r` rounds,
after which the orbit wraps and this argument stops. That is the saturation behind the
estimate `t ≈ 2b - log₂ r` in Part L.
-/

namespace Shor
namespace Model
namespace Precision

open Classical

variable (inst : ShorOrderFindingInstance)

/-- Exponents below the order give distinct residues. -/
theorem pow_mod_inj_below_ord {e e' : ℕ} (he : e < ord inst.a inst.N inst.coprime)
    (he' : e' < ord inst.a inst.N inst.coprime)
    (h : inst.a ^ e % inst.N = inst.a ^ e' % inst.N) : e = e' := by
  rw [pow_mod_eq_iff, Nat.mod_eq_of_lt he, Nat.mod_eq_of_lt he'] at h
  exact h

/-- **The multiplier of round `j` is the identity exactly when `r` divides `2^j`.** -/
theorem pow_two_pow_mod_eq_one_iff (j : ℕ) :
    inst.a ^ 2 ^ j % inst.N = 1 ↔ ord inst.a inst.N inst.coprime ∣ 2 ^ j := by
  have hN : 1 < inst.N := by have := inst.range; omega
  have h1 : inst.a ^ 0 % inst.N = 1 := by
    rw [pow_zero]
    exact Nat.mod_eq_of_lt hN
  rw [← h1, pow_mod_eq_iff, Nat.zero_mod, Nat.dvd_iff_mod_eq_zero]

/-- **The halving condition for round `t`.** While `2^(t+1)` fits inside the order, the
exponents below `2^t` and those in `[2^t, 2^(t+1))` give different residues. -/
theorem pow_mod_ne_of_lt_pow {t e e' : ℕ} (he : e < 2 ^ t) (he' : e' < 2 ^ t)
    (hr : 2 ^ (t + 1) ≤ ord inst.a inst.N inst.coprime) :
    inst.a ^ e % inst.N ≠ inst.a ^ (e' + 2 ^ t) % inst.N := by
  intro h
  have hpow : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by rw [pow_succ]; ring
  have heq := pow_mod_inj_below_ord inst (by omega) (by omega) h
  omega

/-- The residues the data register holds after `t` rounds. -/
noncomputable def orbitPrefix (a N t : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ t)).image (fun e => a ^ e % N)

theorem mem_orbitPrefix {a N t s : ℕ} :
    s ∈ orbitPrefix a N t ↔ ∃ e < 2 ^ t, a ^ e % N = s := by
  simp [orbitPrefix]

/-- **The prefix has exactly `2^t` members** while `2^t` fits inside the order. -/
theorem orbitPrefix_card (t : ℕ) (hr : 2 ^ t ≤ ord inst.a inst.N inst.coprime) :
    (orbitPrefix inst.a inst.N t).card = 2 ^ t := by
  rw [orbitPrefix, Finset.card_image_of_injOn, Finset.card_range]
  intro e he e' he' h
  exact pow_mod_inj_below_ord inst
    (lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_coe.mp he)) hr)
    (lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_coe.mp he')) hr) h

/-- Multiplying the prefix by the round's multiplier shifts every exponent by `2^t`. -/
theorem image_mul_orbitPrefix (t : ℕ) :
    (orbitPrefix inst.a inst.N t).image (fun s => inst.a ^ 2 ^ t * s % inst.N)
      = (Finset.range (2 ^ t)).image (fun e => inst.a ^ (e + 2 ^ t) % inst.N) := by
  rw [orbitPrefix, Finset.image_image]
  refine Finset.image_congr ?_
  intro e _
  show inst.a ^ 2 ^ t * (inst.a ^ e % inst.N) % inst.N = inst.a ^ (e + 2 ^ t) % inst.N
  rw [Nat.mul_mod_mod, pow_add, mul_comm]

/-- **The support doubles disjointly.** While `2^(t+1)` fits inside the order, the prefix
after `t` rounds and its image under the round's multiplier are disjoint. So every amplitude
of the branch is halved rather than combined. -/
theorem orbitPrefix_disjoint (t : ℕ)
    (hr : 2 ^ (t + 1) ≤ ord inst.a inst.N inst.coprime) :
    _root_.Disjoint (orbitPrefix inst.a inst.N t)
      ((orbitPrefix inst.a inst.N t).image (fun s => inst.a ^ 2 ^ t * s % inst.N)) := by
  rw [Finset.disjoint_right]
  intro s hs hs'
  rw [image_mul_orbitPrefix inst t, Finset.mem_image] at hs
  obtain ⟨e', he', rfl⟩ := hs
  obtain ⟨e, he, heq⟩ := mem_orbitPrefix.mp hs'
  exact pow_mod_ne_of_lt_pow inst he (Finset.mem_range.mp he') hr heq

#print axioms pow_mod_ne_of_lt_pow
#print axioms orbitPrefix_disjoint
#print axioms pow_two_pow_mod_eq_one_iff

end Precision
end Model
end Shor
