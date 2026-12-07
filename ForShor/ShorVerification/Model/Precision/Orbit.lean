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

/-! ## The order ForShor's circuit actually uses

`Implementation/Readout/Statement.lean` builds the readout with the multipliers
`a^(2^(m-1-j))`, so the most significant exponent bit comes first. After `t` rounds the
accumulated exponents are then `{k · 2^(m-t) : k < 2^t}`, not `{e : e < 2^t}`, and round `t`
shifts them by `2^(m-1-t)` rather than by `2^t`. The lemmas above do not apply to that
order.

They are not merely harder to apply: for the most-significant-first order the disjointness
can genuinely fail when the order `r` is even. Writing `D = 2^(m-1-t)`, the collision
condition is `D · (2k - 2k' - 1) ≡ 0 (mod r)`, and when `r` shares factors of two with `D`
that congruence has solutions. For odd `r` the factor `D` is invertible, the condition
becomes `2(k - k') ≡ 1 (mod r)`, and that is impossible because the left side is even and
the range is too small. So the statement below assumes `r` is odd.
-/

theorem two_pow_succ_sub (m t : ℕ) (ht : t < m) : 2 ^ (m - t) = 2 * 2 ^ (m - 1 - t) := by
  have h : m - t = (m - 1 - t) + 1 := by omega
  rw [h, pow_succ]
  ring

/-- **Disjointness for the most-significant-first order.** The hypothesis is on the *odd
part* of the order. No parity assumption on the order itself is needed.

Writing `D = 2^(m-1-t)`, a collision needs `r ∣ D · (2k - 2k' - 1)`. The odd part of `r`
divides `r` and is coprime to `D`, so it divides `2k - 2k' - 1`. That number is odd, hence
nonzero, and its size is below `2^(t+1)`. So the odd part of `r` being at least `2^(t+1)`
rules the collision out. -/
theorem pow_mod_ne_of_msb_oddPart {m t k k' : ℕ} (ht : t < m) (hk : k < 2 ^ t)
    (hk' : k' < 2 ^ t)
    (hr : 2 ^ (t + 1) ≤ ordCompl[2] (ord inst.a inst.N inst.coprime)) :
    inst.a ^ (k * 2 ^ (m - t)) % inst.N
      ≠ inst.a ^ (k' * 2 ^ (m - t) + 2 ^ (m - 1 - t)) % inst.N := by
  set r := ord inst.a inst.N inst.coprime with hrdef
  set D := 2 ^ (m - 1 - t) with hD
  set ro := ordCompl[2] r with hro
  have hr0 : r ≠ 0 := by
    have := ord_pos_of_gcd inst.a inst.N inst.coprime
    omega
  intro h
  rw [pow_mod_eq_iff, two_pow_succ_sub m t ht] at h
  -- pass to the integers
  have hmodeq : Nat.ModEq r (k * (2 * D)) (k' * (2 * D) + D) := h
  have hdvd : (r : ℤ) ∣ ((k' * (2 * D) + D : ℕ) : ℤ) - ((k * (2 * D) : ℕ) : ℤ) :=
    hmodeq.dvd
  have hfac : ((k' * (2 * D) + D : ℕ) : ℤ) - ((k * (2 * D) : ℕ) : ℤ)
      = (D : ℤ) * (2 * (k' : ℤ) + 1 - 2 * (k : ℤ)) := by
    push_cast
    ring
  rw [hfac] at hdvd
  -- the odd part of `r` divides the product, and is coprime to the power of two `D`
  have hrodvd : (ro : ℤ) ∣ (r : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.ordCompl_dvd r 2)
  have hdvd' : (ro : ℤ) ∣ (D : ℤ) * (2 * (k' : ℤ) + 1 - 2 * (k : ℤ)) := hrodvd.trans hdvd
  have h2ro : ¬ (2 ∣ ro) := Nat.not_dvd_ordCompl Nat.prime_two hr0
  have hcop2 : Nat.Coprime ro 2 :=
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2ro).symm
  have hcopD : Nat.Coprime ro D := by
    rw [hD]
    exact Nat.Coprime.pow_right _ hcop2
  have hcopZ : IsCoprime (ro : ℤ) (D : ℤ) := Nat.isCoprime_iff_coprime.mpr hcopD
  have hdvd2 : (ro : ℤ) ∣ (2 * (k' : ℤ) + 1 - 2 * (k : ℤ)) :=
    hcopZ.dvd_of_dvd_mul_left hdvd'
  -- the range is too small for a nonzero multiple
  have hbound : |2 * (k' : ℤ) + 1 - 2 * (k : ℤ)| < (ro : ℤ) := by
    have h1 : (k : ℤ) < 2 ^ t := by exact_mod_cast hk
    have h2 : (k' : ℤ) < 2 ^ t := by exact_mod_cast hk'
    have h3 : (2 : ℤ) ^ (t + 1) ≤ (ro : ℤ) := by exact_mod_cast hr
    have h4 : (2 : ℤ) ^ (t + 1) = 2 * 2 ^ t := by ring
    rw [abs_lt]
    constructor <;> omega
  have hzero := Int.eq_zero_of_abs_lt_dvd hdvd2 hbound
  omega

/-- The odd part of an odd number is itself. -/
theorem ordCompl_two_of_odd {n : ℕ} (hodd : Odd n) : ordCompl[2] n = n := by
  have h2 : ¬ (2 ∣ n) := by
    obtain ⟨j, hj⟩ := hodd
    omega
  rw [Nat.factorization_eq_zero_of_not_dvd h2]
  simp

/-- **Disjointness when the order is odd**, the special case of
`pow_mod_ne_of_msb_oddPart`. -/
theorem pow_mod_ne_of_msb {m t k k' : ℕ} (hodd : Odd (ord inst.a inst.N inst.coprime))
    (ht : t < m) (hk : k < 2 ^ t) (hk' : k' < 2 ^ t)
    (hr : 2 ^ (t + 1) ≤ ord inst.a inst.N inst.coprime) :
    inst.a ^ (k * 2 ^ (m - t)) % inst.N
      ≠ inst.a ^ (k' * 2 ^ (m - t) + 2 ^ (m - 1 - t)) % inst.N :=
  pow_mod_ne_of_msb_oddPart inst ht hk hk' (by rwa [ordCompl_two_of_odd hodd])

#print axioms pow_mod_ne_of_msb_oddPart
#print axioms pow_mod_ne_of_msb

#print axioms pow_mod_ne_of_lt_pow
#print axioms orbitPrefix_disjoint
#print axioms pow_two_pow_mod_eq_one_iff

end Precision
end Model
end Shor
