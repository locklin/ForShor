import ForShor.ShorVerification.Model.Precision.Blocked
import ForShor.ShorVerification.Model.Precision.PhaseRes

/-!
# When the order is a power of two

`ExactRun.lean` shows that the exact final state of the ideal circuit needs the field
`ℚ(ω(2^m))`, but only when the order `r` does not divide `2^m`. `PhaseRes.lean` turns that
into the bound `N² < k` on a machine whose phases form a group of `k` elements. Both leave
the case `r = 2^s` open. This file closes it, and the answer is that the case is genuinely
different.

## The result

When `r = 2^s`, the geometric sum over a residue class cancels. The amplitude at exponent
outcome `o` is zero unless `2^(m-s)` divides `o`, and when it does divide, the amplitude is
`ω(2^s)^(-ck)/r` with `o = c · 2^(m-s)`. So every amplitude lies in `ℚ(ω(2^s)) = ℚ(ω(r))`,
a field of degree `r/2` rather than `2^(m-1)`.

* `nClass_of_dvd`: when `r` divides `Q`, every residue class has exactly `Q/r` elements.
* `sum_class_pow`: the class sum factors as `(ζ^o)^k` times a geometric sum in `ζ^(o·r)`.
* `class_sum_eq_zero_of_ne_one`: that geometric sum vanishes unless `ζ^(o·r) = 1`.
* `final_amplitude_mem_cyc_of_dvd`: so each amplitude of the final state lies in
  `ℚ(ω(2^s))`.

## What this means

The algebraic obstruction of Part I disappears here. A machine whose phases form a group of
`k` elements can run the exact circuit for a modulus of any size, provided the order of the
base is a power of two dividing `2^m` and `r` divides `k`. The bound `N² < k` is a statement
about the generic case, not about every instance. Choosing a base whose order is a power of
two is not something a factoring algorithm can arrange: the order is a property of `a` and
`N`, and for an RSA modulus almost no base has such an order. That last sentence is a
remark, and Lean does not prove it.
-/

namespace Shor
namespace Model
namespace Precision

open Classical
open scoped ComplexConjugate

/-! ## Residue classes when `r` divides `Q` -/

/-- When `r` divides `Q`, every residue class has exactly `Q/r` elements. -/
theorem nClass_of_dvd {Q r k : ℕ} (hr : 0 < r) (hk : k < r) (hdvd : r ∣ Q) :
    nClass Q r k = Q / r := by
  obtain ⟨J, rfl⟩ := hdvd
  rw [Nat.mul_div_cancel_left _ hr]
  unfold nClass
  rcases Nat.eq_zero_or_pos J with rfl | hJ
  · rw [Nat.mul_zero]
    exact Nat.div_eq_of_lt (by omega)
  · have hcomm : r * J = J * r := Nat.mul_comm r J
    have hrJ : r ≤ r * J := Nat.le_mul_of_pos_right r hJ
    have h1 : r * J - k + r - 1 = (r - 1 - k) + J * r := by omega
    rw [h1, Nat.add_mul_div_right _ _ hr, Nat.div_eq_of_lt (by omega), zero_add]

/-- A geometric sum of a root of unity other than `1` vanishes over a full period. -/
theorem geom_sum_eq_zero {x : ℂ} {J : ℕ} (hx : x ≠ 1) (hxJ : x ^ J = 1) :
    ∑ j ∈ Finset.range J, x ^ j = 0 := by
  rw [geom_sum_eq hx, hxJ, sub_self, zero_div]

/-- The class sum with an exponent `o`, factored. -/
theorem sum_class_pow (ζ : ℂ) (o : ℕ) {Q r k : ℕ} (hr : 0 < r) (hk : k < r) (hkQ : k < Q) :
    ∑ t ∈ (Finset.range Q).filter (fun t => t % r = k), ζ ^ (o * t)
      = (ζ ^ o) ^ k * ∑ j ∈ Finset.range (nClass Q r k), ((ζ ^ o) ^ r) ^ j := by
  have h : ∀ t : ℕ, ζ ^ (o * t) = (ζ ^ o) ^ t := fun t => by rw [← pow_mul]
  simp_rw [h]
  exact sum_class (ζ ^ o) hr hk hkQ

/-- **The cancellation.** When `r` divides `Q` and `ζ` is a primitive `Q`-th root of unity,
the class sum is zero unless `ζ^(o·r) = 1`. -/
theorem class_sum_eq_zero_of_ne_one {ζ : ℂ} {Q r k o : ℕ} (hζ : IsPrimitiveRoot ζ Q)
    (hr : 0 < r) (hk : k < r) (hkQ : k < Q) (hdvd : r ∣ Q) (hne : (ζ ^ o) ^ r ≠ 1) :
    ∑ t ∈ (Finset.range Q).filter (fun t => t % r = k), ζ ^ (o * t) = 0 := by
  rw [sum_class_pow ζ o hr hk hkQ, nClass_of_dvd hr hk hdvd]
  have hQ : 0 < Q := by omega
  have hper : ((ζ ^ o) ^ r) ^ (Q / r) = 1 := by
    rw [← pow_mul, ← pow_mul]
    have hrq : r * (Q / r) = Q := Nat.mul_div_cancel' hdvd
    rw [hrq, mul_comm o Q, pow_mul, hζ.pow_eq_one, one_pow]
  rw [geom_sum_eq_zero hne hper, mul_zero]

/-! ## The field of the final state -/

/-- `ω(2^m)^(o·k)` lies in `ℚ(ω(2^s))` when `2^(m-s)` divides `o`. -/
theorem omega_pow_mem_cyc {m s o k : ℕ} (hs : s ≤ m) (hdvd : 2 ^ (m - s) ∣ o) :
    (ω (2 ^ m)) ^ (o * k) ∈ cyc s := by
  obtain ⟨c, rfl⟩ := hdvd
  rw [show 2 ^ (m - s) * c * k = 2 ^ (m - s) * (c * k) by ring, pow_mul, omega_pow_eq m s hs]
  exact (cyc s).pow_mem (omega_mem_cyc s) _

/-- If `ζ^(o·r) = 1` for `ζ` primitive of order `2^m` and `r = 2^s`, then `2^(m-s) ∣ o`. -/
theorem dvd_of_pow_eq_one {m s o : ℕ} (hs : s ≤ m) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (2 ^ m)) (h : (ζ ^ o) ^ (2 ^ s) = 1) : 2 ^ (m - s) ∣ o := by
  rw [← pow_mul, hζ.pow_eq_one_iff_dvd] at h
  have hsplit : (2 : ℕ) ^ m = 2 ^ (m - s) * 2 ^ s := by
    rw [← pow_add, Nat.sub_add_cancel hs]
  rw [hsplit] at h
  exact (Nat.mul_dvd_mul_iff_right (show 0 < 2 ^ s by positivity)).mp h

/-- **Every amplitude lies in `ℚ(ω(r))`.** When the order `r` is `2^s` and divides the
exponent register's size `2^m`, every amplitude of the exact final state of the ideal
circuit lies in the cyclotomic field generated by `ω(2^s) = ω(r)`. -/
theorem final_amplitude_mem_cyc_of_dvd (inst : ShorOrderFindingInstance) (x y : ExtReg)
    (b0 : ModelBasis)
    (hm : regSize x.active = Nat.log2 (2 * inst.N ^ 2))
    (hn : regSize y.active = Nat.log2 (2 * inst.N))
    (hinput : IdealOrderFindingInput qs x y b0)
    (s : ℕ) (hs : s ≤ regSize x.active)
    (hord : ord inst.a inst.N inst.coprime = 2 ^ s)
    (o : ℕ) (ho : o < ASize x.active) (k : ℕ) (hk : k < ord inst.a inst.N inst.coprime) :
    evalG (orderFindingIdeal qs inst.a inst.N x y) (ket b0)
        (outBasis x.active y.active o (inst.a ^ k % inst.N) b0) ∈ cyc s := by
  obtain ⟨hNy, hrQ⟩ := shor_sizes inst x y hm hn
  set Q := ASize x.active
  set r := ord inst.a inst.N inst.coprime
  set F := cyc s
  have hN0 : 0 < inst.N := by have := inst.range; omega
  have hr0 : 0 < r := ord_pos_of_gcd inst.a inst.N inst.coprime
  have hQ0 : 0 < Q := by simp only [Q, ASize]; positivity
  have hdvd : r ∣ Q := by
    rw [hord]
    show (2 : ℕ) ^ s ∣ 2 ^ regSize x.active
    exact pow_dvd_pow 2 hs
  have hsval : inst.a ^ k % inst.N < ASize y.active :=
    lt_of_lt_of_le (Nat.mod_lt _ hN0) hNy
  -- the amplitude as a class sum
  have hamp := final_amplitude inst x y b0 hm hn hinput o ho _ hsval
  have hfilt : (Finset.range Q).filter
      (fun t => inst.a ^ t % inst.N = inst.a ^ k % inst.N)
      = (Finset.range Q).filter (fun t => t % r = k) := by
    apply Finset.filter_congr
    intro t _
    rw [pow_mod_eq_iff, Nat.mod_eq_of_lt hk]
  rw [hfilt] at hamp
  rw [hamp]
  -- the constants
  set ζ := conj (ω Q)
  have hω : IsPrimitiveRoot (ω Q) Q := isPrimitiveRoot_omega (by omega)
  have hζ : IsPrimitiveRoot ζ Q := by
    simp only [ζ, conj_omega]
    exact hω.inv
  have hQF : (1 / (Q : ℂ)) ∈ F := F.div_mem F.one_mem (natCast_mem F Q)
  by_cases hone : (ζ ^ o) ^ r = 1
  · -- the surviving case: the amplitude is a root of unity of order dividing `r`, over `Q`
    have hdvdo : 2 ^ (regSize x.active - s) ∣ o := by
      refine dvd_of_pow_eq_one hs (ζ := ζ) ?_ ?_
      · exact hζ
      · rwa [← hord]
    have hmem : ζ ^ (o * k) ∈ F := by
      have h1 : (ω Q) ^ (o * k) ∈ F := omega_pow_mem_cyc hs hdvdo
      have h2 : ζ ^ (o * k) = ((ω Q) ^ (o * k))⁻¹ := by
        simp only [ζ, conj_omega]
        rw [inv_pow]
      rw [h2]
      exact F.inv_mem h1
    have hsum : ∑ t ∈ (Finset.range Q).filter (fun t => t % r = k), ζ ^ (o * t)
        = ζ ^ (o * k) * ∑ j ∈ Finset.range (nClass Q r k), ((ζ ^ o) ^ r) ^ j := by
      rw [sum_class_pow ζ o hr0 (by omega) (by omega), ← pow_mul]
    rw [hsum, hone]
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    exact F.mul_mem hQF (F.mul_mem hmem (natCast_mem F _))
  · rw [class_sum_eq_zero_of_ne_one hζ hr0 (by omega) (by omega) hdvd hone, mul_zero]
    exact F.zero_mem

#print axioms final_amplitude_mem_cyc_of_dvd

end Precision
end Model
end Shor
