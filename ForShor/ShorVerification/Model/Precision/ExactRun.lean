import ForShor.ShorVerification.Model.Precision.Exact
import ForShor.ShorVerification.Implementation.Shor.Proofs.NaiveShor.GoodOutcomeMassLowerBound
import ForShor.ShorVerification.Implementation.Shor.Proofs.NaiveShor.Preliminaries

/-!
# The final state of Shor's algorithm needs `ℚ(ω(2^m))`

`Exact.lean` shows that the exact inverse QFT, as a gate, needs the root of unity
`ω(2^m)`, and that the exact run of the ideal circuit stays in `ℚ(ω(2^m))`. This file shows
that the run itself needs `ω(2^m)`. Any field that holds the amplitudes of the final state
of the ideal circuit contains `ω(2^m)`, when the order `r` does not divide `2^m`.

## The argument

Let `Q = 2^m` and `ζ = ω(Q)⁻¹`. The amplitude of the final state at exponent outcome `1`
and data value `a^k mod N` is `(1/Q) · ∑ ζ^t`, over the `t < Q` with `t ≡ k (mod r)`
(`final_amplitude`). Those `t` are `k, k + r, k + 2r, …`, so the sum is `ζ^k · G`, where `G`
is a geometric sum in `ζ^r`. For `k` and `k + 1` with the same number of terms, the two
amplitudes differ by exactly the factor `ζ`. `G` is not zero when `r` does not divide `Q`.
So the ratio of two amplitudes of the final state is `ζ`, and a field that holds both
holds `ω(Q) = ζ⁻¹`.

## Scope

When `r` is a power of two, the argument fails. Then the amplitude at outcome `1` is zero,
and the final state may live in a smaller field. This file does not treat that case.
-/

namespace Shor
namespace Model
namespace Precision

open Classical
open scoped ComplexConjugate

/-! ## Basis bookkeeping -/

theorem mWriteNat_comm {r s : Reg} (h : ∀ q ∈ r.qubits, q ∉ s.qubits) (v w : ℕ)
    (b : ModelBasis) :
    mWriteNat r v (mWriteNat s w b) = mWriteNat s w (mWriteNat r v b) := by
  funext q
  unfold mWriteNat
  by_cases hr : q ∈ r.qubits
  · have hs : q ∉ s.qubits := h q hr
    simp [hr, hs]
  · by_cases hs : q ∈ s.qubits <;> simp [hr, hs]

/-- The basis state where the exponent register reads `o` and the data register reads `s`. -/
def outBasis (x y : Reg) (o s : ℕ) (b0 : ModelBasis) : ModelBasis :=
  mWriteNat y s (mWriteNat x o b0)

theorem symm_apply_eq_innerS (L : State ≃ₗᵢ[ℂ] State) (φ : State) (γ : ModelBasis) :
    L.symm φ γ = innerS (L (ket γ)) φ := by
  rw [apply_eq_innerS_ket, ← inner_eq_innerS, ← inner_eq_innerS,
    ← L.inner_map_map (ket γ) (L.symm φ), L.apply_symm_apply]

theorem innerS_sum_smul_ket {ι : Type*} (s : Finset ι) (c : ι → ℂ) (g : ι → ModelBasis)
    (φ : State) :
    innerS (∑ i ∈ s, c i • ket (g i)) φ = ∑ i ∈ s, conj (c i) * φ (g i) := by
  rw [← inner_eq_innerS, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_left, inner_eq_innerS, ← apply_eq_innerS_ket]

/-! ## The amplitudes of the final state -/

/-- **The final amplitudes.** At exponent outcome `o` and data value `s`, the exact final
state of the ideal circuit has amplitude `(1/Q) · ∑ conj(ω(Q))^(o·t)`, over the `t < Q`
with `a^t mod N = s`. -/
theorem final_amplitude (inst : ShorOrderFindingInstance) (x y : ExtReg) (b0 : ModelBasis)
    (hm : regSize x.active = Nat.log2 (2 * inst.N ^ 2))
    (hn : regSize y.active = Nat.log2 (2 * inst.N))
    (hinput : IdealOrderFindingInput qs x y b0)
    (o : ℕ) (ho : o < ASize x.active) (s : ℕ) (hs : s < ASize y.active) :
    evalG (orderFindingIdeal qs inst.a inst.N x y) (ket b0)
        (outBasis x.active y.active o s b0)
      = (1 / (ASize x.active : ℂ))
        * ∑ t ∈ (Finset.range (ASize x.active)).filter (fun t => inst.a ^ t % inst.N = s),
            conj (ω (ASize x.active)) ^ (o * t) := by
  set Q := ASize x.active
  have hsetting := basicSetting_of_shor_instance inst _ _ hm hn
  have hpre := eval_orderFindingIdeal_prefix (qs := qs) inst x y b0 hsetting hinput
  have hxy : ∀ q ∈ x.active.qubits, q ∉ y.active.qubits := by
    have h := ExtReg.activeDisjoint_of_ownedDisjoint hinput.2.2
    exact fun q hq hq' => List.disjoint_left.mp h hq hq'
  have hyx : ∀ q ∈ y.active.qubits, q ∉ x.active.qubits := fun q hq hq' => hxy q hq' hq
  have hNy : inst.N ≤ ASize y.active := by
    obtain ⟨_, _, _, _, _, hN2, _⟩ := hsetting
    simp only [ASize, regSize, Reg.width] at hN2 ⊢
    omega
  have hN0 : 0 < inst.N := by have := inst.range; omega
  set γ := outBasis x.active y.active o s b0
  set φ : State := idealPreIQFTState qs inst.a inst.N x y b0
  have hφ : evalG ((H_reg x.active) ;; (initY1 y.active) ;;
      (modExpIdeal' qs inst.a inst.N x.active y.active)) (ket b0) = φ := hpre
  -- the run is the inverse QFT of `φ`
  have hrun : evalG (orderFindingIdeal qs inst.a inst.N x y) (ket b0) = (qftLift x).symm φ := by
    rw [← hφ]
    rfl
  rw [hrun, symm_apply_eq_innerS]
  -- expand the QFT of the ket
  have hket : qftLift x (ket γ) = ∑ yy : Fin Q,
      ((1 / ((Real.sqrt ((2 ^ x.width : ℕ) : ℝ) : ℝ) : ℂ))
          * ω (2 ^ x.width) ^ ((blockIdx x.active γ).1 * yy.1))
        • ket (mWriteNat x.active yy.1 γ) :=
    blockLift_ket _ _ _ γ
  rw [hket, innerS_sum_smul_ket]
  -- the exponent register of `γ` reads `o`
  have hidx : (blockIdx x.active γ).1 = o := by
    show mToNat x.active (mWriteNat y.active s (mWriteNat x.active o b0)) = o
    rw [mToNat_mWriteNat_of_disjoint hxy, mToNat_mWriteNat _ ho]
  -- the value of `φ` at a written exponent
  have hval : ∀ yy : Fin Q, φ (mWriteNat x.active yy.1 γ)
      = (1 / ((Real.sqrt (Q : ℝ) : ℝ) : ℂ)) * (if inst.a ^ yy.1 % inst.N = s then 1 else 0) := by
    intro yy
    have hγ : mWriteNat x.active yy.1 γ = mWriteNat y.active s (mWriteNat x.active yy.1 b0) := by
      show mWriteNat x.active yy.1 (mWriteNat y.active s (mWriteNat x.active o b0)) = _
      rw [mWriteNat_comm hxy, mWriteNat_mWriteNat]
    rw [hγ]
    show ((1 / Real.sqrt (ASize x.active : ℝ) : ℂ) • ∑ t : Fin Q,
      ket (mWriteNat y.active (inst.a ^ t.1 % inst.N) (mWriteNat x.active t.1 b0))) _ = _
    rw [Finsupp.smul_apply, Finset.sum_apply', smul_eq_mul]
    congr 1
    rw [Finset.sum_eq_single yy]
    · rw [ket, Finsupp.single_apply]
      by_cases hsy : inst.a ^ yy.1 % inst.N = s
      · rw [ite_eq_left (by rw [hsy]), ite_eq_left hsy]
      · rw [ite_eq_right, ite_eq_right hsy]
        intro heq
        apply hsy
        have := congrArg (mToNat y.active) heq
        rwa [mToNat_mWriteNat _ (lt_of_lt_of_le (Nat.mod_lt _ hN0) hNy),
          mToNat_mWriteNat _ hs] at this
    · intro t _ hne
      rw [ket, Finsupp.single_apply, ite_eq_right]
      intro heq
      apply hne
      have := congrArg (mToNat x.active) heq
      rw [mToNat_mWriteNat_of_disjoint hxy, mToNat_mWriteNat_of_disjoint hxy,
        mToNat_mWriteNat _ t.2, mToNat_mWriteNat _ yy.2] at this
      exact Fin.ext this
    · intro h
      exact absurd (Finset.mem_univ yy) h
  simp_rw [hval, hidx]
  -- collect the constants
  have hQ : (0 : ℝ) < Q := by simp only [Q, ASize]; positivity
  have hc : conj (1 / ((Real.sqrt ((2 ^ x.width : ℕ) : ℝ) : ℝ) : ℂ))
      * (1 / ((Real.sqrt (Q : ℝ) : ℝ) : ℂ)) = 1 / (Q : ℂ) := by
    rw [map_div₀, map_one, Complex.conj_ofReal]
    have hw : ((2 ^ x.width : ℕ) : ℝ) = (Q : ℝ) := rfl
    rw [hw, div_mul_div_comm, one_mul, ← Complex.ofReal_mul, Real.mul_self_sqrt hQ.le]
    push_cast
    rfl
  rw [Finset.sum_filter, Finset.mul_sum, Finset.sum_range]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hωQ : ω (2 ^ x.width) = ω Q := rfl
  rw [hωQ, map_mul, map_pow]
  split_ifs
  · rw [mul_one, ← hc]
    ring
  · simp

#print axioms final_amplitude

/-! ## Residue classes and geometric sums -/

/-- The number of `t < Q` with `t % r = k`. -/
def nClass (Q r k : ℕ) : ℕ := (Q - k + r - 1) / r

theorem class_eq_image {Q r k : ℕ} (hr : 0 < r) (hk : k < r) (hkQ : k < Q) :
    (Finset.range Q).filter (fun t => t % r = k)
      = (Finset.range (nClass Q r k)).image (fun j => k + j * r) := by
  ext t
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, nClass]
  constructor
  · rintro ⟨htQ, htk⟩
    refine ⟨t / r, ?_, ?_⟩
    · rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hr, Nat.succ_mul]
      have h := Nat.mod_add_div t r
      rw [htk] at h
      have : r * (t / r) = t / r * r := Nat.mul_comm _ _
      omega
    · have h := Nat.mod_add_div t r
      rw [htk] at h
      rw [Nat.mul_comm]
      exact h
  · rintro ⟨j, hj, rfl⟩
    rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hr, Nat.succ_mul] at hj
    refine ⟨by omega, ?_⟩
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]

theorem sum_class (ζ : ℂ) {Q r k : ℕ} (hr : 0 < r) (hk : k < r) (hkQ : k < Q) :
    ∑ t ∈ (Finset.range Q).filter (fun t => t % r = k), ζ ^ t
      = ζ ^ k * ∑ j ∈ Finset.range (nClass Q r k), (ζ ^ r) ^ j := by
  rw [class_eq_image hr hk hkQ, Finset.sum_image, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_add, ← pow_mul, mul_comm r j]
  · intro j _ j' _ h
    have : j * r = j' * r := by simpa using h
    exact Nat.eq_of_mul_eq_mul_right hr this

theorem nClass_succ {Q r k : ℕ} (hr : 0 < r) (hk : k < r) (hkQ : k + 1 < Q)
    (hne : (Q - 1) % r ≠ k) :
    nClass Q r (k + 1) = nClass Q r k := by
  unfold nClass
  have hn : Q - k + r - 1 = (Q - (k + 1) + r - 1) + 1 := by omega
  rw [hn, Nat.succ_div, ite_eq_right]
  · simp
  · rintro ⟨c, hc⟩
    apply hne
    have h2 : Q - 1 + r = k + r * c := by omega
    have h3 : (Q - 1 + r) % r = k := by
      rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk]
    rwa [Nat.add_mod_right] at h3

theorem not_dvd_mul_nClass {Q r k : ℕ} (hr : 0 < r) (hrQ : r < Q) (hk : k < r)
    (hndvd : ¬ r ∣ Q) : ¬ Q ∣ r * nClass Q r k := by
  rintro ⟨c, hc⟩
  set n := Q - k + r - 1
  have hdm := Nat.div_add_mod n r
  have hml := Nat.mod_lt n hr
  have hJ : r * nClass Q r k = r * (n / r) := rfl
  have hlow : Q - k ≤ r * nClass Q r k := by omega
  have hhigh : r * nClass Q r k < Q + r := by omega
  rcases c with _ | _ | c
  · omega
  · refine hndvd ⟨nClass Q r k, ?_⟩
    simp only [zero_add, mul_one] at hc
    exact hc.symm
  · have : Q * (c + 1 + 1) ≥ 2 * Q := by nlinarith
    omega

/-- For a primitive `Q`-th root of unity, the sum over one residue class is not zero. -/
theorem sum_class_ne_zero {ζ : ℂ} {Q r k : ℕ} (hζ : IsPrimitiveRoot ζ Q) (hr : 0 < r)
    (hrQ : r < Q) (hk : k < r) (hkQ : k < Q) (hndvd : ¬ r ∣ Q) :
    ∑ t ∈ (Finset.range Q).filter (fun t => t % r = k), ζ ^ t ≠ 0 := by
  rw [sum_class ζ hr hk hkQ]
  have hQ : 0 < Q := by omega
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hQ.ne'
  have h1 : ζ ^ r ≠ 1 := by
    rw [Ne, hζ.pow_eq_one_iff_dvd]
    exact fun h => absurd (Nat.le_of_dvd hr h) (by omega)
  have h2 : (ζ ^ r) ^ nClass Q r k ≠ 1 := by
    rw [← pow_mul, Ne, hζ.pow_eq_one_iff_dvd]
    exact not_dvd_mul_nClass hr hrQ hk hndvd
  rw [geom_sum_eq h1]
  exact mul_ne_zero (pow_ne_zero _ hζ0) (div_ne_zero (sub_ne_zero.mpr h2) (sub_ne_zero.mpr h1))

/-! ## Powers modulo `N` -/

theorem pow_mod_eq_iff (inst : ShorOrderFindingInstance) (t k : ℕ) :
    inst.a ^ t % inst.N = inst.a ^ k % inst.N
      ↔ t % ord inst.a inst.N inst.coprime = k % ord inst.a inst.N inst.coprime := by
  set u := ZMod.unitOfCoprime inst.a ((Nat.coprime_iff_gcd_eq_one).2 inst.coprime)
  have hcast : ∀ n, ((inst.a ^ n : ℕ) : ZMod inst.N) = ((u ^ n : (ZMod inst.N)ˣ) : ZMod inst.N) := by
    intro n
    simp [u, ZMod.coe_unitOfCoprime]
  rw [← ZMod.natCast_eq_natCast_iff', hcast, hcast, Units.val_inj, pow_eq_pow_iff_modEq]
  rfl

theorem ord_lt_N (inst : ShorOrderFindingInstance) : ord inst.a inst.N inst.coprime < inst.N := by
  have hN : 1 < inst.N := by have := inst.range; omega
  have : NeZero inst.N := ⟨by omega⟩
  have h1 : ord inst.a inst.N inst.coprime ≤ Nat.totient inst.N := by
    unfold ord
    rw [← ZMod.card_units_eq_totient]
    exact orderOf_le_card_univ
  exact lt_of_le_of_lt h1 (Nat.totient_lt inst.N hN)

/-! ## The theorem -/

/-- **The final state needs `ω(2^m)`.** If the order `r` does not divide `2^m`, every field
that holds the amplitudes of the exact final state of the ideal circuit contains
`ω(2^m)`. -/
theorem final_state_needs_omega (F : Subfield ℂ) (inst : ShorOrderFindingInstance)
    (x y : ExtReg) (b0 : ModelBasis)
    (hm : regSize x.active = Nat.log2 (2 * inst.N ^ 2))
    (hn : regSize y.active = Nat.log2 (2 * inst.N))
    (hinput : IdealOrderFindingInput qs x y b0)
    (hr : ¬ ord inst.a inst.N inst.coprime ∣ ASize x.active)
    (hF : FValued F (evalG (orderFindingIdeal qs inst.a inst.N x y) (ket b0))) :
    ω (ASize x.active) ∈ F := by
  set Q := ASize x.active
  set r := ord inst.a inst.N inst.coprime
  have hsetting := basicSetting_of_shor_instance inst _ _ hm hn
  obtain ⟨_, _, _, hNQ, _, hNy, _⟩ := hsetting
  have hN : 1 < inst.N := by have := inst.range; omega
  have hr0 : 0 < r := ord_pos_of_gcd inst.a inst.N inst.coprime
  have hrN : r < inst.N := ord_lt_N inst
  have hNQ' : inst.N < Q := by
    have : inst.N < inst.N ^ 2 := by nlinarith
    show inst.N < 2 ^ regSize x.active
    omega
  have hrQ : r < Q := by omega
  have hr1 : r ≠ 1 := fun h => hr (h ▸ one_dvd _)
  have hm1 : 1 ≤ regSize x.active := by
    rcases Nat.eq_zero_or_pos (regSize x.active) with h | h
    · rw [h] at hNQ
      nlinarith
    · exact h
  have hr2 : r ≠ 2 := fun h => hr (by
    rw [h]
    show 2 ∣ 2 ^ regSize x.active
    exact dvd_pow_self 2 (by omega))
  have hr3 : 3 ≤ r := by omega
  have hNy' : inst.N ≤ ASize y.active := by
    show inst.N ≤ 2 ^ regSize y.active
    omega
  -- choose the residue class `k`
  obtain ⟨k, hk1, hne⟩ : ∃ k, k + 1 < r ∧ (Q - 1) % r ≠ k := by
    by_cases h0 : (Q - 1) % r = 0
    · exact ⟨1, by omega, by omega⟩
    · exact ⟨0, by omega, h0⟩
  set ζ := conj (ω Q)
  have hω : IsPrimitiveRoot (ω Q) Q := by
    have := Complex.isPrimitiveRoot_exp Q (by omega)
    unfold ω
    exact this
  have hζ : IsPrimitiveRoot ζ Q := by
    simp only [ζ, conj_omega]
    exact hω.inv
  -- the two amplitudes, as sums over residue classes
  have hamp : ∀ j, j < r → (1 / (Q : ℂ))
      * ∑ t ∈ (Finset.range Q).filter (fun t => t % r = j), ζ ^ t ∈ F := by
    intro j hj
    have hs : inst.a ^ j % inst.N < ASize y.active :=
      lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hNy'
    have h := hF (outBasis x.active y.active 1 (inst.a ^ j % inst.N) b0)
    rw [final_amplitude inst x y b0 hm hn hinput 1 (by omega) _ hs] at h
    have hfilt : (Finset.range Q).filter (fun t => inst.a ^ t % inst.N = inst.a ^ j % inst.N)
        = (Finset.range Q).filter (fun t => t % r = j) := by
      apply Finset.filter_congr
      intro t _
      rw [pow_mod_eq_iff, Nat.mod_eq_of_lt hj]
    rw [hfilt] at h
    simpa only [one_mul] using h
  have hQ0 : (Q : ℂ) ≠ 0 := by exact_mod_cast (show Q ≠ 0 by omega)
  have hA : ∀ j, j < r → ∑ t ∈ (Finset.range Q).filter (fun t => t % r = j), ζ ^ t ∈ F := by
    intro j hj
    have := F.mul_mem (natCast_mem F Q) (hamp j hj)
    rwa [← mul_assoc, mul_one_div_cancel hQ0, one_mul] at this
  -- the ratio is `ζ`
  have hratio : ∑ t ∈ (Finset.range Q).filter (fun t => t % r = k + 1), ζ ^ t
      = ζ * ∑ t ∈ (Finset.range Q).filter (fun t => t % r = k), ζ ^ t := by
    rw [sum_class ζ hr0 hk1 (by omega), sum_class ζ hr0 (by omega) (by omega),
      nClass_succ hr0 (by omega) (by omega) hne, pow_succ]
    ring
  have hnz := sum_class_ne_zero hζ hr0 hrQ (k := k) (by omega) (by omega) hr
  have hζF : ζ ∈ F := by
    have := F.div_mem (hA (k + 1) hk1) (hA k (by omega))
    rwa [hratio, mul_div_cancel_right₀ _ hnz] at this
  have : ω Q = ζ⁻¹ := by simp [ζ, conj_omega]
  rw [this]
  exact F.inv_mem hζF

/-- **The field of the final state is exactly `ℚ(ω(2^m))`.** With `m ≥ 3` exponent qubits
and an order `r` that does not divide `2^m`, the exact final state lies in `ℚ(ω(2^m))`, and
every field that holds it contains `ω(2^m)`. -/
theorem final_state_field (inst : ShorOrderFindingInstance) (x y : ExtReg) (b0 : ModelBasis)
    (hm : regSize x.active = Nat.log2 (2 * inst.N ^ 2))
    (hn : regSize y.active = Nat.log2 (2 * inst.N))
    (hinput : IdealOrderFindingInput qs x y b0)
    (hm3 : 3 ≤ regSize x.active)
    (hr : ¬ ord inst.a inst.N inst.coprime ∣ ASize x.active) :
    FValued (cyc (regSize x.active)) (evalG (orderFindingIdeal qs inst.a inst.N x y) (ket b0))
      ∧ ∀ F : Subfield ℂ,
          FValued F (evalG (orderFindingIdeal qs inst.a inst.N x y) (ket b0)) →
          ω (2 ^ regSize x.active) ∈ F :=
  ⟨orderFindingIdeal_cyclotomic inst.a inst.N x y b0 hm3,
    fun F hF => final_state_needs_omega F inst x y b0 hm hn hinput hr hF⟩

#print axioms final_state_field

end Precision
end Model
end Shor
