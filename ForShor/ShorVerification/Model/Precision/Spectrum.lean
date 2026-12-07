import ForShor.ShorVerification.Model.Precision.Blocked
import ForShor.ShorVerification.Model.Precision.Ratio

/-!
# The entanglement spectrum of Shor's state

`SchmidtRank.lean` gives the Schmidt rank across the cut between the exponent register and
the data register: it is exactly the order `r`. This file gives the Schmidt coefficients
themselves. They are the residue class sizes divided by `Q = 2^m`, and `nClass_bounds` says
the class sizes differ by at most one. So the spectrum is flat to within one part in `Q`,
and the entanglement is `log₂ r` minus a negligible amount.

## The results

* `norm_sq_sum_ket`: a sum of distinct kets has squared norm equal to the number of terms.
* `card_class_eq_nClass`: the residue class of `k` modulo `r` inside `Finset.range Q` has
  `nClass Q r k` members.
* `probMeas_data_preIQFT`: measuring the data register of the state before the inverse QFT
  returns `a^k mod N` with probability exactly `nClass Q r k / Q`. These numbers are the
  squared Schmidt coefficients across the cut.
* `sum_probMeas_data`: they add up to `1` over the `r` values `k < r`, so no other data
  value carries any mass.
* `probMeas_data_near_uniform`: each one lies between `(Q / r) / Q` and `(Q / r + 1) / Q`,
  with `Q / r` the integer quotient. So each is within one part in `Q` of `1/r`.

## What is left

The entropy itself. On a flat spectrum of `r` values, `-Σ p log p` is `log₂ r`, but writing
that down needs a logarithm. That is the one real-valued object this folder has otherwise
kept out of its statements. The content above is the part that rationals can express.
-/

namespace Shor
namespace Model
namespace Precision

open Classical

/-! ## A sum of distinct kets -/

theorem sum_ket_apply {ι : Type*} (T : Finset ι) (f : ι → ModelBasis) (hf : Set.InjOn f T)
    (β : ModelBasis) :
    (∑ t ∈ T, ket (f t)) β = if β ∈ T.image f then 1 else 0 := by
  rw [Finset.sum_apply']
  by_cases hβ : β ∈ T.image f
  · obtain ⟨t0, ht0, rfl⟩ := Finset.mem_image.mp hβ
    rw [ite_eq_left hβ, Finset.sum_eq_single t0]
    · rw [ket, Finsupp.single_eq_same]
    · intro t ht hne
      rw [ket, Finsupp.single_apply, ite_eq_right]
      intro heq
      exact hne (hf (Finset.mem_coe.mpr ht) (Finset.mem_coe.mpr ht0) heq)
    · intro h
      exact absurd ht0 h
  · rw [ite_eq_right hβ]
    refine Finset.sum_eq_zero fun t ht => ?_
    rw [ket, Finsupp.single_apply, ite_eq_right]
    intro heq
    exact hβ (Finset.mem_image.mpr ⟨t, ht, heq⟩)

/-- **A sum of distinct kets has squared norm equal to the number of terms.** -/
theorem norm_sq_sum_ket {ι : Type*} (T : Finset ι) (f : ι → ModelBasis)
    (hf : Set.InjOn f T) : ‖∑ t ∈ T, ket (f t)‖ ^ 2 = T.card := by
  have hsupp : (∑ t ∈ T, ket (f t)).support ⊆ T.image f := by
    intro β hβ
    rw [Finsupp.mem_support_iff, sum_ket_apply T f hf β] at hβ
    by_contra hc
    exact hβ (by rw [ite_eq_right hc])
  rw [norm_sq_eq_sum_of_subset _ hsupp]
  have hval : ∀ β ∈ T.image f, Complex.normSq ((∑ t ∈ T, ket (f t)) β) = 1 := by
    intro β hβ
    rw [sum_ket_apply T f hf β, ite_eq_left hβ]
    simp
  rw [Finset.sum_congr rfl hval, Finset.sum_const, Finset.card_image_of_injOn hf]
  simp

/-! ## The size of a residue class -/

theorem card_class_eq_nClass {Q r k : ℕ} (hr : 0 < r) (hk : k < r) (hkQ : k < Q) :
    ((Finset.range Q).filter (fun t => t % r = k)).card = nClass Q r k := by
  rw [class_eq_image hr hk hkQ, Finset.card_image_of_injective _ ?_, Finset.card_range]
  intro j j' h
  exact Nat.eq_of_mul_eq_mul_right hr (Nat.add_left_cancel h)

theorem sum_nClass {Q r : ℕ} (hr : 0 < r) (hrQ : r ≤ Q) :
    ∑ k ∈ Finset.range r, nClass Q r k = Q := by
  have h := Finset.card_eq_sum_card_fiberwise (f := fun t => t % r)
    (s := Finset.range Q) (t := Finset.range r)
    (fun a _ => Finset.mem_range.mpr (Nat.mod_lt _ hr))
  rw [Finset.card_range] at h
  refine Eq.trans ?_ h.symm
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.mp hk
  exact (card_class_eq_nClass hr hk' (lt_of_lt_of_le hk' hrQ)).symm

/-! ## The data register before the inverse QFT -/

/-- **The squared Schmidt coefficients.** Measuring the data register of the state before
the inverse QFT returns `a^k mod N` with probability exactly `nClass Q r k / Q`. -/
theorem probMeas_data_preIQFT (inst : ShorOrderFindingInstance) (x y : ExtReg)
    (b0 : ModelBasis) (hinput : IdealOrderFindingInput qs x y b0)
    (hNy : inst.N ≤ ASize y.active) (k : ℕ)
    (hk : k < ord inst.a inst.N inst.coprime)
    (hkQ : k < ASize x.active) :
    MeasureClass.probMeas (qs := qs) y.active (inst.a ^ k % inst.N)
        (idealPreIQFTState qs inst.a inst.N x y b0)
      = (nClass (ASize x.active) (ord inst.a inst.N inst.coprime) k : ℝ)
        / (ASize x.active : ℝ) := by
  set Q := ASize x.active
  set r := ord inst.a inst.N inst.coprime
  set sv := inst.a ^ k % inst.N
  have hN0 : 0 < inst.N := by have := inst.range; omega
  have hr0 : 0 < r := ord_pos_of_gcd inst.a inst.N inst.coprime
  have hQ0 : (0 : ℝ) < Q := by simp only [Q, ASize]; positivity
  have hxy : ∀ q ∈ x.active.qubits, q ∉ y.active.qubits := by
    have h := ExtReg.activeDisjoint_of_ownedDisjoint hinput.2.2
    exact fun q hq hq' => List.disjoint_left.mp h hq hq'
  set f : ℕ → ModelBasis := fun t =>
    mWriteNat y.active (inst.a ^ t % inst.N) (mWriteNat x.active t b0)
  set cc : ℂ := 1 / ((Real.sqrt (Q : ℝ) : ℝ) : ℂ)
  have hmt : ∀ t, mToNat y.active (f t) = inst.a ^ t % inst.N := fun t =>
    mToNat_mWriteNat _ (lt_of_lt_of_le (Nat.mod_lt _ hN0) hNy)
  have hcond : ∀ t, inst.a ^ t % inst.N = sv ↔ t % r = k := by
    intro t
    rw [show sv = inst.a ^ k % inst.N from rfl, pow_mod_eq_iff, Nat.mod_eq_of_lt hk]
  -- the state as a sum over `Finset.range Q`
  have hstate : idealPreIQFTState qs inst.a inst.N x y b0
      = cc • ∑ t ∈ Finset.range Q, ket (f t) := by
    show cc • ∑ t : Fin Q, ket (f t.1) = _
    congr 1
    exact Fin.sum_univ_eq_sum_range (fun t => ket (f t)) Q
  -- filtering keeps exactly the class of `k`
  have hfilt : Model.measFilter y.active sv (idealPreIQFTState qs inst.a inst.N x y b0)
      = cc • ∑ t ∈ (Finset.range Q).filter (fun t => t % r = k), ket (f t) := by
    rw [hstate, map_smul, map_sum]
    congr 1
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [measFilter_ket, hmt]
    by_cases hcl : t % r = k
    · rw [ite_eq_left hcl, ite_eq_left ((hcond t).mpr hcl)]
    · rw [ite_eq_right hcl, ite_eq_right (fun h => hcl ((hcond t).mp h))]
  -- `f` is injective on the class
  have hinj : Set.InjOn f ((Finset.range Q).filter (fun t => t % r = k)) := by
    intro t ht t' ht' h
    have htQ : t < Q := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp ht)).1
    have ht'Q : t' < Q := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp ht')).1
    have h2 := congrArg (mToNat x.active) h
    rwa [mToNat_mWriteNat_of_disjoint hxy, mToNat_mWriteNat_of_disjoint hxy,
      mToNat_mWriteNat _ htQ, mToNat_mWriteNat _ ht'Q] at h2
  -- put it together
  have hprob : MeasureClass.probMeas (qs := qs) y.active sv
      (idealPreIQFTState qs inst.a inst.N x y b0)
      = ‖Model.measFilter y.active sv (idealPreIQFTState qs inst.a inst.N x y b0)‖ ^ 2 := rfl
  have hnc : ‖cc‖ ^ 2 = 1 / (Q : ℝ) := by
    have h1 : ‖cc‖ = 1 / Real.sqrt (Q : ℝ) := by
      simp only [cc, norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_pos (by positivity : (0:ℝ) < Real.sqrt (Q : ℝ))]
    rw [h1, div_pow, one_pow, Real.sq_sqrt hQ0.le]
  rw [hprob, hfilt, norm_smul, mul_pow, norm_sq_sum_ket _ _ hinj,
    card_class_eq_nClass hr0 (by omega) hkQ, hnc]
  field_simp

/-- **The coefficients add up to one.** So no data value outside the `r` powers of `a`
carries any mass. -/
theorem sum_probMeas_data (inst : ShorOrderFindingInstance) (x y : ExtReg)
    (b0 : ModelBasis) (hinput : IdealOrderFindingInput qs x y b0)
    (hNy : inst.N ≤ ASize y.active)
    (hrQ : ord inst.a inst.N inst.coprime ≤ ASize x.active) :
    ∑ k ∈ Finset.range (ord inst.a inst.N inst.coprime),
        MeasureClass.probMeas (qs := qs) y.active (inst.a ^ k % inst.N)
          (idealPreIQFTState qs inst.a inst.N x y b0) = 1 := by
  set Q := ASize x.active
  set r := ord inst.a inst.N inst.coprime
  have hr0 : 0 < r := ord_pos_of_gcd inst.a inst.N inst.coprime
  have hQ0 : (0 : ℝ) < Q := by simp only [Q, ASize]; positivity
  have hterm : ∀ k ∈ Finset.range r,
      MeasureClass.probMeas (qs := qs) y.active (inst.a ^ k % inst.N)
        (idealPreIQFTState qs inst.a inst.N x y b0)
      = (nClass Q r k : ℝ) / (Q : ℝ) := by
    intro k hk
    have hk' := Finset.mem_range.mp hk
    exact probMeas_data_preIQFT inst x y b0 hinput hNy k hk' (lt_of_lt_of_le hk' hrQ)
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
  have hsum : ∑ k ∈ Finset.range r, (nClass Q r k : ℝ) = (Q : ℝ) := by
    rw [← Nat.cast_sum, sum_nClass hr0 hrQ]
  rw [hsum, div_self (ne_of_gt hQ0)]

/-- **The spectrum is flat.** Each coefficient is within one part in `Q` of `1/r`. -/
theorem probMeas_data_near_uniform (inst : ShorOrderFindingInstance) (x y : ExtReg)
    (b0 : ModelBasis) (hinput : IdealOrderFindingInput qs x y b0)
    (hNy : inst.N ≤ ASize y.active) (k : ℕ)
    (hk : k < ord inst.a inst.N inst.coprime)
    (hkQ : k < ASize x.active) :
    (ASize x.active / ord inst.a inst.N inst.coprime : ℕ) / (ASize x.active : ℝ)
        ≤ MeasureClass.probMeas (qs := qs) y.active (inst.a ^ k % inst.N)
            (idealPreIQFTState qs inst.a inst.N x y b0)
      ∧ MeasureClass.probMeas (qs := qs) y.active (inst.a ^ k % inst.N)
            (idealPreIQFTState qs inst.a inst.N x y b0)
        ≤ ((ASize x.active / ord inst.a inst.N inst.coprime : ℕ) + 1) / (ASize x.active : ℝ) := by
  set Q := ASize x.active
  set r := ord inst.a inst.N inst.coprime
  have hr0 : 0 < r := ord_pos_of_gcd inst.a inst.N inst.coprime
  have hQ0 : (0 : ℝ) < Q := by simp only [Q, ASize]; positivity
  obtain ⟨hlo, hhi⟩ := nClass_bounds (Q := Q) hr0 hk
  have hdiv : ∀ a b : ℝ, a ≤ b → a / (Q : ℝ) ≤ b / (Q : ℝ) := by
    intro a b hab
    have hQnn : (0 : ℝ) ≤ 1 / (Q : ℝ) := by positivity
    calc a / (Q : ℝ) = a * (1 / (Q : ℝ)) := by ring
      _ ≤ b * (1 / (Q : ℝ)) := mul_le_mul_of_nonneg_right hab hQnn
      _ = b / (Q : ℝ) := by ring
  rw [probMeas_data_preIQFT inst x y b0 hinput hNy k hk hkQ]
  exact ⟨hdiv _ _ (by exact_mod_cast hlo), hdiv _ _ (by exact_mod_cast hhi)⟩

#print axioms probMeas_data_preIQFT
#print axioms sum_probMeas_data

end Precision
end Model
end Shor
