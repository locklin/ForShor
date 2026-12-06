import ForShor.ShorVerification.Model.Precision.ExactRun

/-!
# How much entanglement Shor's algorithm needs

A pure state of two registers `x` and `y` can be written as `Σ_{t,s} C[t,s] |t⟩_x |s⟩_y`.
Its Schmidt rank across the cut between `x` and `y` is the rank of the coefficient matrix
`C`. Rank `1` means a product state. Rank `k` means that the state needs `k` product terms,
and the entanglement entropy across the cut is at most `log₂ k`. Jozsa and Linden (2003)
and Vidal (2003) showed that pure-state computations with small Schmidt ranks can be
simulated efficiently on a classical computer.

## The results

* `rank_powMatrix`: the 0/1 matrix `P[t,s] = [a^t mod N = s]` has rank exactly `r`, the
  order of `a` modulo `N`. Each row has a single `1`, in the column `a^t mod N`, and these
  columns take exactly `r` values.
* `coeff_preIQFT`: before the inverse QFT, the coefficient matrix of the ideal circuit's
  state is `(1/√Q) · P`.
* `schmidtRank_preIQFT`: so the Schmidt rank of that state across the cut is exactly `r`.
* `schmidtRank_final`: the inverse QFT acts on `x` alone, and multiplies `C` by an
  invertible matrix. So the final state also has Schmidt rank exactly `r` across the cut.

For RSA-2048, the order is typically close to `N`, so the state must hold about 2,000 bits
of entanglement between the registers.

## Scope

`coeffMatrix` reads the state on the basis states that agree with `b0` outside `x` and
`y`. The ideal run stays on those basis states (`localGate_orderFindingIdeal`), so the
matrix holds every amplitude of the run.
-/

namespace Shor
namespace Model
namespace Precision

open Classical
open scoped ComplexConjugate

/-- The coefficient matrix of `ψ` across the cut between `x` and `y`: row `t` is the value
of `x`, column `s` is the value of `y`, and every other qubit is as in `b0`. -/
noncomputable def coeffMatrix (x y : Reg) (b0 : ModelBasis) (ψ : State) :
    Matrix (Fin (ASize x)) (Fin (ASize y)) ℂ :=
  fun t s => ψ (mWriteNat y s.1 (mWriteNat x t.1 b0))

/-- The 0/1 matrix of modular exponentiation: `P[t,s] = 1` exactly when `a^t mod N = s`. -/
noncomputable def powMatrix (a N : ℕ) (x y : Reg) : Matrix (Fin (ASize x)) (Fin (ASize y)) ℂ :=
  fun t s => if a ^ t.1 % N = s.1 then 1 else 0

/-! ## The rank of the 0/1 matrix -/

/-- **`P` has rank `r`.** -/
theorem rank_powMatrix (inst : ShorOrderFindingInstance) (x y : Reg)
    (hNy : inst.N ≤ ASize y) (hrQ : ord inst.a inst.N inst.coprime ≤ ASize x) :
    (powMatrix inst.a inst.N x y).rank = ord inst.a inst.N inst.coprime := by
  set r := ord inst.a inst.N inst.coprime
  have hN0 : 0 < inst.N := by have := inst.range; omega
  have hr0 : 0 < r := ord_pos_of_gcd inst.a inst.N inst.coprime
  let f : Fin (ASize x) → Fin (ASize y) := fun t =>
    ⟨inst.a ^ t.1 % inst.N, lt_of_lt_of_le (Nat.mod_lt _ hN0) hNy⟩
  let g : Fin r → Fin (ASize y) := fun k =>
    ⟨inst.a ^ k.1 % inst.N, lt_of_lt_of_le (Nat.mod_lt _ hN0) hNy⟩
  have hg : Function.Injective g := by
    intro k k' h
    have h' : inst.a ^ k.1 % inst.N = inst.a ^ k'.1 % inst.N := congrArg Fin.val h
    rw [pow_mod_eq_iff, Nat.mod_eq_of_lt k.2, Nat.mod_eq_of_lt k'.2] at h'
    exact Fin.ext h'
  have hrange : Set.range f = Set.range g := by
    ext s
    constructor
    · rintro ⟨t, rfl⟩
      refine ⟨⟨t.1 % r, Nat.mod_lt _ hr0⟩, Fin.ext ?_⟩
      show inst.a ^ (t.1 % r) % inst.N = inst.a ^ t.1 % inst.N
      rw [pow_mod_eq_iff, Nat.mod_mod]
    · rintro ⟨k, rfl⟩
      exact ⟨⟨k.1, lt_of_lt_of_le k.2 hrQ⟩, rfl⟩
  have hrows : Set.range (powMatrix inst.a inst.N x y)
      = (fun s : Fin (ASize y) => (Pi.single s (1 : ℂ) : Fin (ASize y) → ℂ)) '' Set.range f := by
    ext v
    constructor
    · rintro ⟨t, rfl⟩
      refine ⟨f t, ⟨t, rfl⟩, ?_⟩
      funext s
      simp only [powMatrix, Pi.single_apply, f]
      by_cases h : s = ⟨inst.a ^ t.1 % inst.N, lt_of_lt_of_le (Nat.mod_lt _ hN0) hNy⟩
      · rw [ite_eq_left h, ite_eq_left (by rw [h])]
      · rw [ite_eq_right h, ite_eq_right]
        intro h'
        exact h (Fin.ext h'.symm)
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      refine ⟨t, ?_⟩
      funext s
      simp only [powMatrix, Pi.single_apply, f]
      by_cases h : s = ⟨inst.a ^ t.1 % inst.N, lt_of_lt_of_le (Nat.mod_lt _ hN0) hNy⟩
      · rw [ite_eq_left h, ite_eq_left (by rw [h])]
      · rw [ite_eq_right h, ite_eq_right]
        intro h'
        exact h (Fin.ext h'.symm)
  rw [Matrix.rank_eq_finrank_span_row]
  change Module.finrank ℂ (Submodule.span ℂ (Set.range (powMatrix inst.a inst.N x y))) = r
  rw [hrows]
  have hli : LinearIndependent ℂ (fun s : Set.range f => (Pi.single (s : Fin (ASize y)) (1 : ℂ) : Fin (ASize y) → ℂ)) := by
    have := (Pi.basisFun ℂ (Fin (ASize y))).linearIndependent.comp
      (Subtype.val : Set.range f → Fin (ASize y)) Subtype.val_injective
    simpa [Function.comp_def, Pi.basisFun_apply] using this
  have himg : (fun s : Fin (ASize y) => (Pi.single s (1 : ℂ) : Fin (ASize y) → ℂ)) '' Set.range f
      = Set.range (fun s : Set.range f => (Pi.single (s : Fin (ASize y)) (1 : ℂ) : Fin (ASize y) → ℂ)) := by
    ext v
    simp
  rw [himg, finrank_span_eq_card hli]
  have : Fintype.card (Set.range f) = Fintype.card (Set.range g) := by
    simp only [hrange]
  rw [this, Set.card_range_of_injective hg, Fintype.card_fin]

theorem rank_smul_of_ne_zero {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (c : ℂ) (hc : c ≠ 0) (A : Matrix m n ℂ) : (c • A).rank = A.rank := by
  have h : c • A = (c • (1 : Matrix m m ℂ)) * A := by rw [Matrix.smul_mul, Matrix.one_mul]
  rw [h, Matrix.rank_mul_eq_right_of_isUnit_det]
  rw [Matrix.det_smul, Matrix.det_one, mul_one]
  exact (pow_ne_zero _ hc).isUnit

/-! ## The state before the inverse QFT -/

/-- **The coefficient matrix before the inverse QFT** is `(1/√Q) · P`. -/
theorem coeff_preIQFT (inst : ShorOrderFindingInstance) (x y : ExtReg) (b0 : ModelBasis)
    (hinput : IdealOrderFindingInput qs x y b0) (hNy : inst.N ≤ ASize y.active) :
    coeffMatrix x.active y.active b0 (idealPreIQFTState qs inst.a inst.N x y b0)
      = (1 / ((Real.sqrt (ASize x.active : ℝ) : ℝ) : ℂ)) • powMatrix inst.a inst.N x.active y.active := by
  have hN0 : 0 < inst.N := by have := inst.range; omega
  have hxy : ∀ q ∈ x.active.qubits, q ∉ y.active.qubits := by
    have h := ExtReg.activeDisjoint_of_ownedDisjoint hinput.2.2
    exact fun q hq hq' => List.disjoint_left.mp h hq hq'
  funext tt s
  show ((1 / Real.sqrt (ASize x.active : ℝ) : ℂ) • ∑ t : Fin (ASize x.active),
      ket (mWriteNat y.active (inst.a ^ t.1 % inst.N) (mWriteNat x.active t.1 b0)))
      (mWriteNat y.active s.1 (mWriteNat x.active tt.1 b0)) = _
  rw [Finsupp.smul_apply, Finset.sum_apply', smul_eq_mul, Matrix.smul_apply, smul_eq_mul]
  congr 1
  rw [Finset.sum_eq_single tt]
  · rw [ket, Finsupp.single_apply, powMatrix]
    by_cases hsy : inst.a ^ tt.1 % inst.N = s.1
    · rw [ite_eq_left (by rw [hsy]), ite_eq_left hsy]
    · rw [ite_eq_right, ite_eq_right hsy]
      intro heq
      apply hsy
      have := congrArg (mToNat y.active) heq
      rwa [mToNat_mWriteNat _ (lt_of_lt_of_le (Nat.mod_lt _ hN0) hNy),
        mToNat_mWriteNat _ s.2] at this
  · intro t _ hne
    rw [ket, Finsupp.single_apply, ite_eq_right]
    intro heq
    apply hne
    have := congrArg (mToNat x.active) heq
    rw [mToNat_mWriteNat_of_disjoint hxy, mToNat_mWriteNat_of_disjoint hxy,
      mToNat_mWriteNat _ t.2, mToNat_mWriteNat _ tt.2] at this
    exact Fin.ext this
  · intro h
    exact absurd (Finset.mem_univ tt) h

theorem shor_sizes (inst : ShorOrderFindingInstance) (x y : ExtReg)
    (hm : regSize x.active = Nat.log2 (2 * inst.N ^ 2))
    (hn : regSize y.active = Nat.log2 (2 * inst.N)) :
    inst.N ≤ ASize y.active ∧ ord inst.a inst.N inst.coprime ≤ ASize x.active := by
  obtain ⟨_, _, _, hNQ, _, hNy, _⟩ := basicSetting_of_shor_instance inst _ _ hm hn
  have hN : 1 < inst.N := by have := inst.range; omega
  have hrN := ord_lt_N inst
  refine ⟨by show inst.N ≤ 2 ^ regSize y.active; omega, ?_⟩
  have : inst.N < inst.N ^ 2 := by nlinarith
  show ord inst.a inst.N inst.coprime ≤ 2 ^ regSize x.active
  omega

/-- **Schmidt rank `r` before the inverse QFT.** -/
theorem schmidtRank_preIQFT (inst : ShorOrderFindingInstance) (x y : ExtReg) (b0 : ModelBasis)
    (hm : regSize x.active = Nat.log2 (2 * inst.N ^ 2))
    (hn : regSize y.active = Nat.log2 (2 * inst.N))
    (hinput : IdealOrderFindingInput qs x y b0) :
    (coeffMatrix x.active y.active b0
      (evalG ((H_reg x.active) ;; (initY1 y.active) ;;
        (modExpIdeal' qs inst.a inst.N x.active y.active)) (ket b0))).rank
      = ord inst.a inst.N inst.coprime := by
  obtain ⟨hNy, hrQ⟩ := shor_sizes inst x y hm hn
  have hpre := eval_orderFindingIdeal_prefix (qs := qs) inst x y b0
    (basicSetting_of_shor_instance inst _ _ hm hn) hinput
  have hpre' : evalG ((H_reg x.active) ;; (initY1 y.active) ;;
      (modExpIdeal' qs inst.a inst.N x.active y.active)) (ket b0)
      = idealPreIQFTState qs inst.a inst.N x y b0 := hpre
  rw [hpre', coeff_preIQFT inst x y b0 hinput hNy, rank_smul_of_ne_zero _ (by
    have : (0 : ℝ) < Real.sqrt (ASize x.active : ℝ) := by
      apply Real.sqrt_pos.mpr
      simp only [ASize]
      positivity
    simpa using this.ne'), rank_powMatrix inst _ _ hNy hrQ]

/-! ## The final state -/

/-- **Schmidt rank `r` after the inverse QFT.** The coefficient matrix of the final state is
`(1/√Q) · M* · P`, with `M` the unitary QFT matrix. -/
theorem schmidtRank_final (inst : ShorOrderFindingInstance) (x y : ExtReg) (b0 : ModelBasis)
    (hm : regSize x.active = Nat.log2 (2 * inst.N ^ 2))
    (hn : regSize y.active = Nat.log2 (2 * inst.N))
    (hinput : IdealOrderFindingInput qs x y b0) :
    (coeffMatrix x.active y.active b0
      (evalG (orderFindingIdeal qs inst.a inst.N x y) (ket b0))).rank
      = ord inst.a inst.N inst.coprime := by
  obtain ⟨hNy, hrQ⟩ := shor_sizes inst x y hm hn
  set Q := ASize x.active
  set M : Matrix (Fin Q) (Fin Q) ℂ := qftMatrix x.width
  have hQ : (0 : ℝ) < Q := by simp only [Q, ASize]; positivity
  have hc : (1 / ((Real.sqrt (Q : ℝ) : ℝ) : ℂ)) ≠ 0 := by
    have : (0 : ℝ) < Real.sqrt (Q : ℝ) := Real.sqrt_pos.mpr hQ
    simpa using this.ne'
  have hcoeff : coeffMatrix x.active y.active b0
      (evalG (orderFindingIdeal qs inst.a inst.N x y) (ket b0))
      = (1 / ((Real.sqrt (Q : ℝ) : ℝ) : ℂ)) • (star M * powMatrix inst.a inst.N x.active y.active) := by
    funext o s
    have h := final_amplitude inst x y b0 hm hn hinput o.1 o.2 s.1 s.2
    simp only [coeffMatrix]
    change evalG (orderFindingIdeal qs inst.a inst.N x y) (ket b0)
      (outBasis x.active y.active o.1 s.1 b0) = _
    rw [h, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_filter,
      Finset.mul_sum, Finset.sum_range (fun t => if inst.a ^ t % inst.N = s.1
        then 1 / (Q : ℂ) * conj (ω Q) ^ (o.1 * t) else 0)]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hM0 : M t o = (1 / ((Real.sqrt ((2 ^ x.width : ℕ) : ℝ) : ℝ) : ℂ))
        * ω (2 ^ x.width) ^ (o.1 * t.1) := rfl
    have hM : star M o t = conj (1 / ((Real.sqrt ((2 ^ x.width : ℕ) : ℝ) : ℝ) : ℂ))
        * conj (ω (2 ^ x.width)) ^ (o.1 * t.1) := by
      rw [Matrix.star_apply, hM0, star_mul', star_pow]
      rfl
    rw [hM, powMatrix]
    have hωQ : ω (2 ^ x.width) = ω Q := rfl
    have hw : ((2 ^ x.width : ℕ) : ℝ) = (Q : ℝ) := rfl
    rw [hωQ, hw, map_div₀, map_one, Complex.conj_ofReal]
    split_ifs
    · rw [mul_one]
      have hsq : (1 / ((Real.sqrt (Q : ℝ) : ℝ) : ℂ)) * (1 / ((Real.sqrt (Q : ℝ) : ℝ) : ℂ))
          = 1 / (Q : ℂ) := by
        rw [div_mul_div_comm, one_mul, ← Complex.ofReal_mul, Real.mul_self_sqrt hQ.le]
        push_cast
        rfl
      rw [← hsq]
      ring
    · simp
  have hunit : IsUnit (star M).det := by
    apply Matrix.isUnit_det_of_left_inverse (B := M)
    have := qftMatrix_unitary x.width
    rw [Matrix.mem_unitaryGroup_iff] at this
    exact this
  rw [hcoeff, rank_smul_of_ne_zero _ hc, Matrix.rank_mul_eq_right_of_isUnit_det _ _ hunit,
    rank_powMatrix inst _ _ hNy hrQ]

#print axioms schmidtRank_preIQFT
#print axioms schmidtRank_final

end Precision
end Model
end Shor
