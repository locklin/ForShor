import ForShor.ShorVerification.Model.Precision.SchmidtRank

/-!
# Shor's state is not a product of small blocks

Jozsa and Linden (2003) showed that a pure-state computation whose state is, at every step,
a product of blocks of at most `p` qubits has an efficient classical simulation. This file
shows that the state of Shor's algorithm is not of that form, unless every prime factor of
the order `r` is at most `2^p`.

## The argument

If a state is a product over blocks, the reduced state of the exponent register is a
product over the exponent parts of the blocks. So its pattern of nonzero entries is a
product too. For Shor's state before the inverse QFT, the entry `ρ[t,t']` is not zero
exactly when `t ≡ t' (mod r)`. If the relation "same residue mod `r`" is a product over
groups of bits, then the number of residue classes is a product `r = c₁ · c₂ · …`, with
`c_j` the number of classes of group `j`, and `c_j ≤ 2^(size of group j)`. So every prime
factor of `r` is at most `2^p`.

## The results

* `card_classes_eq_prod`: an equivalence relation on bit strings that is a product over
  groups of bits has as many classes as the product of the class counts of the groups.
* `prime_dvd_le_of_factor`: so when the relation is "same residue mod `r`", every prime
  factor of `r` is at most `2^p`, with `p` the largest group.
* `gram_preIQFT`: the reduced state of the exponent register before the inverse QFT has
  entry `(1/Q) · [a^t ≡ a^t' (mod N)]`.
* `blocked_gram_factor`: a state that is a product over blocks has a reduced state that is
  a product over the exponent parts of the blocks.
* `shor_not_blocked`: if Shor's state before the inverse QFT is a product over blocks with
  at most `p` exponent qubits each, every prime factor of `r` is at most `2^p`.

The blocks may hold any number of data qubits. Only their exponent parts are bounded. When
`r` is a power of two, the relation does split bit by bit, and the theorem allows that.
-/

namespace Shor
namespace Model
namespace Precision

open Classical
open scoped ComplexConjugate

/-! ## Bit strings split into groups -/

section Groups

set_option linter.unusedSectionVars false

variable {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (g : Fin m → ι)

/-- The bit positions in group `j`. -/
abbrev Grp (j : ι) : Type := {i : Fin m // g i = j}

/-- The bits of `b` in group `j`. -/
def restr (b : Fin m → Fin 2) (j : ι) : Grp g j → Fin 2 := fun i => b i.1

/-- Put the groups back together. -/
def glue (u : (j : ι) → Grp g j → Fin 2) : Fin m → Fin 2 := fun i => u (g i) ⟨i, rfl⟩

theorem restr_glue (u : (j : ι) → Grp g j → Fin 2) (j : ι) : restr g (glue g u) j = u j := by
  funext ⟨i, hi⟩
  subst hi
  rfl

/-- `u` on group `j`, `0` elsewhere. -/
def ext (j : ι) (u : Grp g j → Fin 2) : Fin m → Fin 2 :=
  fun i => if hi : g i = j then u ⟨i, hi⟩ else 0

theorem restr_ext_self (j : ι) (u : Grp g j → Fin 2) : restr g (ext g j u) j = u := by
  funext ⟨i, hi⟩
  simp [restr, ext, hi]

theorem restr_ext_ne {j j' : ι} (h : j' ≠ j) (u : Grp g j → Fin 2) :
    restr g (ext g j u) j' = fun _ => 0 := by
  funext ⟨i, hi⟩
  subst hi
  simp [restr, ext, h]

variable {g}

/-- If an equivalence relation on bit strings is a product of relations on the groups,
then each group relation is an equivalence relation too. -/
theorem group_equivalence {R : (Fin m → Fin 2) → (Fin m → Fin 2) → Prop} (hR : Equivalence R)
    {S : (j : ι) → (Grp g j → Fin 2) → (Grp g j → Fin 2) → Prop}
    (hfac : ∀ b b', R b b' ↔ ∀ j, S j (restr g b j) (restr g b' j)) (j : ι) :
    Equivalence (S j) := by
  have hrefl : ∀ j' (u : Grp g j' → Fin 2), S j' u u := by
    intro j' u
    have := (hfac (ext g j' u) (ext g j' u)).mp (hR.refl _) j'
    rwa [restr_ext_self] at this
  have hiff : ∀ u u' : Grp g j → Fin 2, S j u u' ↔ R (ext g j u) (ext g j u') := by
    intro u u'
    rw [hfac]
    constructor
    · intro h j'
      by_cases hj : j' = j
      · subst hj
        rw [restr_ext_self, restr_ext_self]
        exact h
      · rw [restr_ext_ne g hj, restr_ext_ne g hj]
        exact hrefl j' _
    · intro h
      have := h j
      rwa [restr_ext_self, restr_ext_self] at this
  refine ⟨fun u => hrefl j u, fun h => ?_, fun h h' => ?_⟩
  · exact (hiff _ _).mpr (hR.symm ((hiff _ _).mp h))
  · exact (hiff _ _).mpr (hR.trans ((hiff _ _).mp h) ((hiff _ _).mp h'))

/-- The class of `u` under `S j`. -/
noncomputable def cls (S : (j : ι) → (Grp g j → Fin 2) → (Grp g j → Fin 2) → Prop) (j : ι)
    (u : Grp g j → Fin 2) : Finset (Grp g j → Fin 2) :=
  Finset.univ.filter (S j u)

/-- **Classes multiply.** If an equivalence relation on bit strings is a product of
relations on the groups, its number of classes, counted as the image of any function
`κ` whose fibres are exactly the classes, is the product of the class counts of the
groups. -/
theorem card_classes_eq_prod {R : (Fin m → Fin 2) → (Fin m → Fin 2) → Prop}
    (hR : Equivalence R)
    {S : (j : ι) → (Grp g j → Fin 2) → (Grp g j → Fin 2) → Prop}
    (hfac : ∀ b b', R b b' ↔ ∀ j, S j (restr g b j) (restr g b' j))
    {α : Type} [DecidableEq α] (κ : (Fin m → Fin 2) → α) (hκ : ∀ b b', R b b' ↔ κ b = κ b') :
    (Finset.univ.image κ).card = ∏ j, (Finset.univ.image (cls S j)).card := by
  have heq := group_equivalence hR hfac
  -- the signature of a bit string: its class in every group
  let σ : (Fin m → Fin 2) → ((j : ι) → Finset (Grp g j → Fin 2)) :=
    fun b j => cls S j (restr g b j)
  have hcls : ∀ j (u u' : Grp g j → Fin 2), S j u u' ↔ cls S j u = cls S j u' := by
    intro j u u'
    constructor
    · intro h
      ext w
      simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hw => (heq j).trans ((heq j).symm h) hw, fun hw => (heq j).trans h hw⟩
    · intro h
      have : u' ∈ cls S j u := by
        rw [h]
        simp [cls, (heq j).refl u']
      simpa [cls] using this
  have hσ : ∀ b b', κ b = κ b' ↔ σ b = σ b' := by
    intro b b'
    rw [← hκ, hfac]
    constructor
    · intro h
      funext j
      exact (hcls j _ _).mp (h j)
    · intro h j
      exact (hcls j _ _).mpr (congrFun h j)
  -- the images of `κ` and `σ` have the same size
  have hcard : (Finset.univ.image κ).card = (Finset.univ.image σ).card := by
    apply Finset.card_bij (fun a ha => σ (Classical.choose (Finset.mem_image.mp ha)))
    · intro a ha
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    · intro a ha a' ha' h
      have e1 := (Classical.choose_spec (Finset.mem_image.mp ha)).2
      have e2 := (Classical.choose_spec (Finset.mem_image.mp ha')).2
      rw [← e1, ← e2]
      exact (hσ _ _).mpr h
    · intro s hs
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hs
      refine ⟨κ b, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
      have e := (Classical.choose_spec (Finset.mem_image.mp
        (Finset.mem_image_of_mem κ (Finset.mem_univ b)))).2
      exact (hσ _ _).mp e
  -- the image of `σ` is the full product of the group images
  have hprod : Finset.univ.image σ
      = Fintype.piFinset (fun j => Finset.univ.image (cls S j)) := by
    ext s
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · rintro ⟨b, rfl⟩ j
      exact ⟨restr g b j, rfl⟩
    · intro h
      choose u hu using h
      refine ⟨glue g u, ?_⟩
      funext j
      show cls S j (restr g (glue g u) j) = s j
      rw [restr_glue, hu]
  rw [hcard, hprod, Fintype.card_piFinset]

/-- **Every prime factor is small.** If "same residue mod `r`" on the values of bit strings
is a product of relations on groups of at most `p` bits, every prime factor of `r` is at
most `2^p`. -/
theorem prime_dvd_le_of_factor {r p : ℕ} (hr : 0 < r) (hrm : r ≤ 2 ^ m)
    (hsize : ∀ j, Fintype.card (Grp g j) ≤ p)
    {S : (j : ι) → (Grp g j → Fin 2) → (Grp g j → Fin 2) → Prop}
    (hfac : ∀ b b', (finFunctionFinEquiv b : ℕ) % r = (finFunctionFinEquiv b' : ℕ) % r
      ↔ ∀ j, S j (restr g b j) (restr g b' j))
    (q : ℕ) (hq : q.Prime) (hqr : q ∣ r) : q ≤ 2 ^ p := by
  let R : (Fin m → Fin 2) → (Fin m → Fin 2) → Prop :=
    fun b b' => (finFunctionFinEquiv b : ℕ) % r = (finFunctionFinEquiv b' : ℕ) % r
  have hR : Equivalence R := ⟨fun _ => rfl, fun h => h.symm, fun h h' => h.trans h'⟩
  let κ : (Fin m → Fin 2) → ℕ := fun b => (finFunctionFinEquiv b : ℕ) % r
  have hκ : ∀ b b', R b b' ↔ κ b = κ b' := fun _ _ => Iff.rfl
  have hc := card_classes_eq_prod hR hfac κ hκ
  -- `κ` hits every residue
  have himg : Finset.univ.image κ = Finset.range r := by
    ext k
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨b, rfl⟩
      exact Nat.mod_lt _ hr
    · intro hk
      refine ⟨finFunctionFinEquiv.symm ⟨k, lt_of_lt_of_le hk hrm⟩, ?_⟩
      show (finFunctionFinEquiv (finFunctionFinEquiv.symm ⟨k, lt_of_lt_of_le hk hrm⟩) : ℕ) % r = k
      rw [Equiv.apply_symm_apply]
      exact Nat.mod_eq_of_lt hk
  rw [himg, Finset.card_range] at hc
  rw [hc] at hqr
  obtain ⟨j, _, hj⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp hqr
  have hpos : 0 < (Finset.univ.image (cls S j)).card := by
    apply Finset.card_pos.mpr
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (fun _ => 0))⟩
  calc q ≤ (Finset.univ.image (cls S j)).card := Nat.le_of_dvd hpos hj
    _ ≤ Fintype.card (Grp g j → Fin 2) := Finset.card_image_le.trans (by rw [Finset.card_univ])
    _ = 2 ^ Fintype.card (Grp g j) := by simp
    _ ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (hsize j)

end Groups

/-! ## The sizes of the residue classes

The squared Schmidt coefficients of Shor's state before the inverse QFT are the class sizes
over `Q` (`SchmidtRank.lean` gives the rank, which is the number of classes). The sizes
differ by at most one, so the spectrum is flat and the entanglement entropy is `log₂ r`
minus a negligible amount. The statement below is the combinatorial half, with no
logarithm in it. -/

theorem nClass_bounds {Q r k : ℕ} (hr : 0 < r) (hk : k < r) :
    Q / r ≤ nClass Q r k ∧ nClass Q r k ≤ Q / r + 1 := by
  have hdm := Nat.div_add_mod Q r
  have hml := Nat.mod_lt Q hr
  refine ⟨Nat.div_le_div_right (by omega), ?_⟩
  have hlt : nClass Q r k < Q / r + 2 := by
    unfold nClass
    rw [Nat.div_lt_iff_lt_mul hr]
    have hexp : (Q / r + 2) * r = r * (Q / r) + 2 * r := by ring
    rw [hexp]
    omega
  omega

/-! ## Products over blocks -/

section Blocks

variable {m n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The reduced state of the row register: `ρ[t,t'] = Σ_s C[t,s] · conj C[t',s]`. -/
noncomputable def gram {Q S : ℕ} (C : Matrix (Fin Q) (Fin S) ℂ) (t t' : Fin Q) : ℂ :=
  ∑ s, C t s * conj (C t' s)

/-- **A product over blocks.** The bits of the row register are split into groups by `gx`,
the bits of the column register by `gy`, and block `j` holds both groups `j`. The
coefficient matrix is a product of one factor per block. -/
def BlockedCoeff (C : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℂ) (gx : Fin m → ι) (gy : Fin n → ι) :
    Prop :=
  ∃ φ : (j : ι) → (Grp gx j → Fin 2) → (Grp gy j → Fin 2) → ℂ,
    ∀ b d, C (finFunctionFinEquiv b) (finFunctionFinEquiv d)
      = ∏ j, φ j (restr gx b j) (restr gy d j)

/-- Bit strings are the same as one bit string per group. -/
def groupEquiv (gy : Fin n → ι) : (Fin n → Fin 2) ≃ ((j : ι) → Grp gy j → Fin 2) where
  toFun d j := restr gy d j
  invFun u := glue gy u
  left_inv d := rfl
  right_inv u := by
    funext j
    exact restr_glue gy u j

/-- **The reduced state of a product is a product.** -/
theorem blocked_gram_factor {C : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℂ} {gx : Fin m → ι}
    {gy : Fin n → ι} (φ : (j : ι) → (Grp gx j → Fin 2) → (Grp gy j → Fin 2) → ℂ)
    (hφ : ∀ b d, C (finFunctionFinEquiv b) (finFunctionFinEquiv d)
      = ∏ j, φ j (restr gx b j) (restr gy d j))
    (b b' : Fin m → Fin 2) :
    gram C (finFunctionFinEquiv b) (finFunctionFinEquiv b')
      = ∏ j, ∑ v : Grp gy j → Fin 2,
          φ j (restr gx b j) v * conj (φ j (restr gx b' j) v) := by
  unfold gram
  rw [← Equiv.sum_comp finFunctionFinEquiv]
  simp_rw [hφ, map_prod, ← Finset.prod_mul_distrib]
  rw [Fintype.prod_sum, ← Equiv.sum_comp (groupEquiv gy).symm]
  have hs : ∀ i, (groupEquiv gy).symm i = glue gy i := fun _ => rfl
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [hs, restr_glue]

end Blocks

/-! ## Shor's state -/

/-- **The reduced state of the exponent register before the inverse QFT** is not zero at
`(t, t')` exactly when `a^t ≡ a^t' (mod N)`. -/
theorem gram_preIQFT_ne_zero (inst : ShorOrderFindingInstance) (x y : ExtReg) (b0 : ModelBasis)
    (hinput : IdealOrderFindingInput qs x y b0) (hNy : inst.N ≤ ASize y.active)
    (t t' : Fin (ASize x.active)) :
    gram (coeffMatrix x.active y.active b0 (idealPreIQFTState qs inst.a inst.N x y b0)) t t' ≠ 0
      ↔ inst.a ^ t.1 % inst.N = inst.a ^ t'.1 % inst.N := by
  have hN0 : 0 < inst.N := by have := inst.range; omega
  rw [coeff_preIQFT inst x y b0 hinput hNy]
  set c : ℂ := 1 / ((Real.sqrt (ASize x.active : ℝ) : ℝ) : ℂ)
  have hc : c ≠ 0 := by
    have : (0 : ℝ) < Real.sqrt (ASize x.active : ℝ) := by
      apply Real.sqrt_pos.mpr
      simp only [ASize]
      positivity
    simpa [c] using this.ne'
  set s0 : Fin (ASize y.active) := ⟨inst.a ^ t.1 % inst.N, lt_of_lt_of_le (Nat.mod_lt _ hN0) hNy⟩
  have hsum : gram (c • powMatrix inst.a inst.N x.active y.active) t t'
      = c * conj c * (if inst.a ^ t'.1 % inst.N = inst.a ^ t.1 % inst.N then 1 else 0) := by
    unfold gram
    rw [Finset.sum_eq_single s0]
    · simp only [Matrix.smul_apply, powMatrix, smul_eq_mul, s0, ite_true, map_mul]
      split_ifs <;> simp
    · intro s _ hs
      simp only [Matrix.smul_apply, powMatrix, smul_eq_mul]
      rw [ite_eq_right (fun h => hs (Fin.ext h.symm))]
      simp
    · intro h
      exact absurd (Finset.mem_univ s0) h
  rw [hsum]
  have hcc : c * conj c ≠ 0 := mul_ne_zero hc ((map_ne_zero _).mpr hc)
  constructor
  · intro h
    by_contra hne
    apply h
    rw [ite_eq_right (fun h' => hne h'.symm), mul_zero]
  · intro h
    rw [ite_eq_left h.symm, mul_one]
    exact hcc

/-- **Shor's state is not a product of small blocks.** If the state of the ideal circuit
before the inverse QFT is a product over blocks with at most `p` exponent qubits each, then
every prime factor of the order `r` is at most `2^p`. The blocks may hold any number of
data qubits. -/
theorem shor_not_blocked (inst : ShorOrderFindingInstance) (x y : ExtReg) (b0 : ModelBasis)
    (hm : regSize x.active = Nat.log2 (2 * inst.N ^ 2))
    (hn : regSize y.active = Nat.log2 (2 * inst.N))
    (hinput : IdealOrderFindingInput qs x y b0)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (gx : Fin (regSize x.active) → ι) (gy : Fin (regSize y.active) → ι) (p : ℕ)
    (hsize : ∀ j, Fintype.card (Grp gx j) ≤ p)
    (hblock : BlockedCoeff (m := regSize x.active) (n := regSize y.active)
      (coeffMatrix x.active y.active b0
        (evalG ((H_reg x.active) ;; (initY1 y.active) ;;
          (modExpIdeal' qs inst.a inst.N x.active y.active)) (ket b0))) gx gy)
    (q : ℕ) (hq : q.Prime) (hqr : q ∣ ord inst.a inst.N inst.coprime) : q ≤ 2 ^ p := by
  obtain ⟨hNy, hrQ⟩ := shor_sizes inst x y hm hn
  have hpre := eval_orderFindingIdeal_prefix (qs := qs) inst x y b0
    (basicSetting_of_shor_instance inst _ _ hm hn) hinput
  have hpre' : evalG ((H_reg x.active) ;; (initY1 y.active) ;;
      (modExpIdeal' qs inst.a inst.N x.active y.active)) (ket b0)
      = idealPreIQFTState qs inst.a inst.N x y b0 := hpre
  rw [hpre'] at hblock
  obtain ⟨φ, hφ⟩ := hblock
  set C := coeffMatrix x.active y.active b0 (idealPreIQFTState qs inst.a inst.N x y b0)
  set r := ord inst.a inst.N inst.coprime
  let S : (j : ι) → (Grp gx j → Fin 2) → (Grp gx j → Fin 2) → Prop := fun j u u' =>
    ∑ v : Grp gy j → Fin 2, φ j u v * conj (φ j u' v) ≠ 0
  apply prime_dvd_le_of_factor (g := gx) (r := r) (ord_pos_of_gcd _ _ _) hrQ hsize (S := S)
    _ q hq hqr
  intro b b'
  have h1 := gram_preIQFT_ne_zero inst x y b0 hinput hNy (finFunctionFinEquiv b)
    (finFunctionFinEquiv b')
  have h2 := blocked_gram_factor (C := C) φ hφ b b'
  rw [← pow_mod_eq_iff]
  refine h1.symm.trans ?_
  have h4 : (∏ j, ∑ v : Grp gy j → Fin 2,
      φ j (restr gx b j) v * conj (φ j (restr gx b' j) v)) ≠ 0
      ↔ ∀ j, S j (restr gx b j) (restr gx b' j) := by
    rw [Finset.prod_ne_zero_iff]
    simp [S]
  exact (congrArg (· ≠ (0 : ℂ)) h2).to_iff.trans h4

#print axioms shor_not_blocked

end Precision
end Model
end Shor
