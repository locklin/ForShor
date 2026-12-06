import ForShor.ShorVerification.Model.Precision.Underflow
import ForShor.ShorVerification.Model.Precision.Nearest
import Mathlib.Algebra.AlgebraicCard
import Mathlib.FieldTheory.AlgebraicClosure

/-!
# Exact arithmetic in a countable field

The other files of this folder round the amplitudes. This file asks the exact question:
which numbers does an exact run of Shor's algorithm actually use?

## The results

* `evalG_algebraic` and `evalLG_algebraic`: every circuit of ForShor, in the high-level
  language and in the lowered language, sends a basis state to a state whose amplitudes
  are all algebraic numbers. Every angle in ForShor is a rational multiple of `π`, so
  every phase is a root of unity, and the only other irrational number is `1/√2^w`.
* `algebraic_countable`: the algebraic numbers are countable. So no exact run of
  ForShor needs a real number with an infinite expansion. Every amplitude has a finite
  exact description.
* `hadamard_not_gaussian_rational`, `sqrt_two_mem_of_hadamard` and
  `omega_mem_of_qft`: the exact gates leave `ℚ` and `ℚ(i)`. A field that holds the
  amplitudes of `H|0⟩` contains `√2`. A field that holds the amplitudes of the `w`-qubit
  QFT of `|1⟩` contains the root of unity `ω(2^w) = exp(2πi/2^w)`.
* `orderFindingIdeal_cyclotomic`: for the ideal order-finding circuit, the cyclotomic
  field `ℚ(ω(2^m))` is enough, with `m ≥ 3` the number of exponent qubits. With the
  previous point, this is the smallest field that the exact inverse QFT can use.
  `ExactRun.lean` shows that the final state itself needs `ω(2^m)`.
-/

namespace Shor
namespace Model
namespace Precision

open Classical
open scoped ComplexConjugate

/-! ## States with amplitudes in a subfield -/

/-- Every amplitude of `ψ` lies in `F`. -/
def FValued (F : Subfield ℂ) (ψ : State) : Prop := ∀ β, ψ β ∈ F

/-- `L` sends every ket to a state whose amplitudes, and their conjugates, lie in `F`. -/
def KetsIn (F : Subfield ℂ) (L : State ≃ₗᵢ[ℂ] State) : Prop :=
  ∀ β δ, (L (ket β)) δ ∈ F ∧ conj ((L (ket β)) δ) ∈ F

theorem fvalued_ket (F : Subfield ℂ) (b : ModelBasis) : FValued F (ket b) := by
  intro β
  rw [ket, Finsupp.single_apply]
  split_ifs
  · exact F.one_mem
  · exact F.zero_mem

theorem smul_ket_mem (F : Subfield ℂ) {c : ℂ} (hc : c ∈ F ∧ conj c ∈ F) (g δ : ModelBasis) :
    (c • ket g) δ ∈ F ∧ conj ((c • ket g) δ) ∈ F := by
  rw [Finsupp.smul_apply, ket, Finsupp.single_apply, smul_eq_mul]
  split_ifs
  · simpa using hc
  · simp

theorem sum_smul_ket_mem (F : Subfield ℂ) {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (g : ι → ModelBasis) (hc : ∀ i, c i ∈ F ∧ conj (c i) ∈ F) (δ : ModelBasis) :
    (∑ i ∈ s, c i • ket (g i)) δ ∈ F ∧ conj ((∑ i ∈ s, c i • ket (g i)) δ) ∈ F := by
  rw [Finset.sum_apply']
  refine ⟨F.sum_mem fun i _ => (smul_ket_mem F (hc i) (g i) δ).1, ?_⟩
  rw [map_sum]
  exact F.sum_mem fun i _ => (smul_ket_mem F (hc i) (g i) δ).2

/-- If `L` sends kets into `F`, it sends every `F`-valued state into `F`. -/
theorem KetsIn.map {F : Subfield ℂ} {L : State ≃ₗᵢ[ℂ] State} (hL : KetsIn F L) {ψ : State}
    (h : FValued F ψ) : FValued F (L ψ) := by
  revert h
  refine Finsupp.induction ψ ?_ ?_
  · intro _ γ
    simp [F.zero_mem]
  · intro a c f haf _ ih hall γ
    have hfa : f a = 0 := Finsupp.notMem_support_iff.mp haf
    have hca : c ∈ F := by
      have := hall a
      rwa [Finsupp.add_apply, Finsupp.single_eq_same, hfa, add_zero] at this
    have hf : FValued F f := fun β => by
      have h1 := hall β
      have hs : Finsupp.single a c β ∈ F := by
        rw [Finsupp.single_apply]
        split_ifs
        · exact hca
        · exact F.zero_mem
      have : f β = (Finsupp.single a c + f) β - Finsupp.single a c β := by simp
      rw [this]
      exact F.sub_mem h1 hs
    have hsingle : Finsupp.single a c = c • ket a := by
      rw [ket, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [map_add, Finsupp.add_apply, hsingle, map_smul, Finsupp.smul_apply, smul_eq_mul]
    exact F.add_mem (F.mul_mem hca (hL a γ).1) (ih hf γ)

/-- **Inverses.** If `L` sends kets into `F` with conjugates, then so does `L⁻¹` on every
`F`-valued state: the amplitude of `L⁻¹ φ` at `γ` is `⟨L|γ⟩, φ⟩`. -/
theorem KetsIn.symm_map {F : Subfield ℂ} {L : State ≃ₗᵢ[ℂ] State} (hL : KetsIn F L)
    {φ : State} (h : FValued F φ) : FValued F (L.symm φ) := by
  intro γ
  have hinner : innerS (ket γ) (L.symm φ) = innerS (L (ket γ)) φ := by
    rw [← inner_eq_innerS, ← inner_eq_innerS]
    rw [← L.inner_map_map (ket γ) (L.symm φ), L.apply_symm_apply]
  rw [apply_eq_innerS_ket, hinner, innerS_eq_sum _ _ (subset_refl _)]
  exact F.sum_mem fun δ _ => F.mul_mem (hL γ δ).2 (h δ)

theorem ketsIn_permLift (F : Subfield ℂ) (σ : Equiv.Perm ModelBasis) :
    KetsIn F (permLift σ) := by
  intro β δ
  rw [permLift_ket]
  simpa using smul_ket_mem F ⟨F.one_mem, by simp [F.one_mem]⟩ (σ β) δ

theorem ketsIn_refl (F : Subfield ℂ) : KetsIn F (LinearIsometryEquiv.refl ℂ State) := by
  intro β δ
  simpa using smul_ket_mem F ⟨F.one_mem, by simp [F.one_mem]⟩ β δ

theorem ketsIn_diagLift (F : Subfield ℂ) (d : ModelBasis → ℂ) (hd : ∀ b, ‖d b‖ = 1)
    (hF : ∀ b, d b ∈ F ∧ conj (d b) ∈ F) : KetsIn F (diagLift d hd) := by
  intro β δ
  rw [diagLift_ket]
  exact smul_ket_mem F (hF β) β δ

theorem ketsIn_blockLift (F : Subfield ℂ) (r : Reg)
    (M : Matrix (Fin (ASize r)) (Fin (ASize r)) ℂ)
    (hM : M ∈ Matrix.unitaryGroup (Fin (ASize r)) ℂ)
    (hF : ∀ i j, M i j ∈ F ∧ conj (M i j) ∈ F) : KetsIn F (blockLift r M hM) := by
  intro β δ
  rw [blockLift_ket]
  exact sum_smul_ket_mem F _ _ _ (fun y => hF y _) δ

/-- If `F` is closed under conjugation, a map that keeps `F`-valued states sends kets
into `F` with conjugates. -/
theorem ketsIn_of_map {F : Subfield ℂ} (hconj : ∀ z ∈ F, conj z ∈ F)
    {L : State ≃ₗᵢ[ℂ] State} (h : ∀ ψ, FValued F ψ → FValued F (L ψ)) : KetsIn F L :=
  fun β δ => ⟨h _ (fvalued_ket F β) δ, hconj _ (h _ (fvalued_ket F β) δ)⟩

/-! ## The algebraic numbers -/

/-- The field of algebraic numbers inside `ℂ`. -/
noncomputable def algNum : Subfield ℂ := (algebraicClosure ℚ ℂ).toSubfield

theorem mem_algNum {z : ℂ} : z ∈ algNum ↔ IsAlgebraic ℚ z := mem_algebraicClosure_iff

/-- **The algebraic numbers are countable.** -/
theorem algebraic_countable : (algNum : Set ℂ).Countable := by
  have : (algNum : Set ℂ) = {z : ℂ | IsAlgebraic ℚ z} := by
    ext z
    exact mem_algNum
  rw [this]
  exact Algebraic.countable ℚ ℂ

theorem algNum_conj {z : ℂ} (h : z ∈ algNum) : conj z ∈ algNum := by
  rw [mem_algNum] at h ⊢
  exact h.algHom (Complex.conjAe.toAlgHom.restrictScalars ℚ)

theorem algNum_of_pow_eq_one {z : ℂ} {n : ℕ} (hn : 0 < n) (h : z ^ n = 1) : z ∈ algNum := by
  rw [mem_algNum]
  exact (IsIntegral.of_pow hn (by rw [h]; exact isIntegral_one)).isAlgebraic

/-- `exp(i π q)` for rational `q` is a root of unity. -/
theorem algNum_exp_rat (q : ℚ) : Complex.exp ((((q : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I)
    ∈ algNum := by
  apply algNum_of_pow_eq_one (n := 2 * q.den) (by positivity)
  rw [← Complex.exp_nat_mul]
  have : ((2 * q.den : ℕ) : ℂ) * ((((q : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I)
      = (q.num : ℂ) * (2 * Real.pi * Complex.I) := by
    have hq : (q : ℂ) = (q.num : ℂ) / (q.den : ℂ) := Rat.cast_def q
    have hd : (q.den : ℂ) ≠ 0 := by exact_mod_cast q.den_nz
    push_cast
    rw [hq]
    field_simp
  rw [this, Complex.exp_int_mul_two_pi_mul_I]

theorem algNum_omega (N : ℕ) : ω N ∈ algNum := by
  have : ω N = Complex.exp (((((2 / N : ℚ) : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I) := by
    unfold ω
    congr 1
    push_cast
    ring
  rw [this]
  exact algNum_exp_rat _

theorem algNum_inv_sqrt_nat (n : ℕ) : (1 / (Real.sqrt (n : ℝ) : ℂ)) ∈ algNum := by
  apply algNum.div_mem algNum.one_mem
  rw [mem_algNum]
  apply IsAlgebraic.of_pow (n := 2) (by norm_num)
  have : ((Real.sqrt (n : ℝ) : ℝ) : ℂ) ^ 2 = algebraMap ℚ ℂ (n : ℚ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
    simp
  rw [this]
  exact isAlgebraic_algebraMap _

theorem algNum_pair {z : ℂ} (h : z ∈ algNum) : z ∈ algNum ∧ conj z ∈ algNum :=
  ⟨h, algNum_conj h⟩

/-! ## Every gate keeps algebraic amplitudes -/

theorem algNum_hadamard (i j : Fin 2) : hadamardMatrix i j ∈ algNum := by
  have h := algNum_inv_sqrt_nat 2
  push_cast at h
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ∈ algNum := by
    simpa using algNum.inv_mem h
  fin_cases i <;> fin_cases j <;> simp [hadamardMatrix, h2]

theorem algNum_qft (w : ℕ) (i j : Fin (2 ^ w)) : qftMatrix w i j ∈ algNum := by
  rw [qftMatrix_apply]
  exact algNum.mul_mem (algNum_inv_sqrt_nat _) (algNum.pow_mem (algNum_omega _) _)

theorem algNum_phaseProd (phi : Angle) (x z : ExtReg) (b : ModelBasis) :
    phaseProdDiag phi x z b ∈ algNum := by
  have : phaseProdDiag phi x z b = Complex.exp
      (((((phi * (extToInt x b) * (extToInt z b) : ℚ) : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I) := by
    unfold phaseProdDiag Angle.toReal
    congr 1
    push_cast
    ring
  rw [this]
  exact algNum_exp_rat _

theorem algNum_lowPhase (q : ℕ) (θ : Angle) (b : ModelBasis) : lowPhaseDiag q θ b ∈ algNum := by
  unfold lowPhaseDiag Angle.toReal
  split_ifs
  · exact algNum_exp_rat θ
  · exact algNum.one_mem

/-- **Every high-level gate keeps algebraic amplitudes.** -/
theorem evalG_preserves_algNum (U : Gate) :
    ∀ ψ : State, FValued algNum ψ → FValued algNum (evalG U ψ) := by
  induction U with
  | id => exact fun ψ h => h
  | seq U V ihU ihV => exact fun ψ h => ihV _ (ihU ψ h)
  | adj U ih =>
      exact fun ψ h => (ketsIn_of_map (fun _ hz => algNum_conj hz) ih).symm_map h
  | H q =>
      exact fun ψ h => (ketsIn_blockLift algNum (qubitReg q) hadamardMatrix
        hadamardMatrix_unitary fun i j => algNum_pair (algNum_hadamard i j)).map h
  | QFT e =>
      exact fun ψ h => (ketsIn_blockLift algNum e.active (qftMatrix e.width)
        (qftMatrix_unitary e.width) fun i j => algNum_pair (algNum_qft _ i j)).map h
  | SignedPhaseProd phi x z =>
      exact fun ψ h => (ketsIn_diagLift algNum _ _
        fun b => algNum_pair (algNum_phaseProd phi x z b)).map h
  | CSignedPhaseProd ctrl phi x z =>
      exact fun ψ h => (ketsIn_diagLift algNum _ _ fun b => algNum_pair (by
        unfold cPhaseProdDiag
        split_ifs
        · exact algNum_phaseProd phi x z b
        · exact algNum.one_mem)).map h
  | zeroExtend _ _ => exact fun ψ h => (ketsIn_refl algNum).map h
  | zeroDealloc _ _ => exact fun ψ h => (ketsIn_refl algNum).map h
  | _ => exact fun ψ h => (ketsIn_permLift algNum _).map h

/-- **Every lowered gate keeps algebraic amplitudes.** -/
theorem evalLG_preserves_algNum (U : LowGate) :
    ∀ ψ : State, FValued algNum ψ → FValued algNum (evalLG U ψ) := by
  induction U with
  | id => exact fun ψ h => h
  | seq U V ihU ihV => exact fun ψ h => ihV _ (ihU ψ h)
  | adj U ih =>
      exact fun ψ h => (ketsIn_of_map (fun _ hz => algNum_conj hz) ih).symm_map h
  | H q =>
      exact fun ψ h => (ketsIn_blockLift algNum (qubitReg q) hadamardMatrix
        hadamardMatrix_unitary fun i j => algNum_pair (algNum_hadamard i j)).map h
  | Phase q θ =>
      exact fun ψ h => (ketsIn_diagLift algNum _ _
        fun b => algNum_pair (algNum_lowPhase q θ b)).map h
  | zeroExtend _ _ => exact fun ψ h => (ketsIn_refl algNum).map h
  | zeroDealloc _ _ => exact fun ψ h => (ketsIn_refl algNum).map h
  | _ => exact fun ψ h => (ketsIn_permLift algNum _).map h

/-- **Exact runs use only algebraic numbers.** Every high-level circuit of ForShor sends
a basis state to a state whose amplitudes are all algebraic. -/
theorem evalG_algebraic (U : Gate) (b0 β : ModelBasis) :
    IsAlgebraic ℚ (evalG U (ket b0) β) :=
  mem_algNum.mp (evalG_preserves_algNum U _ (fvalued_ket _ b0) β)

/-- The same for every lowered circuit, including the circuit of
`Shor_correct_approx_lowered`. -/
theorem evalLG_algebraic (U : LowGate) (b0 β : ModelBasis) :
    IsAlgebraic ℚ (evalLG U (ket b0) β) :=
  mem_algNum.mp (evalLG_preserves_algNum U _ (fvalued_ket _ b0) β)

#print axioms evalG_algebraic
#print axioms evalLG_algebraic
#print axioms algebraic_countable

/-! ## The exact gates leave `ℚ(i)` -/

/-- **`ℚ(i)` is not enough for `H`.** The amplitude of `H|0⟩` at `|0⟩` is `1/√2`, which
is not `a + c·i` for rationals `a`, `c`. -/
theorem hadamard_not_gaussian_rational (q : ℕ) (b0 : ModelBasis) (hb : b0 q = false) :
    ¬ ∃ a c : ℚ, evalG (Gate.H q) (ket b0) b0 = ⟨a, c⟩ := by
  rintro ⟨a, c, h⟩
  rw [hadamard_apply_of_fresh q (fresh_ket hb) b0,
    Function.update_eq_self_iff.mpr hb.symm, ket, Finsupp.single_eq_same, mul_one] at h
  have hre := congrArg Complex.re h
  simp only [one_div, Complex.inv_re, Complex.ofReal_re, Complex.normSq_ofReal] at hre
  have hs : (0 : ℝ) < Real.sqrt 2 := by positivity
  have hre' : (Real.sqrt 2)⁻¹ = (a : ℝ) := by
    rw [← hre]
    field_simp
  apply irrational_sqrt_two
  refine ⟨a⁻¹, ?_⟩
  push_cast
  rw [← hre', inv_inv]

/-- A field that holds the amplitudes of `H|0⟩` contains `√2`. -/
theorem sqrt_two_mem_of_hadamard (F : Subfield ℂ) (q : ℕ) (b0 : ModelBasis)
    (hb : b0 q = false) (hF : FValued F (evalG (Gate.H q) (ket b0))) :
    ((Real.sqrt 2 : ℝ) : ℂ) ∈ F := by
  have h := hF b0
  rw [hadamard_apply_of_fresh q (fresh_ket hb) b0,
    Function.update_eq_self_iff.mpr hb.symm, ket, Finsupp.single_eq_same, mul_one] at h
  simpa using F.inv_mem h

/-- The amplitude of a block gate's output on a ket, at one written value. -/
theorem blockLift_ket_apply (r : Reg) (M : Matrix (Fin (ASize r)) (Fin (ASize r)) ℂ)
    (hM : M ∈ Matrix.unitaryGroup (Fin (ASize r)) ℂ) (b : ModelBasis) (y : Fin (ASize r)) :
    blockLift r M hM (ket b) (mWriteNat r y.1 b) = M y (blockIdx r b) := by
  rw [blockLift_ket, Finset.sum_apply', Finset.sum_eq_single y]
  · rw [Finsupp.smul_apply, ket, Finsupp.single_eq_same, smul_eq_mul, mul_one]
  · intro y' _ hne
    rw [Finsupp.smul_apply, ket, Finsupp.single_apply, ite_eq_right, smul_zero]
    intro heq
    exact hne (Fin.ext ((mWriteNat_eq_iff y'.2 y.2).mp heq).1)
  · intro h
    exact absurd (Finset.mem_univ y) h

/-- **A field that holds the QFT of `|1⟩` contains `ω(2^w)`.** The QFT of `|1⟩` has
amplitudes `c` and `c · ω(2^w)` on `|0⟩` and `|1⟩`, so their ratio is in the field. -/
theorem omega_mem_of_qft (F : Subfield ℂ) (e : ExtReg) (b : ModelBasis)
    (hb : mToNat e.active b = 1) (hw : 1 ≤ e.width)
    (hF : FValued F (evalG (Gate.QFT e) (ket b))) : ω (2 ^ e.width) ∈ F := by
  have hsize : ASize e.active = 2 ^ e.width := rfl
  have h1lt : 1 < ASize e.active := by
    rw [hsize]
    exact Nat.one_lt_two_pow (by omega)
  let y0 : Fin (ASize e.active) := ⟨0, by omega⟩
  let y1 : Fin (ASize e.active) := ⟨1, h1lt⟩
  have hidx : (blockIdx e.active b).1 = 1 := hb
  have a0 := hF (mWriteNat e.active y0.1 b)
  have a1 := hF (mWriteNat e.active y1.1 b)
  change qftLift e (ket b) _ ∈ F at a0 a1
  have v0 : qftLift e (ket b) (mWriteNat e.active y0.1 b)
      = (1 / ((Real.sqrt ((2 ^ e.width : ℕ) : ℝ) : ℝ) : ℂ))
        * ω (2 ^ e.width) ^ ((blockIdx e.active b).1 * 0) :=
    blockLift_ket_apply e.active (qftMatrix e.width) (qftMatrix_unitary e.width) b y0
  have v1 : qftLift e (ket b) (mWriteNat e.active y1.1 b)
      = (1 / ((Real.sqrt ((2 ^ e.width : ℕ) : ℝ) : ℝ) : ℂ))
        * ω (2 ^ e.width) ^ ((blockIdx e.active b).1 * 1) :=
    blockLift_ket_apply e.active (qftMatrix e.width) (qftMatrix_unitary e.width) b y1
  rw [v0, hidx, mul_zero, pow_zero, mul_one] at a0
  rw [v1, hidx, mul_one, pow_one] at a1
  have hc : (1 / ((Real.sqrt ((2 ^ e.width : ℕ) : ℝ) : ℝ) : ℂ)) ≠ 0 := by simp
  have := F.div_mem a1 a0
  rwa [mul_div_cancel_left₀ _ hc] at this

/-! ## The ideal circuit stays in `ℚ(ω(2^m))` -/

/-- The cyclotomic field `ℚ(ω(2^m))`. -/
noncomputable def cyc (m : ℕ) : Subfield ℂ :=
  (IntermediateField.adjoin ℚ {ω (2 ^ m)}).toSubfield

theorem omega_mem_cyc (m : ℕ) : ω (2 ^ m) ∈ cyc m :=
  IntermediateField.mem_adjoin_simple_self ℚ (ω (2 ^ m))

theorem conj_omega (N : ℕ) : conj (ω N) = (ω N)⁻¹ := by
  unfold ω
  rw [← Complex.exp_conj, ← Complex.exp_neg]
  congr 1
  simp [map_div₀, Complex.conj_ofReal, map_ofNat]
  ring

theorem omega_pow_eq (m k : ℕ) (hk : k ≤ m) :
    ω (2 ^ m) ^ (2 ^ (m - k)) = ω (2 ^ k) := by
  unfold ω
  rw [← Complex.exp_nat_mul]
  congr 1
  have hm : (2 : ℂ) ^ m = 2 ^ (m - k) * 2 ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hk]
  push_cast
  rw [hm]
  field_simp

theorem sqrt_two_eq_omega_eight : ((Real.sqrt 2 : ℝ) : ℂ) = ω (2 ^ 3) + (ω (2 ^ 3))⁻¹ := by
  have h8 : ω (2 ^ 3) = Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) := by
    unfold ω
    congr 1
    push_cast
    ring
  rw [h8, ← Complex.exp_neg, ← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_neg,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four]
  push_cast
  ring

theorem sqrt_two_mem_cyc {m : ℕ} (hm : 3 ≤ m) : ((Real.sqrt 2 : ℝ) : ℂ) ∈ cyc m := by
  rw [sqrt_two_eq_omega_eight, ← omega_pow_eq m 3 hm]
  have h := (cyc m).pow_mem (omega_mem_cyc m) (2 ^ (m - 3))
  exact (cyc m).add_mem h ((cyc m).inv_mem h)

theorem sqrt_two_pow_nat (m : ℕ) : Real.sqrt ((2 ^ m : ℕ) : ℝ) = Real.sqrt 2 ^ m := by
  rw [show ((2 ^ m : ℕ) : ℝ) = (Real.sqrt 2 ^ m) ^ 2 by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
    push_cast
    rfl]
  exact Real.sqrt_sq (by positivity)

theorem cyc_qft_entry {m : ℕ} (hm : 3 ≤ m) (i j : Fin (2 ^ m)) :
    qftMatrix m i j ∈ cyc m ∧ conj (qftMatrix m i j) ∈ cyc m := by
  have hs : ((Real.sqrt 2 : ℝ) : ℂ) ∈ cyc m := sqrt_two_mem_cyc hm
  have hc : (1 / ((Real.sqrt ((2 ^ m : ℕ) : ℝ) : ℝ) : ℂ)) ∈ cyc m := by
    rw [sqrt_two_pow_nat]
    push_cast
    exact (cyc m).div_mem (cyc m).one_mem ((cyc m).pow_mem hs m)
  have hω := omega_mem_cyc m
  rw [qftMatrix_apply]
  refine ⟨(cyc m).mul_mem hc ((cyc m).pow_mem hω _), ?_⟩
  rw [map_mul, map_pow, conj_omega, map_div₀, map_one, Complex.conj_ofReal]
  exact (cyc m).mul_mem hc ((cyc m).pow_mem ((cyc m).inv_mem hω) _)

theorem cyc_hadamard_entry {m : ℕ} (hm : 3 ≤ m) (i j : Fin 2) :
    hadamardMatrix i j ∈ cyc m ∧ conj (hadamardMatrix i j) ∈ cyc m := by
  have hs := sqrt_two_mem_cyc hm
  fin_cases i <;> fin_cases j <;>
    simp [hadamardMatrix, hs, Complex.conj_ofReal, (cyc m).inv_mem, (cyc m).neg_mem]

/-- Keeps `F`-valued states. -/
def Keeps (F : Subfield ℂ) (U : Gate) : Prop := ∀ ψ, FValued F ψ → FValued F (evalG U ψ)

theorem Keeps.seq {F : Subfield ℂ} {U V : Gate} (hU : Keeps F U) (hV : Keeps F V) :
    Keeps F (U ;; V) := fun ψ h => hV _ (hU ψ h)

theorem keeps_foldl_H {F : Subfield ℂ} (hH : ∀ q, Keeps F (Gate.H q)) :
    ∀ (l : List ℕ) (acc : Gate), Keeps F acc →
      Keeps F (l.foldl (fun acc q => Gate.H q ;; acc) acc)
  | [], _, h => h
  | q :: l, acc, h => by
      rw [List.foldl_cons]
      exact keeps_foldl_H hH l _ ((hH q).seq h)

theorem keeps_modExpIdealSteps (F : Subfield ℂ) (a N : ℕ) (data : Reg) :
    ∀ (e : ℕ) (l : List ℕ), Keeps F (modExpIdealSteps qs a N data e l)
  | _, [] => fun _ h => h
  | e, _ :: l => Keeps.seq (fun _ h => (ketsIn_permLift F _).map h)
      (keeps_modExpIdealSteps F a N data (e + 1) l)

/-- **The ideal circuit stays in `ℚ(ω(2^m))`.** With `m ≥ 3` exponent qubits, every
amplitude of the exact run of the ideal order-finding circuit lies in the cyclotomic
field generated by `ω(2^m) = exp(2πi/2^m)`. -/
theorem orderFindingIdeal_cyclotomic (a N : ℕ) (x y : ExtReg) (b0 : ModelBasis)
    (hm : 3 ≤ regSize x.active) :
    FValued (cyc (regSize x.active)) (evalG (orderFindingIdeal qs a N x y) (ket b0)) := by
  set F := cyc (regSize x.active)
  have hH : ∀ q, Keeps F (Gate.H q) := fun q ψ h =>
    (ketsIn_blockLift F (qubitReg q) hadamardMatrix hadamardMatrix_unitary
      fun i j => cyc_hadamard_entry hm i j).map h
  have hinit : Keeps F (initY1 y.active) := by
    unfold initY1
    split
    · exact fun _ h => h
    · exact fun _ h => (ketsIn_permLift F _).map h
  have hIQFT : Keeps F (IQFT x) := fun ψ h =>
    (ketsIn_blockLift F x.active (qftMatrix x.width) (qftMatrix_unitary x.width)
      fun i j => cyc_qft_entry hm i j).symm_map h
  have hall : Keeps F (orderFindingIdeal qs a N x y) :=
    Keeps.seq (keeps_foldl_H hH _ _ fun _ h => h)
      (Keeps.seq hinit (Keeps.seq (keeps_modExpIdealSteps F a N y.active 0 _) hIQFT))
  exact hall _ (fvalued_ket F b0)

#print axioms hadamard_not_gaussian_rational
#print axioms omega_mem_of_qft
#print axioms orderFindingIdeal_cyclotomic

end Precision
end Model
end Shor
