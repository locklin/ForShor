import ForShor.ShorVerification.Model.Precision.Lowered

/-!
# Floating point with a bounded exponent

`Relative.lean` lets the exponent of a floating-point amplitude go as low as it needs.
This file puts a floor on it. An amplitude part with absolute value below `2^-E`
underflows to `0`. Other values keep `b` mantissa bits as in `roundF`.

## Why the support matters

Underflow is an absolute error of up to `2^-E` per real or imaginary part. Over a state
with `s` nonzero amplitudes it adds up to about `2^-E · √s`. So the proof needs a bound
on `s` along the whole run. Every gate of the ideal circuit changes only qubits of the
exponent register `x` and the data register `y`. So every state in the run agrees with the
input outside those `m + n` qubits, and has at most `2^(m+n)` nonzero amplitudes.

## The results

* `roundE_err`: on a state that agrees with `b0` outside `Q`,
  `‖roundE b E φ - φ‖ ≤ 4 · 2^-b · ‖φ‖ + 2 · 2^-E · √(2^|Q|)`.
* `evalR_dist_local`: errors of the form `ε‖φ‖ + δ` add up over `g` roundings to at
  most `((1 + ε)^g - 1) · ‖ψ‖ + g · (1 + ε)^g · δ`.
* `underflow_orderFindingIdeal_success_ge_half`: for the ideal circuit, with
  `g = 2m + 2`, if `2g · 4 · 2^-b ≤ κ / (12 L)` and
  `2g · 2 · 2^-E · √(2^(m+n)) ≤ κ / (12 L)`, with `L = log(log₂ N + 1)`, the success
  probability is at least `κ / (2L)`.

So the exponent floor `E` must be about `(m + n)/2 + log₂ g + 5`. The exponent field
stores numbers up to `E`, which takes about `log₂ E` bits. For RSA-2048 (`m = 4097`,
`n = 2049`) that is `E ≈ 3100`, or 12 bits plus a sign.

The high-level gates count as one gate each, as in `Relative.lean`.
-/

namespace Shor
namespace Model
namespace Precision

open Classical

/-! ## Rounding with underflow -/

/-- `b` mantissa bits, and values below `2^-E` underflow to `0`. -/
noncomputable def flE (b E : ℕ) (x : ℝ) : ℝ := if |x| < 1 / 2 ^ E then 0 else flR b x

@[simp] theorem flE_zero (b E : ℕ) : flE b E 0 = 0 := by simp [flE]

theorem abs_flE_sub_le (b E : ℕ) (x : ℝ) : |flE b E x - x| ≤ 2 / 2 ^ b * |x| + 1 / 2 ^ E := by
  unfold flE
  split_ifs with h
  · rw [zero_sub, abs_neg]
    have : 0 ≤ 2 / (2 : ℝ) ^ b * |x| := by positivity
    linarith
  · have := abs_flR_sub_le b x
    have : (0 : ℝ) ≤ 1 / 2 ^ E := by positivity
    linarith

noncomputable def flEC (b E : ℕ) (z : ℂ) : ℂ := ⟨flE b E z.re, flE b E z.im⟩

@[simp] theorem flEC_zero (b E : ℕ) : flEC b E 0 = 0 := by
  apply Complex.ext <;> simp [flEC]

theorem normSq_flEC_sub_le (b E : ℕ) (z : ℂ) :
    Complex.normSq (flEC b E z - z)
      ≤ 2 * (2 / 2 ^ b) ^ 2 * Complex.normSq z + 4 * (1 / 2 ^ E) ^ 2 := by
  have h1 := abs_flE_sub_le b E z.re
  have h2 := abs_flE_sub_le b E z.im
  set ε : ℝ := 2 / 2 ^ b
  set δ : ℝ := 1 / 2 ^ E
  have hε : 0 ≤ ε := by positivity
  have hδ : 0 ≤ δ := by positivity
  have s1 : (flE b E z.re - z.re) ^ 2 ≤ 2 * ε ^ 2 * z.re ^ 2 + 2 * δ ^ 2 := by
    have ha := abs_nonneg (flE b E z.re - z.re)
    have : (flE b E z.re - z.re) ^ 2 ≤ (ε * |z.re| + δ) ^ 2 := by
      rw [← sq_abs (flE b E z.re - z.re)]
      exact pow_le_pow_left₀ ha h1 2
    have hsq : |z.re| ^ 2 = z.re ^ 2 := sq_abs _
    nlinarith [sq_nonneg (ε * |z.re| - δ)]
  have s2 : (flE b E z.im - z.im) ^ 2 ≤ 2 * ε ^ 2 * z.im ^ 2 + 2 * δ ^ 2 := by
    have ha := abs_nonneg (flE b E z.im - z.im)
    have : (flE b E z.im - z.im) ^ 2 ≤ (ε * |z.im| + δ) ^ 2 := by
      rw [← sq_abs (flE b E z.im - z.im)]
      exact pow_le_pow_left₀ ha h2 2
    have hsq : |z.im| ^ 2 = z.im ^ 2 := sq_abs _
    nlinarith [sq_nonneg (ε * |z.im| - δ)]
  rw [Complex.normSq_apply, Complex.normSq_apply]
  simp only [flEC, Complex.sub_re, Complex.sub_im]
  nlinarith

/-- Round every amplitude with `flE`. -/
noncomputable def roundE (b E : ℕ) (ψ : State) : State :=
  Finsupp.mapRange (flEC b E) (flEC_zero b E) ψ

theorem roundE_support (b E : ℕ) (ψ : State) : (roundE b E ψ).support ⊆ ψ.support :=
  Finsupp.support_mapRange

/-! ## States that agree with `b0` outside `Q` -/

/-- Every basis state in the support of `φ` agrees with `b0` outside the qubits `Q`. -/
def InCube (Q : Finset ℕ) (b0 : ModelBasis) (φ : State) : Prop :=
  ∀ γ ∈ φ.support, ∀ q, q ∉ Q → γ q = b0 q

theorem InCube.mono {Q : Finset ℕ} {b0 : ModelBasis} {φ ψ : State} (h : InCube Q b0 φ)
    (hs : ψ.support ⊆ φ.support) : InCube Q b0 ψ := fun γ hγ => h γ (hs hγ)

theorem inCube_ket (Q : Finset ℕ) (b0 : ModelBasis) : InCube Q b0 (ket b0) := by
  intro γ hγ q _
  have : γ = b0 := by
    by_contra hne
    rw [Finsupp.mem_support_iff, ket, Finsupp.single_apply, ite_eq_right (Ne.symm hne)] at hγ
    exact hγ rfl
  rw [this]

/-- A state in the cube has at most `2^|Q|` nonzero amplitudes. -/
theorem InCube.card_le {Q : Finset ℕ} {b0 : ModelBasis} {φ : State} (h : InCube Q b0 φ) :
    φ.support.card ≤ 2 ^ Q.card := by
  let f : ModelBasis → (Q → Bool) := fun γ q => γ q
  have hinj : Set.InjOn f (φ.support : Set ModelBasis) := by
    intro γ hγ γ' hγ' hf
    funext q
    by_cases hq : q ∈ Q
    · exact congrFun hf ⟨q, hq⟩
    · rw [h γ hγ q hq, h γ' hγ' q hq]
  calc φ.support.card ≤ (Finset.univ : Finset (Q → Bool)).card :=
        Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) hinj
    _ = 2 ^ Q.card := by simp

/-- **The rounding error on a state in the cube.** -/
theorem roundE_err (b E : ℕ) {Q : Finset ℕ} {b0 : ModelBasis} {φ : State}
    (h : InCube Q b0 φ) :
    ‖roundE b E φ - φ‖ ≤ 4 / 2 ^ b * ‖φ‖ + 2 / 2 ^ E * Real.sqrt (2 ^ Q.card) := by
  set ε : ℝ := 2 / 2 ^ b
  set δ : ℝ := 1 / 2 ^ E
  set s : ℝ := (φ.support.card : ℝ)
  have hs : s ≤ 2 ^ Q.card := by
    simp only [s]
    exact_mod_cast h.card_le
  have hsub : (roundE b E φ - φ).support ⊆ φ.support := by
    intro β hβ
    rw [Finsupp.mem_support_iff] at hβ ⊢
    intro h0
    apply hβ
    simp [roundE, h0]
  have hsq : ‖roundE b E φ - φ‖ ^ 2 ≤ 2 * ε ^ 2 * ‖φ‖ ^ 2 + 4 * δ ^ 2 * s := by
    rw [norm_sq_eq_sum_of_subset _ hsub, norm_sq_eq_sum]
    calc ∑ β ∈ φ.support, Complex.normSq ((roundE b E φ - φ) β)
        ≤ ∑ β ∈ φ.support, (2 * ε ^ 2 * Complex.normSq (φ β) + 4 * δ ^ 2) := by
          apply Finset.sum_le_sum
          intro β _
          have h := normSq_flEC_sub_le b E (φ β)
          rw [Finsupp.sub_apply, roundE, Finsupp.mapRange_apply]
          exact h
      _ = 2 * ε ^ 2 * ∑ β ∈ φ.support, Complex.normSq (φ β) + 4 * δ ^ 2 * s := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
          ring
  have hε : 0 ≤ ε := by positivity
  have hδ : 0 ≤ δ := by positivity
  have hs0 : 0 ≤ s := by positivity
  have hsqrt : Real.sqrt s ≤ Real.sqrt (2 ^ Q.card) := Real.sqrt_le_sqrt hs
  have hrs : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs0
  have hgoal : ‖roundE b E φ - φ‖ ≤ 2 * ε * ‖φ‖ + 2 * δ * Real.sqrt s := by
    apply abs_le_of_sq_le_sq' _ (by positivity) |>.2
    · nlinarith [norm_nonneg φ, Real.sqrt_nonneg s,
        mul_nonneg (mul_nonneg hε hδ) (mul_nonneg (norm_nonneg φ) (Real.sqrt_nonneg s))]
  calc ‖roundE b E φ - φ‖ ≤ 2 * ε * ‖φ‖ + 2 * δ * Real.sqrt s := hgoal
    _ ≤ 4 / 2 ^ b * ‖φ‖ + 2 / 2 ^ E * Real.sqrt (2 ^ Q.card) := by
        simp only [ε, δ]
        have : 2 * (1 / (2 : ℝ) ^ E) * Real.sqrt s ≤ 2 / 2 ^ E * Real.sqrt (2 ^ Q.card) := by
          rw [show 2 * (1 / (2 : ℝ) ^ E) = 2 / 2 ^ E by ring]
          exact mul_le_mul_of_nonneg_left hsqrt (by positivity)
        have h2 : 2 * (2 / (2 : ℝ) ^ b) * ‖φ‖ = 4 / 2 ^ b * ‖φ‖ := by ring
        linarith

/-! ## Gates that change only the qubits in `Q` -/

/-- `L` sends each ket to kets that agree with it outside `Q`. -/
def LocalIn (Q : Finset ℕ) (L : State ≃ₗᵢ[ℂ] State) : Prop :=
  ∀ β, ∀ γ ∈ (L (ket β)).support, ∀ q, q ∉ Q → γ q = β q

theorem LocalIn.map {Q : Finset ℕ} {L : State ≃ₗᵢ[ℂ] State} (hL : LocalIn Q L)
    {b0 : ModelBasis} {φ : State} (h : InCube Q b0 φ) : InCube Q b0 (L φ) := by
  revert h
  refine Finsupp.induction φ ?_ ?_
  · intro _
    simp [InCube]
  · intro a c f haf hc ih hall
    have hsupp : (Finsupp.single a c + f).support = insert a f.support := by
      rw [Finsupp.support_single_add haf hc, Finset.cons_eq_insert]
    have ha : ∀ q, q ∉ Q → a q = b0 q :=
      hall a (by rw [hsupp]; exact Finset.mem_insert_self _ _)
    have hf : InCube Q b0 f := fun γ hγ =>
      hall γ (by rw [hsupp]; exact Finset.mem_insert_of_mem hγ)
    have hs : Finsupp.single a c = c • ket a := by
      rw [ket, Finsupp.smul_single, smul_eq_mul, mul_one]
    intro γ hγ q hq
    rw [map_add, hs, map_smul] at hγ
    rcases Finset.mem_union.mp (Finsupp.support_add hγ) with h1 | h1
    · rw [hL a γ (Finsupp.support_smul h1) q hq, ha q hq]
    · exact ih hf γ h1 q hq

theorem apply_eq_innerS_ket (f : State) (γ : ModelBasis) : f γ = innerS (ket γ) f := by
  rw [innerS_eq_sum (ket γ) f (s := {γ}) Finsupp.support_single_subset, Finset.sum_singleton,
    ket, Finsupp.single_eq_same, map_one, one_mul]

/-- The inverse of a gate that changes only `Q` also keeps the cube. -/
theorem LocalIn.symm_map {Q : Finset ℕ} {L : State ≃ₗᵢ[ℂ] State} (hL : LocalIn Q L)
    {b0 : ModelBasis} {φ : State} (h : InCube Q b0 φ) : InCube Q b0 (L.symm φ) := by
  intro γ hγ q hq
  by_contra hne
  apply Finsupp.mem_support_iff.mp hγ
  have hinner : innerS (ket γ) (L.symm φ) = innerS (L (ket γ)) φ := by
    rw [← inner_eq_innerS, ← inner_eq_innerS]
    rw [← L.inner_map_map (ket γ) (L.symm φ), L.apply_symm_apply]
  rw [apply_eq_innerS_ket, hinner, innerS_eq_sum _ _ (subset_refl _)]
  refine Finset.sum_eq_zero fun δ hδ => ?_
  have hδq : δ q = γ q := hL γ δ hδ q hq
  have : φ δ = 0 := by
    by_contra hφ
    exact hne (hδq ▸ h δ (Finsupp.mem_support_iff.mpr hφ) q hq)
  rw [this, mul_zero]

theorem exists_mem_support_of_sum {ι : Type*} (s : Finset ι) (f : ι → State) {γ : ModelBasis}
    (h : γ ∈ (∑ i ∈ s, f i).support) : ∃ i ∈ s, γ ∈ (f i).support := by
  by_contra hne
  push Not at hne
  apply Finsupp.mem_support_iff.mp h
  rw [Finset.sum_apply']
  exact Finset.sum_eq_zero fun i hi => Finsupp.notMem_support_iff.mp (hne i hi)

theorem localIn_blockLift {Q : Finset ℕ} (r : Reg) (M : Matrix (Fin (ASize r)) (Fin (ASize r)) ℂ)
    (hM : M ∈ Matrix.unitaryGroup (Fin (ASize r)) ℂ) (hr : ∀ q ∈ r.qubits, q ∈ Q) :
    LocalIn Q (blockLift r M hM) := by
  intro β γ hγ q hq
  rw [blockLift_ket] at hγ
  obtain ⟨y, _, hy⟩ := exists_mem_support_of_sum _ _ hγ
  have hy' := Finset.mem_singleton.mp (Finsupp.support_single_subset (Finsupp.support_smul hy))
  rw [hy']
  exact mWriteNat_agree_off r y.1 β q fun hm => hq (hr q hm)

theorem localIn_permLift {Q : Finset ℕ} (σ : Equiv.Perm ModelBasis)
    (hσ : ∀ β q, q ∉ Q → σ β q = β q) : LocalIn Q (permLift σ) := by
  intro β γ hγ q hq
  rw [permLift_ket, ket] at hγ
  rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hγ)]
  exact hσ β q hq

/-! ## Rounded runs that stay in the cube -/

/-- Gates whose rounded run stays in the cube, with one rounding per primitive. -/
inductive LocalGate (Q : Finset ℕ) : Gate → Prop
  | id : LocalGate Q Gate.id
  | seq {U V : Gate} : LocalGate Q U → LocalGate Q V → LocalGate Q (U ;; V)
  | prim (U : Gate) (hev : ∀ R ψ, evalR R U ψ = R (evalG U ψ)) (hn : nRound U = 1)
      (hloc : ∀ b0 φ, InCube Q b0 φ → InCube Q b0 (evalG U φ)) : LocalGate Q U

/-- **Errors add, with an additive part.** If `R` has error at most `ε‖φ‖ + δ` on states
in the cube and keeps the cube, the rounded run is within
`((1 + ε)^g - 1) · ‖ψ‖ + g · (1 + ε)^g · δ` of the exact one, and stays in the cube. -/
theorem evalR_dist_local {Q : Finset ℕ} {b0 : ModelBasis} {R : State → State} {ε δ : ℝ}
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hR : ∀ φ, InCube Q b0 φ → ‖R φ - φ‖ ≤ ε * ‖φ‖ + δ)
    (hRc : ∀ φ, InCube Q b0 φ → InCube Q b0 (R φ))
    {U : Gate} (hU : LocalGate Q U) :
    ∀ ψ, InCube Q b0 ψ →
      InCube Q b0 (evalR R U ψ) ∧
      ‖evalR R U ψ - evalG U ψ‖
        ≤ ((1 + ε) ^ nRound U - 1) * ‖ψ‖ + nRound U * (1 + ε) ^ nRound U * δ := by
  induction hU with
  | id => intro ψ h; exact ⟨h, by simp [evalR, evalG, nRound]⟩
  | prim U hev hn hloc =>
      intro ψ h
      rw [hev, hn]
      refine ⟨hRc _ (hloc b0 ψ h), ?_⟩
      have := hR _ (hloc b0 ψ h)
      rw [LinearIsometryEquiv.norm_map] at this
      push_cast
      nlinarith
  | @seq U V _ _ ihU ihV =>
      intro ψ h
      obtain ⟨hcU, hU⟩ := ihU ψ h
      set φ := evalR R U ψ
      set φ0 := evalG U ψ
      obtain ⟨hcV, hV⟩ := ihV φ hcU
      refine ⟨hcV, ?_⟩
      set gU := nRound U
      set gV := nRound V
      set aU := (1 + ε) ^ gU
      set aV := (1 + ε) ^ gV
      have haU : 1 ≤ aU := one_le_pow₀ (by linarith : (1 : ℝ) ≤ 1 + ε)
      have haV : 1 ≤ aV := one_le_pow₀ (by linarith : (1 : ℝ) ≤ 1 + ε)
      have hφ : ‖φ‖ ≤ aU * ‖ψ‖ + gU * aU * δ := by
        have h1 : ‖φ‖ ≤ ‖φ0‖ + ‖φ - φ0‖ := by
          calc ‖φ‖ = ‖φ0 + (φ - φ0)‖ := by congr 1; abel
            _ ≤ _ := norm_add_le _ _
        rw [show ‖φ0‖ = ‖ψ‖ from LinearIsometryEquiv.norm_map _ _] at h1
        nlinarith
      have hiso : ‖evalG V φ - evalG V φ0‖ = ‖φ - φ0‖ := by
        rw [← map_sub, LinearIsometryEquiv.norm_map]
      have hstep : evalR R (U ;; V) ψ - evalG (U ;; V) ψ
          = (evalR R V φ - evalG V φ) + (evalG V φ - evalG V φ0) := by
        show evalR R V φ - evalG V φ0 = _
        abel
      have hnseq : nRound (U ;; V) = gU + gV := rfl
      rw [hstep, hnseq, pow_add]
      have hgU : (0 : ℝ) ≤ gU := Nat.cast_nonneg _
      have hgV : (0 : ℝ) ≤ gV := Nat.cast_nonneg _
      have hψ0 := norm_nonneg ψ
      calc ‖(evalR R V φ - evalG V φ) + (evalG V φ - evalG V φ0)‖
          ≤ ‖evalR R V φ - evalG V φ‖ + ‖evalG V φ - evalG V φ0‖ := norm_add_le _ _
        _ ≤ ((aV - 1) * ‖φ‖ + gV * aV * δ) + ((aU - 1) * ‖ψ‖ + gU * aU * δ) := by
            rw [hiso]
            exact add_le_add hV hU
        _ ≤ ((aV - 1) * (aU * ‖ψ‖ + gU * aU * δ) + gV * aV * δ)
              + ((aU - 1) * ‖ψ‖ + gU * aU * δ) := by
            have := mul_le_mul_of_nonneg_left hφ (by linarith : 0 ≤ aV - 1)
            linarith
        _ ≤ (aU * aV - 1) * ‖ψ‖ + ((gU + gV : ℕ) : ℝ) * (aU * aV) * δ := by
            push_cast
            have e1 : gV * aV * δ ≤ gV * (aU * aV) * δ := by
              have := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by linarith : (0 : ℝ) ≤ aV) haU)
                (mul_nonneg hgV hδ)
              nlinarith
            nlinarith [mul_nonneg (mul_nonneg hgU hδ) (by linarith : (0 : ℝ) ≤ aU)]

/-! ## The ideal circuit stays in its cube -/

/-- The qubits of the exponent and data registers. -/
noncomputable def shorQubits (x y : ExtReg) : Finset ℕ :=
  (x.active.qubits ++ y.active.qubits).toFinset

theorem shorQubits_card_le (x y : ExtReg) :
    (shorQubits x y).card ≤ regSize x.active + regSize y.active := by
  unfold shorQubits
  refine (List.toFinset_card_le _).trans ?_
  simp [regSize, Reg.width]

theorem localGate_H (Q : Finset ℕ) (q : ℕ) (hq : q ∈ Q) : LocalGate Q (Gate.H q) :=
  LocalGate.prim _ (fun _ _ => rfl) rfl fun _ _ h =>
    (localIn_blockLift (qubitReg q) hadamardMatrix hadamardMatrix_unitary
      (by simp [qubitReg, Reg.singleton, hq])).map h

theorem localGate_X (Q : Finset ℕ) (q : ℕ) (hq : q ∈ Q) : LocalGate Q (Gate.X q) :=
  LocalGate.prim _ (fun _ _ => rfl) rfl fun _ _ h =>
    (localIn_permLift (xPerm q) fun β q' hq' => by
      show xBasis q β q' = β q'
      rw [xBasis_eq, Function.update_of_ne]
      rintro rfl
      exact hq' hq).map h

theorem localGate_mul (Q : Finset ℕ) (c N : ℕ) (data : Reg) (ctrl : ℕ)
    (hd : ∀ q ∈ data.qubits, q ∈ Q) : LocalGate Q (Gate.idealCtrlModMul c N data ctrl) :=
  LocalGate.prim _ (fun _ _ => rfl) rfl fun _ _ h =>
    (localIn_permLift (idealCtrlModMulPerm c N data ctrl) fun β q hq => by
      show idealCtrlModMulBasis c N data ctrl β q = β q
      unfold idealCtrlModMulBasis
      split_ifs
      all_goals first
        | rfl
        | exact mWriteNat_agree_off data _ β q fun hm => hq (hd q hm)).map h

theorem localGate_IQFT (Q : Finset ℕ) (x : ExtReg) (hx : ∀ q ∈ x.active.qubits, q ∈ Q) :
    LocalGate Q (IQFT x) :=
  LocalGate.prim _ (fun _ _ => rfl) rfl fun _ _ h =>
    (localIn_blockLift x.active (qftMatrix x.width) (qftMatrix_unitary x.width) hx).symm_map h

theorem localGate_foldl_H (Q : Finset ℕ) :
    ∀ (l : List ℕ) (acc : Gate), LocalGate Q acc → (∀ q ∈ l, q ∈ Q) →
      LocalGate Q (l.foldl (fun acc q => Gate.H q ;; acc) acc)
  | [], _, h, _ => h
  | q :: l, acc, h, hl => by
      rw [List.foldl_cons]
      exact localGate_foldl_H Q l _ (LocalGate.seq (localGate_H Q q (hl q (by simp))) h)
        fun q' hq' => hl q' (by simp [hq'])

theorem localGate_modExpIdealSteps (Q : Finset ℕ) (a N : ℕ) (data : Reg)
    (hd : ∀ q ∈ data.qubits, q ∈ Q) :
    ∀ (e : ℕ) (l : List ℕ), LocalGate Q (modExpIdealSteps qs a N data e l)
  | _, [] => LocalGate.id
  | e, _ :: l => LocalGate.seq (localGate_mul Q _ _ _ _ hd)
      (localGate_modExpIdealSteps Q a N data hd (e + 1) l)

theorem localGate_orderFindingIdeal (a N : ℕ) (x y : ExtReg) :
    LocalGate (shorQubits x y) (orderFindingIdeal qs a N x y) := by
  have hx : ∀ q ∈ x.active.qubits, q ∈ shorQubits x y := fun q hq => by
    simp [shorQubits, hq]
  have hy : ∀ q ∈ y.active.qubits, q ∈ shorQubits x y := fun q hq => by
    simp [shorQubits, hq]
  refine LocalGate.seq ?_ (LocalGate.seq ?_ (LocalGate.seq ?_ ?_))
  · exact localGate_foldl_H _ _ _ LocalGate.id hx
  · unfold initY1
    split
    · exact LocalGate.id
    · rename_i q l hql
      exact localGate_X _ q (hy q (by rw [hql]; simp))
  · exact localGate_modExpIdealSteps _ a N y.active hy 0 _
  · exact localGate_IQFT _ x hx

/-! ## Shor with a bounded exponent -/

/-- **Shor with `b` mantissa bits and exponent floor `E`.** With `g = 2m + 2` and
`L = log(log₂ N + 1)`, if `2g · 4 · 2^-b ≤ κ/(12L)` and
`2g · 2 · 2^-E · √(2^(m+n)) ≤ κ/(12L)`, the success probability is at least `κ/(2L)`. -/
theorem underflow_orderFindingIdeal_success_ge_half (b E : ℕ)
    (T : ℕ → ℕ) (hT : ContinuedFractionSearchComplete T) (inst : ShorOrderFindingInstance)
    (x y : ExtReg) (b0 : ModelBasis)
    (hm : regSize x.active = Nat.log2 (2 * inst.N ^ 2))
    (hn : regSize y.active = Nat.log2 (2 * inst.N))
    (hinput : IdealOrderFindingInput qs x y b0)
    (hbits : 2 * ((2 * regSize x.active + 2 : ℕ) : ℝ) * (4 / 2 ^ b)
      ≤ κ / (12 * Real.log ((Nat.log2 inst.N : ℝ) + 1)))
    (hexp : 2 * ((2 * regSize x.active + 2 : ℕ) : ℝ)
        * (2 / 2 ^ E * Real.sqrt (2 ^ (regSize x.active + regSize y.active)))
      ≤ κ / (12 * Real.log ((Nat.log2 inst.N : ℝ) + 1))) :
    probability_of_success (qs := qs) (evalR (roundE b E)) T
        (fun d => decide ((inst.a ^ d) % inst.N = 1)) x.active
        (ord inst.a inst.N inst.coprime) (ASize x.active)
        (orderFindingIdeal qs inst.a inst.N x y) (ket b0)
      ≥ κ / (2 * Real.log ((Nat.log2 inst.N : ℝ) + 1)) := by
  obtain ⟨hL, hκL⟩ := kappa_div_log_le inst
  set L := Real.log ((Nat.log2 inst.N : ℝ) + 1)
  set Q := shorQubits x y
  set C := orderFindingIdeal qs inst.a inst.N x y
  set ε : ℝ := 4 / 2 ^ b
  set δ : ℝ := 2 / 2 ^ E * Real.sqrt (2 ^ Q.card)
  set G : ℕ := 2 * regSize x.active + 2
  set g := nRound C
  have hκ : 0 < κ := by unfold κ; positivity
  have hε : 0 ≤ ε := by positivity
  have hδ : 0 ≤ δ := by positivity
  have hgG : g ≤ G := nRound_orderFindingIdeal_le inst.a inst.N x y
  have hgGr : (g : ℝ) ≤ G := by exact_mod_cast hgG
  have ht : κ / (12 * L) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    have := (div_le_iff₀ hL).mp hκL
    linarith
  -- the error bound of the run
  obtain ⟨_, hdist⟩ := evalR_dist_local (b0 := b0) hε hδ
    (fun φ h => roundE_err b E h) (fun φ h => h.mono (roundE_support b E φ))
    (localGate_orderFindingIdeal inst.a inst.N x y) (ket b0) (inCube_ket _ _)
  rw [norm_ket, mul_one] at hdist
  -- bound the two parts
  have hGε : (G : ℝ) * ε ≤ 1 / 2 := by
    have : 2 * (G : ℝ) * ε ≤ 1 / 4 := hbits.trans ht
    linarith
  have hgε : (g : ℝ) * ε ≤ 1 / 2 := le_trans (mul_le_mul_of_nonneg_right hgGr hε) hGε
  have hA : (1 + ε) ^ g - 1 ≤ 2 * G * ε := by
    have := one_add_pow_sub_one_le hε g hgε
    nlinarith
  have hpow : (1 + ε) ^ g ≤ 2 := by
    have := one_add_pow_sub_one_le hε g hgε
    nlinarith
  have hδQ : δ ≤ 2 / 2 ^ E * Real.sqrt (2 ^ (regSize x.active + regSize y.active)) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.sqrt_le_sqrt
    exact pow_le_pow_right₀ (by norm_num) (shorQubits_card_le x y)
  have hB : (g : ℝ) * (1 + ε) ^ g * δ ≤ κ / (12 * L) := by
    calc (g : ℝ) * (1 + ε) ^ g * δ ≤ G * 2 * δ := by
          have h0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
          have := mul_le_mul hgGr hpow (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right this hδ
      _ ≤ 2 * G * (2 / 2 ^ E * Real.sqrt (2 ^ (regSize x.active + regSize y.active))) := by
          nlinarith [Nat.cast_nonneg (α := ℝ) G]
      _ ≤ κ / (12 * L) := hexp
  set D := ((1 + ε) ^ g - 1) + g * (1 + ε) ^ g * δ
  have hD0 : 0 ≤ D := by
    have := one_le_pow₀ (n := g) (by linarith : (1 : ℝ) ≤ 1 + ε)
    have : 0 ≤ (g : ℝ) * (1 + ε) ^ g * δ := by positivity
    simp only [D]
    linarith
  have hD : D ≤ κ / (6 * L) := by
    have h2 : 2 * (G : ℝ) * ε ≤ κ / (12 * L) := by simpa [G, ε] using hbits
    have : κ / (12 * L) + κ / (12 * L) = κ / (6 * L) := by field_simp; ring
    simp only [D]
    linarith
  have hD1 : D ≤ 1 := by
    have e : κ / (6 * L) = 2 * (κ / (12 * L)) := by field_simp; ring
    linarith
  -- transfer to the success probability
  have hideal := Shor_correct (qs := qs) T hT inst x y b0 hm hn hinput
  unfold ShorCorrect at hideal
  have hexact : ‖evalG C (ket b0)‖ = 1 := by rw [LinearIsometryEquiv.norm_map, norm_ket]
  have hround : ‖evalR (roundE b E) C (ket b0)‖ ≤ 1 + D := by
    have : ‖evalR (roundE b E) C (ket b0)‖ ≤ ‖evalG C (ket b0)‖
        + ‖evalR (roundE b E) C (ket b0) - evalG C (ket b0)‖ := by
      calc _ = ‖evalG C (ket b0) + (evalR (roundE b E) C (ket b0) - evalG C (ket b0))‖ := by
            congr 1; abel
        _ ≤ _ := norm_add_le _ _
    linarith
  have hsub := probability_of_success_sub_le T (fun d => decide ((inst.a ^ d) % inst.N = 1))
    x.active (ord inst.a inst.N inst.coprime) (ASize x.active) C C (evalR (roundE b E))
    (fun U ψ => evalG U ψ) (ket b0)
  have hfac : (‖evalR (roundE b E) C (ket b0)‖ + ‖evalG C (ket b0)‖)
      * ‖evalR (roundE b E) C (ket b0) - evalG C (ket b0)‖ ≤ (2 + D) * D := by
    rw [hexact]
    exact mul_le_mul (by linarith) hdist (norm_nonneg _) (by linarith)
  have hle := (abs_le.mp (hsub.trans hfac)).1
  have hid : probability_of_success (qs := qs) (fun U ψ => evalG U ψ) T
      (fun d => decide ((inst.a ^ d) % inst.N = 1)) x.active
      (ord inst.a inst.N inst.coprime) (ASize x.active) C (ket b0) ≥ κ / L := hideal
  have hloss : (2 + D) * D ≤ κ / (2 * L) := by
    have h3 : (2 + D) * D ≤ 3 * D := by nlinarith
    have : 3 * (κ / (6 * L)) = κ / (2 * L) := by field_simp; ring
    linarith
  have hhalf : κ / L - κ / (2 * L) = κ / (2 * L) := by field_simp; ring
  have h1 := neg_le_sub_iff_le_add.mp hle
  have h2 : κ / L ≤ probability_of_success (qs := qs) (evalR (roundE b E)) T
      (fun d => decide ((inst.a ^ d) % inst.N = 1)) x.active
      (ord inst.a inst.N inst.coprime) (ASize x.active) C (ket b0) + (2 + D) * D :=
    le_trans hid h1
  linarith

#print axioms underflow_orderFindingIdeal_success_ge_half

end Precision
end Model
end Shor
