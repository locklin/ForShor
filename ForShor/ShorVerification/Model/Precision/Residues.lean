import ForShor.ShorVerification.Model.Precision.Decay

/-!
# Which residues the data register can hold

`Decay.lean` proves the decay of the semiclassical circuit from a per-round hypothesis,
`RoundDisjoint`. This file discharges that hypothesis. The work is bookkeeping: track which
residues the data register can hold, and track it **separately for each value of the control
qubit**, because that is what the round's second Hadamard needs.

## The two invariants

* `DataIn S φ`: every basis state in the support of `φ` reads a value in `S` on the data
  register.
* `SliceIn S₀ S₁ φ`: the same, but split by the control qubit. Basis states with the control
  at zero read a value in `S₀`, and those with it at one read a value in `S₁`.

`sliceIn_qDisjoint` is the bridge: when `S₀` and `S₁` are disjoint, a `SliceIn` state is
`QDisjoint` in the control, which is exactly what `Halving.ampAbs_hadamard_of_qDisjoint`
consumes.

## One round

Starting from `DataIn S`, the round moves through these shapes:

1. the first Hadamard duplicates across the control and leaves the data alone, giving
   `SliceIn S S`;
2. the controlled multiplication leaves the `c = 0` slice alone and multiplies the `c = 1`
   slice, giving `SliceIn S (mult · S)`;
3. the feed-forward phase and the roundings only shrink the support, so they preserve it;
4. so the second Hadamard sees `SliceIn S (mult · S)`, and `RoundDisjoint` follows from the
   disjointness of `S` and `mult · S`;
5. that Hadamard then gives `DataIn (S ∪ mult · S)`, and the measurement, the reset and the
   last rounding preserve it, which is the invariant the next round starts from.

Step 2 needs the multiplication's guard to hold, so `S` must consist of residues below `N`.

## What is left after this file

Only the arithmetic of the concrete sets. `dataIn_readoutRounds` and
`roundDisjoint_of_dataIn` take the family `S` and its disjointness as given;
`Orbit.pow_mod_ne_of_msb` is what supplies the disjointness for ForShor's own multiplier
order, and identifying `S j` with `{a^(k · 2^(m-j)) mod N : k < 2^j}` is an induction on the
exponent sets that this file does not do.
-/

namespace Shor
namespace Model
namespace Precision

open Classical

section Bookkeeping

variable (data : Reg) (c : ℕ)

/-- Every basis state in the support reads a value in `S` on the data register. -/
def DataIn (S : Finset ℕ) (φ : State) : Prop := ∀ β ∈ φ.support, mToNat data β ∈ S

/-- The same, split by the control qubit. -/
def SliceIn (S₀ S₁ : Finset ℕ) (φ : State) : Prop :=
  ∀ β ∈ φ.support, (β c = false → mToNat data β ∈ S₀) ∧ (β c = true → mToNat data β ∈ S₁)

variable {data c}

theorem DataIn.mono_support {S : Finset ℕ} {φ ψ : State} (h : DataIn data S φ)
    (hs : ψ.support ⊆ φ.support) : DataIn data S ψ := fun β hβ => h β (hs hβ)

theorem SliceIn.mono_support {S₀ S₁ : Finset ℕ} {φ ψ : State} (h : SliceIn data c S₀ S₁ φ)
    (hs : ψ.support ⊆ φ.support) : SliceIn data c S₀ S₁ ψ := fun β hβ => h β (hs hβ)

/-- `DataIn S` is `SliceIn S S`. -/
theorem DataIn.sliceIn {S : Finset ℕ} {φ : State} (h : DataIn data S φ) :
    SliceIn data c S S φ := fun β hβ => ⟨fun _ => h β hβ, fun _ => h β hβ⟩

/-- Updating the control does not change the data register. -/
theorem mToNat_update_of_notMem (hc : c ∉ data.qubits) (β : ModelBasis) (v : Bool) :
    mToNat data (Function.update β c v) = mToNat data β := by
  refine mToNat_congr fun q hq => ?_
  have hne : q ≠ c := fun h => hc (h ▸ hq)
  exact Function.update_of_ne hne _ _

/-- **The bridge to the halving.** Disjoint slices make the control `QDisjoint`. -/
theorem sliceIn_qDisjoint (hc : c ∉ data.qubits) {S₀ S₁ : Finset ℕ}
    (hdisj : _root_.Disjoint S₀ S₁) {φ : State} (h : SliceIn data c S₀ S₁ φ) :
    QDisjoint c φ := by
  intro γ
  by_contra hcon
  push Not at hcon
  obtain ⟨h0, h1⟩ := hcon
  have hm0 := (h _ (Finsupp.mem_support_iff.mpr h0)).1 (by rw [Function.update_self])
  have hm1 := (h _ (Finsupp.mem_support_iff.mpr h1)).2 (by rw [Function.update_self])
  rw [mToNat_update_of_notMem hc] at hm0 hm1
  exact (Finset.disjoint_left.mp hdisj hm0) hm1

/-! ## The Hadamard steps -/

/-- A Hadamard on the control leaves the data register alone. -/
theorem dataIn_hadamard (hc : c ∉ data.qubits) {S : Finset ℕ} {φ : State}
    (h : DataIn data S φ) : DataIn data S (evalG (Gate.H c) φ) := by
  intro β hβ
  rw [Finsupp.mem_support_iff, hadamard_apply c φ β] at hβ
  have hne : φ (Function.update β c false) ≠ 0 ∨ φ (Function.update β c true) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    rw [hcon.1, hcon.2] at hβ
    simp at hβ
  rcases hne with hv | hv
  · have := h _ (Finsupp.mem_support_iff.mpr hv)
    rwa [mToNat_update_of_notMem hc] at this
  · have := h _ (Finsupp.mem_support_iff.mpr hv)
    rwa [mToNat_update_of_notMem hc] at this

/-- The second Hadamard turns disjoint slices into a single data set. -/
theorem dataIn_hadamard_of_sliceIn (hc : c ∉ data.qubits) {S₀ S₁ : Finset ℕ} {φ : State}
    (h : SliceIn data c S₀ S₁ φ) : DataIn data (S₀ ∪ S₁) (evalG (Gate.H c) φ) := by
  intro β hβ
  rw [Finsupp.mem_support_iff, hadamard_apply c φ β] at hβ
  have hne : φ (Function.update β c false) ≠ 0 ∨ φ (Function.update β c true) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    rw [hcon.1, hcon.2] at hβ
    simp at hβ
  rcases hne with hv | hv
  · have hm := (h _ (Finsupp.mem_support_iff.mpr hv)).1 (by rw [Function.update_self])
    rw [mToNat_update_of_notMem hc] at hm
    exact Finset.mem_union_left _ hm
  · have hm := (h _ (Finsupp.mem_support_iff.mpr hv)).2 (by rw [Function.update_self])
    rw [mToNat_update_of_notMem hc] at hm
    exact Finset.mem_union_right _ hm

/-! ## The controlled multiplication -/

/-- **The controlled multiplication splits the slices.** The `c = 0` slice keeps `S`, the
`c = 1` slice holds its image under the multiplier. -/
theorem sliceIn_idealCtrlModMul (hc : c ∉ data.qubits) {mult N : ℕ} (hN : 1 < N)
    (hNd : N ≤ ASize data) (hcop : Nat.Coprime mult N) {S : Finset ℕ}
    (hSN : ∀ v ∈ S, v < N) {φ : State} (h : DataIn data S φ) :
    SliceIn data c S (S.image (fun v => mult * v % N))
      (evalG (Gate.idealCtrlModMul mult N data c) φ) := by
  intro β hβ
  rw [show evalG (Gate.idealCtrlModMul mult N data c) φ
    = Model.permLift (idealCtrlModMulPerm mult N data c) φ from rfl] at hβ
  rw [Finsupp.mem_support_iff, permLift_apply] at hβ
  set α := (idealCtrlModMulPerm mult N data c).symm β with hα
  have hmem : α ∈ φ.support := Finsupp.mem_support_iff.mpr hβ
  have hd : mToNat data α ∈ S := h α hmem
  have hperm : idealCtrlModMulPerm mult N data c α = β := by
    rw [hα]
    exact Equiv.apply_symm_apply _ _
  have hβeq : β = idealCtrlModMulBasis mult N data c α := by
    rw [← hperm]
    exact idealCtrlModMulPerm_apply mult N data c α
  have hguard : IdealGuard mult N data c α :=
    ⟨hN, hNd, hcop, hc, hSN _ hd⟩
  have hval : β = mWriteNat data
      (if α c then mult * mToNat data α % N else mToNat data α) α := by
    rw [hβeq, idealCtrlModMulBasis, ite_eq_left hguard]
  have hlt : (if α c then mult * mToNat data α % N else mToNat data α) < ASize data := by
    split_ifs
    · exact lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hNd
    · exact lt_of_lt_of_le (hSN _ hd) hNd
  have hc_eq : β c = α c := by
    rw [hval]
    exact mWriteNat_agree_off data _ α c hc
  have hdata : mToNat data β = if α c then mult * mToNat data α % N else mToNat data α := by
    rw [hval]
    exact mToNat_mWriteNat _ hlt
  refine ⟨fun h0 => ?_, fun h1 => ?_⟩
  · rw [hc_eq] at h0
    rw [hdata, ite_eq_right (by rw [h0]; exact Bool.false_ne_true)]
    exact hd
  · rw [hc_eq] at h1
    rw [hdata, ite_eq_left h1]
    exact Finset.mem_image_of_mem _ hd

/-! ## The measurement and reset -/

/-- The reset leaves the data register alone. -/
theorem dataIn_measureResetBranch (hc : c ∉ data.qubits) {S : Finset ℕ} (o : Bool)
    {φ : State} (h : DataIn data S φ) :
    DataIn data S (measureResetBranch (qs := qs) c o φ) := by
  unfold measureResetBranch
  split_ifs
  · intro β hβ
    rw [show (qs.eval (Gate.X c) (MeasureClass.measProj (qs := qs) (qubitReg c) 1 φ))
      = Model.permLift (xPerm c) (Model.measFilter (qubitReg c) 1 φ) from rfl] at hβ
    rw [Finsupp.mem_support_iff, permLift_apply] at hβ
    have hmem : (xPerm c).symm β ∈ (Model.measFilter (qubitReg c) 1 φ).support :=
      Finsupp.mem_support_iff.mpr hβ
    have hd := h _ (measFilter_support _ _ _ hmem)
    have hxb : (xPerm c).symm β = Function.update β c (!β c) := by
      show xBasis c β = _
      rw [xBasis_eq]
    rw [hxb, mToNat_update_of_notMem hc] at hd
    exact hd
  · intro β hβ
    exact h β (measFilter_support _ _ _ hβ)

end Bookkeeping

/-! ## The round, assembled -/

/-- The side conditions on the rounding map and on the circuit's registers. -/
structure DataOK (R : State → State) (data : Reg) (c : ℕ) (N : ℕ) : Prop where
  rsupp : ∀ φ : State, (R φ).support ⊆ φ.support
  hc : c ∉ data.qubits
  hN : 1 < N
  hNd : N ≤ ASize data

/-- **One round of the data bookkeeping.** From `DataIn S` before the round, the state the
second Hadamard acts on is `SliceIn S (mult · S)`, and the round ends in
`DataIn (S ∪ mult · S)`. -/
theorem sliceIn_roundPre {R : State → State} {data : Reg} {c N : ℕ}
    (hOK : DataOK R data c N) (mult : ℕ → ℕ) (j : ℕ) (hcop : Nat.Coprime (mult j) N)
    {S : Finset ℕ} (hSN : ∀ v ∈ S, v < N) (rec : Record) {φ : State} (h : DataIn data S φ) :
    SliceIn data c S (S.image (fun v => mult j * v % N))
      (roundPre R c (fun i => Gate.idealCtrlModMul (mult i) N data c) j rec φ) := by
  have h1 : DataIn data S (evalR R (Gate.H c) φ) :=
    (dataIn_hadamard hOK.hc h).mono_support (hOK.rsupp _)
  have h2 := sliceIn_idealCtrlModMul hOK.hc hOK.hN hOK.hNd hcop hSN h1
  have h3 : SliceIn data c S (S.image (fun v => mult j * v % N))
      (evalR R (Gate.idealCtrlModMul (mult j) N data c) (evalR R (Gate.H c) φ)) :=
    h2.mono_support (hOK.rsupp _)
  refine (h3.mono_support ?_).mono_support (hOK.rsupp _)
  show (Model.diagLift (lowPhaseDiag c (ffAngle j rec)) (lowPhaseDiag_norm _ _) _).support ⊆ _
  intro β hβ
  rw [Finsupp.mem_support_iff, diagLift_apply] at hβ
  exact Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hβ)

/-! ## The induction, and the discharge -/

/-- The circuit this file is about: round `j` multiplies by `mult j`. -/
noncomputable def modMulRounds (mult : ℕ → ℕ) (N : ℕ) (data : Reg) (c : ℕ) : ℕ → Gate :=
  fun i => Gate.idealCtrlModMul (mult i) N data c

/-- **The data invariant through the whole run.** -/
theorem dataIn_readoutRounds {R : State → State} {data : Reg} {c N : ℕ}
    (hOK : DataOK R data c N) (mult : ℕ → ℕ) (hcop : ∀ j, Nat.Coprime (mult j) N)
    (S : ℕ → Finset ℕ) (hSN : ∀ j, ∀ v ∈ S j, v < N)
    (ψ0 : MState qs) (hinit : ∀ rec, DataIn data (S 0) (ψ0 rec)) :
    ∀ (t : ℕ), (∀ j < t, S (j + 1) = S j ∪ (S j).image (fun v => mult j * v % N)) →
      ∀ rec : Record,
      DataIn data (S t) (evalMR R (readoutRounds (modMulRounds mult N data c) c t) ψ0 rec)
  | 0, _, rec => by
      show DataIn data (S 0) (evalR R Gate.id (ψ0 rec))
      exact hinit rec
  | t + 1, hSsucc, rec => by
      have hIH := dataIn_readoutRounds hOK mult hcop S hSN ψ0 hinit t
        (fun j hj => hSsucc j (by omega))
      by_cases hrec : rec = []
      · subst hrec
        rw [evalMR_readoutRounds_nil]
        intro β hβ
        simp at hβ
      · rw [evalMR_readoutRounds_succ R c _ t ψ0 rec hrec, hSsucc t (by omega)]
        have h1 := sliceIn_roundPre hOK mult t (hcop t) (hSN t) rec.dropLast
          (hIH rec.dropLast)
        have h2 := dataIn_hadamard_of_sliceIn hOK.hc h1
        have h3 : DataIn data (S t ∪ (S t).image (fun v => mult t * v % N))
            (evalR R (Gate.H c)
              (roundPre R c (modMulRounds mult N data c) t rec.dropLast
                (evalMR R (readoutRounds (modMulRounds mult N data c) c t) ψ0 rec.dropLast))) :=
          h2.mono_support (hOK.rsupp _)
        exact (dataIn_measureResetBranch hOK.hc _ h3).mono_support (hOK.rsupp _)

/-- **`RoundDisjoint` discharged.** With the data sets tracked and each one disjoint from its
image under the round's multiplier, the hypothesis of `Decay.ampAbs_readoutRounds` holds. -/
theorem roundDisjoint_of_dataIn {R : State → State} {data : Reg} {c N : ℕ}
    (hOK : DataOK R data c N) (mult : ℕ → ℕ) (hcop : ∀ j, Nat.Coprime (mult j) N)
    (S : ℕ → Finset ℕ) (hSN : ∀ j, ∀ v ∈ S j, v < N)
    (ψ0 : MState qs) (hinit : ∀ rec, DataIn data (S 0) (ψ0 rec)) (t : ℕ)
    (hSsucc : ∀ j < t, S (j + 1) = S j ∪ (S j).image (fun v => mult j * v % N))
    (hdisj : ∀ j < t, _root_.Disjoint (S j) ((S j).image (fun v => mult j * v % N))) :
    RoundDisjoint R c (modMulRounds mult N data c) ψ0 t := by
  intro j hj rec
  refine sliceIn_qDisjoint hOK.hc (hdisj j hj) ?_
  exact sliceIn_roundPre hOK mult j (hcop j) (hSN j) rec
    (dataIn_readoutRounds hOK mult hcop S hSN ψ0 hinit j
      (fun i hi => hSsucc i (by omega)) rec)

/-- The side conditions of `Decay.RoundOK` hold for truncation and these multipliers. -/
theorem roundOK_roundState (b : ℕ) (mult : ℕ → ℕ) (N : ℕ) (data : Reg) (c : ℕ) :
    RoundOK (Precision.roundState b) (modMulRounds mult N data c) where
  ramp := fun _ _ h => h.roundState b
  rfresh := fun _ _ h => h.roundState b
  uamp := fun j M φ h => by
    show AmpAbs M (Precision.roundState b
      (evalG (Gate.idealCtrlModMul (mult j) N data c) φ))
    exact (h.permLift _).roundState b

/-- **Part L, with no hypothesis about the state left.** Under truncation to `b` bits, every
branch of the rounded semiclassical run is exactly zero once the amplitude bound has halved
past one grid step, given only the arithmetic disjointness of the data sets. -/
theorem truncated_modMulRounds_eq_zero {b : ℕ} {data : Reg} {c N : ℕ}
    (hOK : DataOK (Precision.roundState b) data c N) (mult : ℕ → ℕ)
    (hcop : ∀ j, Nat.Coprime (mult j) N) (S : ℕ → Finset ℕ) (hSN : ∀ j, ∀ v ∈ S j, v < N)
    {M : ℝ} (hM0 : 0 ≤ M) (t : ℕ) (ψ0 : MState qs)
    (hamp : ∀ rec, AmpAbs M (ψ0 rec)) (hfr : ∀ rec, Fresh c (ψ0 rec))
    (hinit : ∀ rec, DataIn data (S 0) (ψ0 rec))
    (hSsucc : ∀ j < t, S (j + 1) = S j ∪ (S j).image (fun v => mult j * v % N))
    (hdisj : ∀ j < t, _root_.Disjoint (S j) ((S j).image (fun v => mult j * v % N)))
    (hlt : M / 2 ^ t < 1 / 2 ^ b) (rec : Record) :
    Precision.roundState b (evalMR (Precision.roundState b)
      (readoutRounds (modMulRounds mult N data c) c t) ψ0 rec) = 0 :=
  truncated_readoutRounds_eq_zero b (roundOK_roundState b mult N data c) c hM0 t ψ0 hamp hfr
    (roundDisjoint_of_dataIn hOK mult hcop S hSN ψ0 hinit t hSsucc hdisj) hlt rec

#print axioms dataIn_readoutRounds
#print axioms truncated_modMulRounds_eq_zero

/-! ## The concrete sets of ForShor's circuit

ForShor's readout multiplies by `a^(2^(m-1-j))` at round `j`, so after `j` rounds the
accumulated exponents are the multiples of `2^(m-j)` below `2^m`. -/

/-- The residues the data register can hold after `j` rounds of the real circuit. -/
noncomputable def expSet (a N m j : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ j)).image (fun k => a ^ (k * 2 ^ (m - j)) % N)

/-- The multiplier of round `j`. -/
def expMult (a N m : ℕ) : ℕ → ℕ := fun j => a ^ 2 ^ (m - 1 - j) % N

theorem expSet_lt {a N m j : ℕ} (hN : 0 < N) : ∀ v ∈ expSet a N m j, v < N := by
  intro v hv
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hv
  exact Nat.mod_lt _ hN

theorem pow_mul_mod (a N e f : ℕ) : (a ^ f % N) * (a ^ e % N) % N = a ^ (e + f) % N := by
  rw [Nat.mod_mul_mod, Nat.mul_mod_mod, pow_add, mul_comm]

/-- **The recursion.** Round `j` splits the even and the odd multiples. -/
theorem expSet_succ (a N m : ℕ) {j : ℕ} (hj : j < m) :
    expSet a N m (j + 1)
      = expSet a N m j ∪ (expSet a N m j).image (fun v => expMult a N m j * v % N) := by
  have hpow : 2 ^ (m - j) = 2 * 2 ^ (m - 1 - j) := two_pow_succ_sub m j hj
  have hmj : m - (j + 1) = m - 1 - j := by omega
  ext v
  simp only [expSet, expMult, Finset.mem_union, Finset.mem_image, Finset.mem_range, hmj]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rcases Nat.even_or_odd k with ⟨k', rfl⟩ | ⟨k', rfl⟩
    · refine Or.inl ⟨k', by omega, ?_⟩
      congr 1
      rw [hpow]
      ring
    · refine Or.inr ⟨a ^ (k' * 2 ^ (m - j)) % N, ⟨k', by omega, rfl⟩, ?_⟩
      rw [pow_mul_mod]
      congr 1
      rw [hpow]
      ring
  · rintro (⟨k', hk', rfl⟩ | ⟨w, ⟨k', hk', rfl⟩, rfl⟩)
    · refine ⟨2 * k', by omega, ?_⟩
      congr 1
      rw [hpow]
      ring
    · refine ⟨2 * k' + 1, by omega, ?_⟩
      rw [pow_mul_mod]
      congr 1
      rw [hpow]
      ring

/-- **The disjointness**, from `Orbit.pow_mod_ne_of_msb`. -/
theorem expSet_disjoint (inst : ShorOrderFindingInstance) {m j : ℕ}
    (hodd : Odd (ord inst.a inst.N inst.coprime)) (hj : j < m)
    (hr : 2 ^ (j + 1) ≤ ord inst.a inst.N inst.coprime) :
    _root_.Disjoint (expSet inst.a inst.N m j)
      ((expSet inst.a inst.N m j).image
        (fun v => expMult inst.a inst.N m j * v % inst.N)) := by
  rw [Finset.disjoint_right]
  intro v hv hv'
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨k', hk', rfl⟩ := Finset.mem_image.mp hw
  obtain ⟨k, hk, hkeq⟩ := Finset.mem_image.mp hv'
  rw [expMult, pow_mul_mod] at hkeq
  exact pow_mod_ne_of_msb inst hodd hj (Finset.mem_range.mp hk) (Finset.mem_range.mp hk')
    hr hkeq

theorem coprime_expMult (inst : ShorOrderFindingInstance) (m j : ℕ) :
    Nat.Coprime (expMult inst.a inst.N m j) inst.N := by
  have hcop : Nat.Coprime inst.a inst.N :=
    (Nat.coprime_iff_gcd_eq_one).2 inst.coprime
  have h1 : Nat.Coprime (inst.a ^ 2 ^ (m - 1 - j)) inst.N := Nat.Coprime.pow_left _ hcop
  show Nat.gcd (inst.a ^ 2 ^ (m - 1 - j) % inst.N) inst.N = 1
  rw [← Nat.gcd_rec]
  exact h1.symm

/-- **Part L for ForShor's own circuit.** With an odd order, under truncation to `b` bits
every branch of the rounded semiclassical readout is exactly zero, once the amplitude bound
halves past one grid step and the order is large enough for the first `t` rounds. -/
theorem truncated_semiclassical_eq_zero {b : ℕ} (inst : ShorOrderFindingInstance)
    {data : Reg} {c m : ℕ} (hOK : DataOK (Precision.roundState b) data c inst.N)
    (hodd : Odd (ord inst.a inst.N inst.coprime)) {M : ℝ} (hM0 : 0 ≤ M) (t : ℕ) (htm : t ≤ m)
    (hr : 2 ^ t ≤ ord inst.a inst.N inst.coprime) (ψ0 : MState qs)
    (hamp : ∀ rec, AmpAbs M (ψ0 rec)) (hfr : ∀ rec, Fresh c (ψ0 rec))
    (hinit : ∀ rec, DataIn data (expSet inst.a inst.N m 0) (ψ0 rec))
    (hlt : M / 2 ^ t < 1 / 2 ^ b) (rec : Record) :
    Precision.roundState b (evalMR (Precision.roundState b)
      (readoutRounds (modMulRounds (expMult inst.a inst.N m) inst.N data c) c t) ψ0 rec)
      = 0 := by
  have hN : 0 < inst.N := by have := inst.range; omega
  refine truncated_modMulRounds_eq_zero hOK (expMult inst.a inst.N m)
    (fun j => coprime_expMult inst m j) (expSet inst.a inst.N m)
    (fun _ => expSet_lt hN) hM0 t ψ0 hamp hfr hinit
    (fun j hj => expSet_succ inst.a inst.N m (by omega))
    (fun j hj => expSet_disjoint inst hodd (by omega)
      (le_trans (Nat.pow_le_pow_right (by norm_num) (by omega : j + 1 ≤ t)) hr)) hlt rec

#print axioms expSet_succ
#print axioms truncated_semiclassical_eq_zero

#print axioms sliceIn_qDisjoint
#print axioms sliceIn_roundPre

end Precision
end Model
end Shor
