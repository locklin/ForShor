import ForShor.ShorVerification.Model.Precision.LowLocal
import ForShor.ShorVerification.Model.Precision.Lowered

/-!
# Underflow on the lowered circuit

Part E bounds a rounding whose error has an absolute part, `‖R φ - φ‖ ≤ ε‖φ‖ + δ`, and adds
it up along a high-level `Gate` program. Part D runs the lowered `LowGate` program and
applies the rounding `gateCount M U` times after each primitive, once per elementary gate it
stands for. This file carries the absolute part through that.

## Why the repetitions matter

The multiplicative part needs nothing new: `Lowered.iterate_dist` already handles `w`
roundings in a row. The absolute part does not simply multiply. Each of the `w` roundings
adds its own `δ`, and the earlier ones are then amplified by the later relative errors, so
the bound carries a factor `w` and not `w` in an exponent:

`‖R^[w] φ - φ‖ ≤ ((1 + ε)^w - 1) · ‖φ‖ + w · (1 + ε)^w · δ`

That is `iterate_dist_local`. The program induction then gives the same shape with
`gateCount M U` in place of `w`.

## The predicate

`LocalLowB` is `LocalLow` of `LowLocal.lean` with one more field on its primitives: that
`evalRL` really is `gateCount` roundings after the gate. That equation holds by `rfl` for
every concrete constructor, but `evalRL` is defined by matching on the gate, so it is stuck
for a gate-valued variable and has to be carried. There is one `localLowB_*` instance per
constructor, and `localLowB_adj` for inverses.

## What is left for the bounded-exponent statement

Only the circuit-level input: a qubit set for the lowered Shor program, together with the
number of basis states a state in its cube can occupy. ForShor's `lowerGate_reach_named`
bounds the reach of `Policy.lowerGate` by the high-level gate's `qubitSupport`, so that set
is available from the development rather than something to build here.
-/

namespace Shor
namespace Model
namespace Precision

open Classical

/-! ## Repeated rounding -/

/-- Repeated rounding keeps a state in its cube. -/
theorem iterate_inCube {Q : Finset ℕ} {b0 : ModelBasis} {R : State → State}
    (hRc : ∀ φ, InCube Q b0 φ → InCube Q b0 (R φ)) :
    ∀ (w : ℕ) (φ : State), InCube Q b0 φ → InCube Q b0 (R^[w] φ)
  | 0, φ, h => h
  | w + 1, φ, h => by
      rw [Function.iterate_succ_apply']
      exact hRc _ (iterate_inCube hRc w φ h)

/-- **`w` roundings with an absolute part.** Each rounding adds its own `δ`, and the earlier
ones are amplified by the later relative errors, so the bound carries a factor `w`. -/
theorem iterate_dist_local {Q : Finset ℕ} {b0 : ModelBasis} {R : State → State} {ε δ : ℝ}
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hR : ∀ φ, InCube Q b0 φ → ‖R φ - φ‖ ≤ ε * ‖φ‖ + δ)
    (hRc : ∀ φ, InCube Q b0 φ → InCube Q b0 (R φ)) :
    ∀ (w : ℕ) (φ : State), InCube Q b0 φ →
      ‖R^[w] φ - φ‖ ≤ ((1 + ε) ^ w - 1) * ‖φ‖ + w * (1 + ε) ^ w * δ
  | 0, φ, _ => by simp
  | w + 1, φ, h => by
      have ih := iterate_dist_local hε hδ hR hRc w φ h
      set z := R^[w] φ with hz
      have hzc : InCube Q b0 z := iterate_inCube hRc w φ h
      have ha : (1 : ℝ) ≤ (1 + ε) ^ w := one_le_pow₀ (by linarith)
      have hw0 : (0 : ℝ) ≤ (w : ℝ) := Nat.cast_nonneg _
      have hφ0 := norm_nonneg φ
      have hznorm : ‖z‖ ≤ (1 + ε) ^ w * ‖φ‖ + w * (1 + ε) ^ w * δ := by
        have h1 : ‖z‖ ≤ ‖φ‖ + ‖z - φ‖ := by
          calc ‖z‖ = ‖φ + (z - φ)‖ := by congr 1; abel
            _ ≤ _ := norm_add_le _ _
        nlinarith
      have hmul := mul_le_mul_of_nonneg_left hznorm hε
      have hone : (1 : ℝ) ≤ (1 + ε) ^ w * (1 + ε) := by nlinarith
      have hδa : 0 ≤ ((1 + ε) ^ w * (1 + ε) - 1) * δ := mul_nonneg (by linarith) hδ
      rw [Function.iterate_succ_apply']
      calc ‖R z - φ‖ = ‖(R z - z) + (z - φ)‖ := by congr 1; abel
        _ ≤ ‖R z - z‖ + ‖z - φ‖ := norm_add_le _ _
        _ ≤ (ε * ‖z‖ + δ) + (((1 + ε) ^ w - 1) * ‖φ‖ + w * (1 + ε) ^ w * δ) :=
            add_le_add (hR z hzc) ih
        _ ≤ ((1 + ε) ^ (w + 1) - 1) * ‖φ‖ + ((w : ℝ) + 1) * (1 + ε) ^ (w + 1) * δ := by
            rw [pow_succ]
            nlinarith [hmul, hδa]
        _ = ((1 + ε) ^ (w + 1) - 1) * ‖φ‖ + ((w + 1 : ℕ) : ℝ) * (1 + ε) ^ (w + 1) * δ := by
            push_cast
            ring

/-! ## Local lowered programs, with the evaluation equation -/

/-- `LocalLow` with the extra field that `evalRL` is `gateCount` roundings after the gate.
That equation is `rfl` for every concrete constructor, but `evalRL` matches on the gate, so
for a gate-valued variable it has to be carried. -/
inductive LocalLowB (Q : Finset ℕ) (M : LowGateCostModel) : LowGate → Prop
  | id : LocalLowB Q M LowGate.id
  | seq {U V : LowGate} : LocalLowB Q M U → LocalLowB Q M V → LocalLowB Q M (U ;; V)
  | prim (U : LowGate)
      (hev : ∀ (R : State → State) (ψ : State),
        evalRL M R U ψ = R^[LowGate.gateCount M U] (evalLG U ψ))
      (hloc : ∀ (b0 : ModelBasis) (φ : State), InCube Q b0 φ → InCube Q b0 (evalLG U φ)) :
      LocalLowB Q M U

theorem localLowB_X {Q : Finset ℕ} {M : LowGateCostModel} (q : ℕ) (hq : q ∈ Q) :
    LocalLowB Q M (LowGate.X q) :=
  LocalLowB.prim _ (fun _ _ => rfl) fun _ _ h => inCube_evalLG_X q hq h

theorem localLowB_Phase {Q : Finset ℕ} {M : LowGateCostModel} (q : ℕ) (θ : Angle) :
    LocalLowB Q M (LowGate.Phase q θ) :=
  LocalLowB.prim _ (fun _ _ => rfl) fun _ _ h => inCube_evalLG_Phase q θ h

theorem localLowB_AddScaled {Q : Finset ℕ} {M : LowGateCostModel} (dst src : ExtReg)
    (negSrc : Bool) (sh : ℕ) (hr : ∀ p ∈ dst.active.qubits, p ∈ Q) :
    LocalLowB Q M (LowGate.AddScaled dst src negSrc sh) :=
  LocalLowB.prim _ (fun _ _ => rfl) fun _ _ h =>
    inCube_evalLG_AddScaled dst src negSrc sh hr h

theorem localLowB_H {Q : Finset ℕ} {M : LowGateCostModel} (q : ℕ) (hq : q ∈ Q) :
    LocalLowB Q M (LowGate.H q) :=
  LocalLowB.prim _ (fun _ _ => rfl) fun _ _ h => inCube_evalLG_H q hq h

theorem localLowB_CNOT {Q : Finset ℕ} {M : LowGateCostModel} (ctrl target : ℕ)
    (ht : target ∈ Q) : LocalLowB Q M (LowGate.CNOT ctrl target) :=
  LocalLowB.prim _ (fun _ _ => rfl) fun _ _ h => inCube_evalLG_CNOT ctrl target ht h

theorem localLowB_Toffoli {Q : Finset ℕ} {M : LowGateCostModel} (c₁ c₂ target : ℕ)
    (ht : target ∈ Q) : LocalLowB Q M (LowGate.Toffoli c₁ c₂ target) :=
  LocalLowB.prim _ (fun _ _ => rfl) fun _ _ h => inCube_evalLG_Toffoli c₁ c₂ target ht h

theorem localLowB_ShiftL {Q : Finset ℕ} {M : LowGateCostModel} (r : ExtReg) (n : ℕ)
    (hr : ∀ p ∈ r.active.qubits, p ∈ Q) : LocalLowB Q M (LowGate.ShiftL r n) :=
  LocalLowB.prim _ (fun _ _ => rfl) fun _ _ h => inCube_evalLG_ShiftL r n hr h

theorem localLowB_ShiftR {Q : Finset ℕ} {M : LowGateCostModel} (r : ExtReg) (n : ℕ)
    (hr : ∀ p ∈ r.active.qubits, p ∈ Q) : LocalLowB Q M (LowGate.ShiftR r n) :=
  LocalLowB.prim _ (fun _ _ => rfl) fun _ _ h => inCube_evalLG_ShiftR r n hr h

theorem localLowB_Negate {Q : Finset ℕ} {M : LowGateCostModel} (r : ExtReg)
    (hr : ∀ p ∈ r.active.qubits, p ∈ Q) : LocalLowB Q M (LowGate.Negate r) :=
  LocalLowB.prim _ (fun _ _ => rfl) fun _ _ h => inCube_evalLG_Negate r hr h

theorem localLowB_signExtend {Q : Finset ℕ} {M : LowGateCostModel} (r : ExtReg) (n : ℕ)
    (hr : ∀ p ∈ (r.newBits n).qubits, p ∈ Q) : LocalLowB Q M (LowGate.signExtend r n) :=
  LocalLowB.prim _ (fun _ _ => rfl) fun _ _ h => inCube_evalLG_signExtend r n hr h

theorem localLowB_signDealloc {Q : Finset ℕ} {M : LowGateCostModel} (r : ExtReg) (n : ℕ)
    (hr : ∀ p ∈ (r.newBits n).qubits, p ∈ Q) : LocalLowB Q M (LowGate.signDealloc r n) :=
  LocalLowB.prim _ (fun _ _ => rfl) fun _ _ h => inCube_evalLG_signDealloc r n hr h

theorem localLowB_RadixReverse {Q : Finset ℕ} {M : LowGateCostModel} (r : Reg) (m : ℕ)
    (hr : ∀ p ∈ r.qubits, p ∈ Q) : LocalLowB Q M (LowGate.RadixReverse r m) :=
  LocalLowB.prim _ (fun _ _ => rfl) fun _ _ h => inCube_evalLG_RadixReverse r m hr h

theorem localLowB_zeroExtend {Q : Finset ℕ} {M : LowGateCostModel} (r : ExtReg) (n : ℕ) :
    LocalLowB Q M (LowGate.zeroExtend r n) :=
  LocalLowB.prim _ (fun _ _ => rfl) fun _ _ h => inCube_evalLG_zeroExtend r n h

theorem localLowB_zeroDealloc {Q : Finset ℕ} {M : LowGateCostModel} (r : ExtReg) (n : ℕ) :
    LocalLowB Q M (LowGate.zeroDealloc r n) :=
  LocalLowB.prim _ (fun _ _ => rfl) fun _ _ h => inCube_evalLG_zeroDealloc r n h

/-- **Inverses**, as in `LowLocal.LocalLow.adj`. -/
theorem localLowB_adj {Q : Finset ℕ} {M : LowGateCostModel} {U : LowGate}
    (hU : LocalLow Q U) : LocalLowB Q M (LowGate.adj U) :=
  LocalLowB.prim _ (fun _ _ => rfl) fun _ _ h => hU.localIn.symm_map h

/-! ## The program bound -/

/-- **Underflow along a lowered program.** The absolute part of the rounding error is
carried across the `gateCount` roundings of every primitive. -/
theorem evalRL_dist_local {Q : Finset ℕ} {b0 : ModelBasis} {M : LowGateCostModel}
    {R : State → State} {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hR : ∀ φ, InCube Q b0 φ → ‖R φ - φ‖ ≤ ε * ‖φ‖ + δ)
    (hRc : ∀ φ, InCube Q b0 φ → InCube Q b0 (R φ))
    {U : LowGate} (hU : LocalLowB Q M U) :
    ∀ ψ, InCube Q b0 ψ →
      InCube Q b0 (evalRL M R U ψ) ∧
      ‖evalRL M R U ψ - evalLG U ψ‖
        ≤ ((1 + ε) ^ LowGate.gateCount M U - 1) * ‖ψ‖
          + LowGate.gateCount M U * (1 + ε) ^ LowGate.gateCount M U * δ := by
  induction hU with
  | id =>
      intro ψ h
      refine ⟨h, ?_⟩
      show ‖ψ - evalLG LowGate.id ψ‖ ≤ _
      simp [evalLG, LowGate.gateCount]
  | prim U hev hloc =>
      intro ψ h
      rw [hev R ψ]
      refine ⟨iterate_inCube hRc _ _ (hloc b0 ψ h), ?_⟩
      have := iterate_dist_local hε hδ hR hRc (LowGate.gateCount M U) (evalLG U ψ)
        (hloc b0 ψ h)
      rwa [LinearIsometryEquiv.norm_map] at this
  | @seq U V _ _ ihU ihV =>
      intro ψ h
      obtain ⟨hcU, hU'⟩ := ihU ψ h
      set φ := evalRL M R U ψ with hφ
      set φ0 := evalLG U ψ with hφ0
      obtain ⟨hcV, hV'⟩ := ihV φ hcU
      refine ⟨hcV, ?_⟩
      set gU := LowGate.gateCount M U
      set gV := LowGate.gateCount M V
      set aU := (1 + ε) ^ gU with haUdef
      set aV := (1 + ε) ^ gV with haVdef
      have haU : (1 : ℝ) ≤ aU := one_le_pow₀ (by linarith)
      have haV : (1 : ℝ) ≤ aV := one_le_pow₀ (by linarith)
      have hgU : (0 : ℝ) ≤ (gU : ℝ) := Nat.cast_nonneg _
      have hgV : (0 : ℝ) ≤ (gV : ℝ) := Nat.cast_nonneg _
      have hψ0 := norm_nonneg ψ
      have hφnorm : ‖φ‖ ≤ aU * ‖ψ‖ + gU * aU * δ := by
        have h1 : ‖φ‖ ≤ ‖φ0‖ + ‖φ - φ0‖ := by
          calc ‖φ‖ = ‖φ0 + (φ - φ0)‖ := by congr 1; abel
            _ ≤ _ := norm_add_le _ _
        rw [show ‖φ0‖ = ‖ψ‖ from LinearIsometryEquiv.norm_map _ _] at h1
        nlinarith
      have hiso : ‖evalLG V φ - evalLG V φ0‖ = ‖φ - φ0‖ := by
        rw [← map_sub, LinearIsometryEquiv.norm_map]
      have hstep : evalRL M R (U ;; V) ψ - evalLG (U ;; V) ψ
          = (evalRL M R V φ - evalLG V φ) + (evalLG V φ - evalLG V φ0) := by
        show evalRL M R V φ - evalLG V φ0 = _
        abel
      have hgseq : LowGate.gateCount M (U ;; V) = gU + gV := rfl
      rw [hstep, hgseq, pow_add]
      calc ‖(evalRL M R V φ - evalLG V φ) + (evalLG V φ - evalLG V φ0)‖
          ≤ ‖evalRL M R V φ - evalLG V φ‖ + ‖evalLG V φ - evalLG V φ0‖ := norm_add_le _ _
        _ ≤ ((aV - 1) * ‖φ‖ + gV * aV * δ) + ((aU - 1) * ‖ψ‖ + gU * aU * δ) := by
            rw [hiso]
            exact add_le_add hV' hU'
        _ ≤ (aU * aV - 1) * ‖ψ‖ + ((gU + gV : ℕ) : ℝ) * (aU * aV) * δ := by
            push_cast
            have e1 := mul_le_mul_of_nonneg_left hφnorm (by linarith : (0 : ℝ) ≤ aV - 1)
            nlinarith [mul_nonneg (mul_nonneg hgV hδ) (by linarith : (0 : ℝ) ≤ aU - 1),
              mul_nonneg (mul_nonneg hgU hδ) (by linarith : (0 : ℝ) ≤ aV - 1)]

#print axioms iterate_dist_local
#print axioms evalRL_dist_local

end Precision
end Model
end Shor
