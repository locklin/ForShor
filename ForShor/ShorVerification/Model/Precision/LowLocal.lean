import ForShor.ShorVerification.Model.Precision.Underflow

/-!
# Every low gate acts only on its own registers

Part E (`Underflow.lean`) needs to know which qubits a gate can change, and proves it for
the high-level `Gate` language. This file proves the same for the lowered `LowGate`
language, which is what Part D's circuits are written in.

## The shape of the argument

Every arithmetic low gate evaluates to `permLift σ` for a basis permutation `σ` built from
`RegEncoding.writeNat` on the gate's own register, under guards whose other branches return
the basis state unchanged. So every agree-off proof below has the same two lines: split the
guards, then either `mWriteNat_agree_off` or `rfl`. The Hadamard is a `blockLift` on one
qubit, the phase is a `diagLift`, and `zeroExtend` and `zeroDealloc` are the identity.

`LocalLow Q` then lifts this to programs. Its `prim` constructor takes the per-gate fact as
`InCube` preservation rather than as `LocalIn`, which is what lets `adj` go through
`LocalIn.symm_map`: the inverse of a gate that acts inside `Q` also acts inside `Q`, by an
inner-product argument and not by inverting any matrix.

## What this is for

It is the missing half of a bounded-exponent statement for the lowered circuit: Part E's
underflow error is absolute, so it has to be measured against the number of basis states a
branch can occupy, and that needs exactly this locality. The error bookkeeping itself is
separate work.

ForShor already proves `lowerGate_reach_named`, that every qubit the lowered program can
reach is named by the high-level gate it came from. So a circuit-level qubit set is
available from the development; this file supplies the semantic side.
-/

namespace Shor
namespace Model
namespace Precision

open Classical

/-! ## A diagonal phase is local to everything -/

theorem localIn_diagLift {Q : Finset ℕ} (d : ModelBasis → ℂ) (hd : ∀ b, ‖d b‖ = 1) :
    LocalIn Q (Model.diagLift d hd) := by
  intro β γ hγ q _
  rw [diagLift_ket] at hγ
  rw [Finset.mem_singleton.mp (Finsupp.support_single_subset (Finsupp.support_smul hγ))]

/-! ## Agreement off a gate's registers

Each lemma says the gate's basis map leaves every qubit outside its own register alone. -/

theorem xBasis_agree_off {q target : ℕ} (hq : q ≠ target) (b : ModelBasis) :
    xBasis target b q = b q := by
  rw [xBasis_eq, Function.update_of_ne hq]

theorem cnotBasis_agree_off {q ctrl target : ℕ} (hq : q ≠ target) (b : ModelBasis) :
    cnotBasis (Basis := ModelBasis) ctrl target b q = b q := by
  have hnm : q ∉ (qubitReg target).qubits := by simpa [qubitReg, Reg.singleton]
  unfold cnotBasis
  split_ifs <;> first
    | rfl
    | exact mWriteNat_agree_off (qubitReg target) _ b q hnm

theorem toffoliBasis_agree_off {q c₁ c₂ target : ℕ} (hq : q ≠ target) (b : ModelBasis) :
    toffoliBasis (Basis := ModelBasis) c₁ c₂ target b q = b q := by
  have hnm : q ∉ (qubitReg target).qubits := by simpa [qubitReg, Reg.singleton]
  unfold toffoliBasis
  split_ifs <;> first
    | rfl
    | exact mWriteNat_agree_off (qubitReg target) _ b q hnm

theorem negateBasis_agree_off {q : ℕ} {r : ExtReg} (hq : q ∉ r.active.qubits)
    (b : ModelBasis) : negateBasis (Basis := ModelBasis) r b q = b q :=
  mWriteNat_agree_off r.active _ b q hq

theorem shiftLBasis_agree_off {q : ℕ} {r : ExtReg} {n : ℕ} (hq : q ∉ r.active.qubits)
    (b : ModelBasis) : shiftLBasis (Basis := ModelBasis) r n b q = b q := by
  unfold shiftLBasis
  split_ifs <;> exact mWriteNat_agree_off r.active _ b q hq

theorem shiftRBasis_agree_off {q : ℕ} {r : ExtReg} {n : ℕ} (hq : q ∉ r.active.qubits)
    (b : ModelBasis) : shiftRBasis (Basis := ModelBasis) r n b q = b q := by
  unfold shiftRBasis
  split_ifs <;> exact mWriteNat_agree_off r.active _ b q hq

theorem addScaledBasis_agree_off {q : ℕ} {dst src : ExtReg} {negSrc : Bool} {sh : ℕ}
    (hq : q ∉ dst.active.qubits) (b : ModelBasis) :
    addScaledBasis (Basis := ModelBasis) dst src negSrc sh b q = b q := by
  unfold addScaledBasis
  split_ifs <;> first
    | rfl
    | exact mWriteNat_agree_off dst.active _ b q hq

theorem signExtendBasis_agree_off {q : ℕ} {r : ExtReg} {n : ℕ}
    (hq : q ∉ (r.newBits n).qubits) (b : ModelBasis) :
    signExtendBasis (Basis := ModelBasis) r n b q = b q :=
  mWriteNat_agree_off (r.newBits n) _ b q hq

theorem radixReverseBasis_agree_off {q : ℕ} {r : Reg} {m : ℕ} (hq : q ∉ r.qubits)
    (b : ModelBasis) : radixReverseBasis (Basis := ModelBasis) r m b q = b q := by
  unfold radixReverseBasis
  split_ifs <;> first
    | rfl
    | exact mWriteNat_agree_off r _ b q hq

/-! ## Each low gate preserves the cube -/

variable {Q : Finset ℕ}

theorem inCube_evalLG_X (q : ℕ) (hq : q ∈ Q) {b0 : ModelBasis} {φ : State}
    (h : InCube Q b0 φ) : InCube Q b0 (evalLG (LowGate.X q) φ) :=
  (localIn_permLift (xPerm q) fun β _ hq' =>
    xBasis_agree_off (fun hc => hq' (hc ▸ hq)) β).map h

theorem inCube_evalLG_CNOT (ctrl target : ℕ) (ht : target ∈ Q) {b0 : ModelBasis} {φ : State}
    (h : InCube Q b0 φ) : InCube Q b0 (evalLG (LowGate.CNOT ctrl target) φ) :=
  (localIn_permLift (cnotPerm ctrl target) fun β _ hq =>
    cnotBasis_agree_off (fun hc => hq (hc ▸ ht)) β).map h

theorem inCube_evalLG_Toffoli (c₁ c₂ target : ℕ) (ht : target ∈ Q) {b0 : ModelBasis}
    {φ : State} (h : InCube Q b0 φ) :
    InCube Q b0 (evalLG (LowGate.Toffoli c₁ c₂ target) φ) :=
  (localIn_permLift (toffoliPerm c₁ c₂ target) fun β _ hq =>
    toffoliBasis_agree_off (fun hc => hq (hc ▸ ht)) β).map h

theorem inCube_evalLG_H (q : ℕ) (hq : q ∈ Q) {b0 : ModelBasis} {φ : State}
    (h : InCube Q b0 φ) : InCube Q b0 (evalLG (LowGate.H q) φ) :=
  (localIn_blockLift (qubitReg q) hadamardMatrix hadamardMatrix_unitary
    (by simpa [qubitReg, Reg.singleton] using hq)).map h

theorem inCube_evalLG_Phase (q : ℕ) (θ : Angle) {b0 : ModelBasis} {φ : State}
    (h : InCube Q b0 φ) : InCube Q b0 (evalLG (LowGate.Phase q θ) φ) :=
  (localIn_diagLift (lowPhaseDiag q θ) (lowPhaseDiag_norm _ _)).map h

theorem inCube_evalLG_ShiftL (r : ExtReg) (n : ℕ) (hr : ∀ p ∈ r.active.qubits, p ∈ Q)
    {b0 : ModelBasis} {φ : State} (h : InCube Q b0 φ) :
    InCube Q b0 (evalLG (LowGate.ShiftL r n) φ) :=
  (localIn_permLift (shiftLPerm r n) fun β q hq =>
    shiftLBasis_agree_off (fun hc => hq (hr q hc)) β).map h

theorem inCube_evalLG_ShiftR (r : ExtReg) (n : ℕ) (hr : ∀ p ∈ r.active.qubits, p ∈ Q)
    {b0 : ModelBasis} {φ : State} (h : InCube Q b0 φ) :
    InCube Q b0 (evalLG (LowGate.ShiftR r n) φ) :=
  (localIn_permLift (shiftRPerm r n) fun β q hq =>
    shiftRBasis_agree_off (fun hc => hq (hr q hc)) β).map h

theorem inCube_evalLG_Negate (r : ExtReg) (hr : ∀ p ∈ r.active.qubits, p ∈ Q)
    {b0 : ModelBasis} {φ : State} (h : InCube Q b0 φ) :
    InCube Q b0 (evalLG (LowGate.Negate r) φ) :=
  (localIn_permLift (negatePerm r) fun β q hq =>
    negateBasis_agree_off (fun hc => hq (hr q hc)) β).map h

theorem inCube_evalLG_AddScaled (dst src : ExtReg) (negSrc : Bool) (sh : ℕ)
    (hr : ∀ p ∈ dst.active.qubits, p ∈ Q) {b0 : ModelBasis} {φ : State}
    (h : InCube Q b0 φ) : InCube Q b0 (evalLG (LowGate.AddScaled dst src negSrc sh) φ) :=
  (localIn_permLift (addScaledPerm dst src negSrc sh) fun β q hq => by
    rw [addScaledPerm_apply]
    exact addScaledBasis_agree_off (fun hc => hq (hr q hc)) β).map h

theorem inCube_evalLG_signExtend (r : ExtReg) (n : ℕ)
    (hr : ∀ p ∈ (r.newBits n).qubits, p ∈ Q) {b0 : ModelBasis} {φ : State}
    (h : InCube Q b0 φ) : InCube Q b0 (evalLG (LowGate.signExtend r n) φ) :=
  (localIn_permLift (signExtendPerm r n) fun β q hq =>
    signExtendBasis_agree_off (fun hc => hq (hr q hc)) β).map h

theorem inCube_evalLG_signDealloc (r : ExtReg) (n : ℕ)
    (hr : ∀ p ∈ (r.newBits n).qubits, p ∈ Q) {b0 : ModelBasis} {φ : State}
    (h : InCube Q b0 φ) : InCube Q b0 (evalLG (LowGate.signDealloc r n) φ) :=
  (localIn_permLift (signExtendPerm r n) fun β q hq =>
    signExtendBasis_agree_off (fun hc => hq (hr q hc)) β).map h

theorem inCube_evalLG_RadixReverse (r : Reg) (m : ℕ) (hr : ∀ p ∈ r.qubits, p ∈ Q)
    {b0 : ModelBasis} {φ : State} (h : InCube Q b0 φ) :
    InCube Q b0 (evalLG (LowGate.RadixReverse r m) φ) :=
  (localIn_permLift (radixReversePerm r m) fun β q hq => by
    rw [radixReversePerm_apply]
    exact radixReverseBasis_agree_off (fun hc => hq (hr q hc)) β).map h

theorem inCube_evalLG_zeroExtend (_r : ExtReg) (_n : ℕ) {b0 : ModelBasis} {φ : State}
    (h : InCube Q b0 φ) : InCube Q b0 (evalLG (LowGate.zeroExtend _r _n) φ) := h

theorem inCube_evalLG_zeroDealloc (_r : ExtReg) (_n : ℕ) {b0 : ModelBasis} {φ : State}
    (h : InCube Q b0 φ) : InCube Q b0 (evalLG (LowGate.zeroDealloc _r _n) φ) := h

/-! ## Programs -/

/-- A lowered program built from gates that act only inside `Q`. -/
inductive LocalLow (Q : Finset ℕ) : LowGate → Prop
  | id : LocalLow Q LowGate.id
  | seq {U V : LowGate} : LocalLow Q U → LocalLow Q V → LocalLow Q (U ;; V)
  | prim (U : LowGate)
      (hloc : ∀ (b0 : ModelBasis) (φ : State), InCube Q b0 φ → InCube Q b0 (evalLG U φ)) :
      LocalLow Q U

/-- **A local lowered program keeps a state in its cube.** -/
theorem LocalLow.inCube {Q : Finset ℕ} {b0 : ModelBasis} {U : LowGate} (hU : LocalLow Q U) :
    ∀ φ : State, InCube Q b0 φ → InCube Q b0 (evalLG U φ) := by
  induction hU with
  | id => exact fun φ h => h
  | seq _ _ ihU ihV => exact fun φ h => ihV _ (ihU φ h)
  | prim U hloc => exact fun φ h => hloc b0 φ h

/-- Keeping every cube is the same as being local: instantiate the cube at a single ket. -/
theorem LocalLow.localIn {Q : Finset ℕ} {U : LowGate} (hU : LocalLow Q U) :
    LocalIn Q (evalLG U) := fun β γ hγ q hq =>
  hU.inCube (b0 := β) (ket β) (inCube_ket Q β) γ hγ q hq

/-- **Inverses.** The inverse of a local gate is local, by the inner-product argument of
`Underflow.lean` and not by inverting any matrix. -/
theorem LocalLow.adj {Q : Finset ℕ} {U : LowGate} (hU : LocalLow Q U) :
    LocalLow Q (LowGate.adj U) :=
  LocalLow.prim _ fun _ _ h => hU.localIn.symm_map h

#print axioms LocalLow.inCube
#print axioms inCube_evalLG_AddScaled

end Precision
end Model
end Shor
