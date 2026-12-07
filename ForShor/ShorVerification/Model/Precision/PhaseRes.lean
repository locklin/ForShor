import ForShor.ShorVerification.Model.Precision.ExactRun

/-!
# Finite phase resolution bounds the modulus

Parts A to E of `PRECISION.md` put a grid on the amplitudes and then bound an error. This
file asks a question with no error bound and no real number in it. Suppose the phases a
machine can hold form a finite group: every root of unity among its amplitudes is a `k`-th
root of unity, for one fixed `k`. How large can the modulus be?

The answer is `N^2 < k`. The obstruction is algebraic, not numerical. The exact inverse
QFT on `m` qubits puts the primitive `2^m`-th root of unity `ω(2^m)` among the amplitudes
(`Exact.lean`), and the exact final state of Shor does the same (`ExactRun.lean`). A
primitive `2^m`-th root of unity is a `k`-th root of unity only when `2^m` divides `k`. So
`2^m ≤ k`, and ForShor's own size condition `N^2 < 2^m` gives `N^2 < k`.

## The results

* `PhaseLimited F k`: every root of unity in `F` is a `k`-th root of unity.
* `qft_needs_phase_resolution`: if the amplitudes of the exact `w`-qubit QFT of `|1⟩` lie
  in `F`, then `2^w ∣ k`.
* `shor_needs_phase_resolution`: if the amplitudes of the exact final state of the ideal
  order-finding circuit lie in `F`, then `2^m ∣ k`, where `m` is the width of the exponent
  register. As in `ExactRun.lean`, the order `r` must not divide `2^m`.
* `shor_phase_resolution_bound` and `shor_modulus_bound`: so `2^m ≤ k` and `N^2 < k`.

A machine with 500 bits of phase resolution, `k = 2^500`, therefore runs the exact circuit
only for `m ≤ 500`, which is moduli below about 250 bits. The bound is on the exact
circuit. A machine that rounds its phases is the subject of Parts A to E instead.

## No real numbers

The hypothesis and the conclusion mention no real number, no norm and no error. A root of
unity has an order, the order either divides `k` or does not, and that is the whole
argument. `PhaseLimited` is a hypothesis about a physical theory, not a theorem about one.
This file does not prove that any particular field satisfies it.
-/

namespace Shor
namespace Model
namespace Precision

open Classical

/-- `ω N = exp(2πi/N)` is a primitive `N`-th root of unity. -/
theorem isPrimitiveRoot_omega {N : ℕ} (hN : N ≠ 0) : IsPrimitiveRoot (ω N) N := by
  have h := Complex.isPrimitiveRoot_exp N hN
  unfold ω
  exact h

/-- **Finite phase resolution.** Every root of unity in `F` is a `k`-th root of unity: the
phases the theory offers form a group of at most `k` elements. -/
def PhaseLimited (F : Subfield ℂ) (k : ℕ) : Prop :=
  ∀ z ∈ F, (∃ n, 0 < n ∧ z ^ n = 1) → z ^ k = 1

/-- A primitive `N`-th root of unity in a phase-limited field forces `N ∣ k`. -/
theorem dvd_of_phaseLimited {F : Subfield ℂ} {k N : ℕ} (hlim : PhaseLimited F k)
    (hN : N ≠ 0) (hmem : ω N ∈ F) : N ∣ k := by
  have hprim := isPrimitiveRoot_omega hN
  have h1 : (ω N) ^ k = 1 :=
    hlim _ hmem ⟨N, Nat.pos_of_ne_zero hN, hprim.pow_eq_one⟩
  exact (hprim.pow_eq_one_iff_dvd k).mp h1

/-- **The exact QFT needs `2^w ∣ k`.** -/
theorem qft_needs_phase_resolution {F : Subfield ℂ} {k : ℕ} (hlim : PhaseLimited F k)
    (e : ExtReg) (b : ModelBasis) (hb : mToNat e.active b = 1) (hw : 1 ≤ e.width)
    (hF : FValued F (evalG (Gate.QFT e) (ket b))) : 2 ^ e.width ∣ k :=
  dvd_of_phaseLimited hlim (by positivity) (omega_mem_of_qft F e b hb hw hF)

/-- **Shor's final state needs `2^m ∣ k`.** -/
theorem shor_needs_phase_resolution {F : Subfield ℂ} {k : ℕ} (hlim : PhaseLimited F k)
    (inst : ShorOrderFindingInstance) (x y : ExtReg) (b0 : ModelBasis)
    (hm : regSize x.active = Nat.log2 (2 * inst.N ^ 2))
    (hn : regSize y.active = Nat.log2 (2 * inst.N))
    (hinput : IdealOrderFindingInput qs x y b0)
    (hr : ¬ ord inst.a inst.N inst.coprime ∣ ASize x.active)
    (hF : FValued F (evalG (orderFindingIdeal qs inst.a inst.N x y) (ket b0))) :
    2 ^ regSize x.active ∣ k :=
  dvd_of_phaseLimited hlim (by positivity)
    (final_state_needs_omega F inst x y b0 hm hn hinput hr hF)

/-- **So the exponent register fits inside the phase resolution:** `2^m ≤ k`. -/
theorem shor_phase_resolution_bound {F : Subfield ℂ} {k : ℕ} (hk : 0 < k)
    (hlim : PhaseLimited F k)
    (inst : ShorOrderFindingInstance) (x y : ExtReg) (b0 : ModelBasis)
    (hm : regSize x.active = Nat.log2 (2 * inst.N ^ 2))
    (hn : regSize y.active = Nat.log2 (2 * inst.N))
    (hinput : IdealOrderFindingInput qs x y b0)
    (hr : ¬ ord inst.a inst.N inst.coprime ∣ ASize x.active)
    (hF : FValued F (evalG (orderFindingIdeal qs inst.a inst.N x y) (ket b0))) :
    2 ^ regSize x.active ≤ k :=
  Nat.le_of_dvd hk
    (shor_needs_phase_resolution hlim inst x y b0 hm hn hinput hr hF)

/-- **The modulus is bounded by the phase resolution:** `N^2 < k`. With `k = 2^500`, the
exact circuit runs only for moduli below about 250 bits. -/
theorem shor_modulus_bound {F : Subfield ℂ} {k : ℕ} (hk : 0 < k) (hlim : PhaseLimited F k)
    (inst : ShorOrderFindingInstance) (x y : ExtReg) (b0 : ModelBasis)
    (hm : regSize x.active = Nat.log2 (2 * inst.N ^ 2))
    (hn : regSize y.active = Nat.log2 (2 * inst.N))
    (hinput : IdealOrderFindingInput qs x y b0)
    (hr : ¬ ord inst.a inst.N inst.coprime ∣ ASize x.active)
    (hF : FValued F (evalG (orderFindingIdeal qs inst.a inst.N x y) (ket b0))) :
    inst.N ^ 2 < k := by
  obtain ⟨_, _, _, hNQ, _, _, _⟩ := basicSetting_of_shor_instance inst _ _ hm hn
  have h := shor_phase_resolution_bound hk hlim inst x y b0 hm hn hinput hr hF
  omega

#print axioms shor_needs_phase_resolution
#print axioms shor_modulus_bound

end Precision
end Model
end Shor
