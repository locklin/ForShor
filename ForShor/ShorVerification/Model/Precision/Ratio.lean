import ForShor.ShorVerification.Model.Precision.Nearest

/-!
# Outcome probabilities without renormalisation

Part B leaves the state unnormalised: the round-to-nearest run is `λ` times the exact run,
rounded once, and `λ ≠ 1`. Rescaling the state back to unit norm would divide grid points
by the irrational `λ`, which leaves the grid at once. So that repair puts the continuum back
into a theory that was built to avoid it.

This file takes the other route. The state stays as it is, and the probability of an outcome
is a *ratio*: the mass of that outcome over the total mass. Then

* no state is ever rescaled, so no irrational factor is needed;
* the ratio does not depend on the scale of the state at all (`ratioProb_smul`);
* the ratios still add up to `1` (`sum_ratioProb`);
* on a grid state every ratio is a quotient of two natural numbers
  (`ratioProb_eq_div_nat`). No real number is needed to state or to store it.

So a machine whose amplitudes live on the grid `2^-b · ℤ[i]` can report exact outcome
probabilities with integer arithmetic alone. The price is that the total mass drifts away
from `1`, which `Nearest.lean` measures: above `2b` qubits it exceeds `1`.

## The threshold

`roundN_eq_zero_of_lt` is the first step of the analysis of the distribution itself. Round
to nearest sends every amplitude below half a grid step to `0`. So the last rounding of
Part B acts as a filter: in `λ · ψ`, with `λ ≥ 2^-b · √2^m`, an amplitude survives only
when `|ψ|` is at least about `2^(-m/2)`. Shor's peaks are about `1/r` and `r < 2^(m/2)`, so
the peaks survive and most of the rest is deleted.

## What is still open

The distribution itself. A bound on how much the surviving mass moves needs the size of each
amplitude of the exact output, not just its norm: the output has up to `2^m · r` nonzero
amplitudes, so a bound taken from the norm alone is about `√r` larger than the state and says
nothing. That analysis is next step 2 of `PRECISION.md`.
-/

namespace Shor
namespace Model
namespace Precision

open Classical

/-! ## Ratio probabilities -/

/-- The probability of outcome `o` on register `r`, read as a ratio of masses. The state
need not have norm `1`. -/
noncomputable def ratioProb (r : Reg) (o : ℕ) (ψ : State) : ℝ :=
  MeasureClass.probMeas (qs := qs) r o ψ / ‖ψ‖ ^ 2

/-- **The ratio does not depend on the scale of the state.** So nothing has to be
renormalised, and no irrational rescaling factor appears. -/
theorem ratioProb_smul (r : Reg) (o : ℕ) (ψ : State) {c : ℂ} (hc : c ≠ 0) :
    ratioProb r o (c • ψ) = ratioProb r o ψ := by
  have hlin : MeasureClass.measProj (qs := qs) r o (c • ψ)
      = c • MeasureClass.measProj (qs := qs) r o ψ := map_smul _ _ _
  have hc0 : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
  unfold ratioProb MeasureClass.probMeas
  rw [hlin, norm_smul, norm_smul, mul_pow, mul_pow]
  rw [mul_div_mul_left _ _ (pow_ne_zero 2 hc0)]

/-- **The ratios add up to one.** -/
theorem sum_ratioProb (r : Reg) {ψ : State} (hψ : ψ ≠ 0) :
    ∑ o : Fin (2 ^ regSize r), ratioProb r o.1 ψ = 1 := by
  have hn : ‖ψ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hψ)
  unfold ratioProb
  simp only [MeasureClass.probMeas]
  rw [← Finset.sum_div, measProj_full_norm_sq_sum (qs := qs) r ψ, div_self hn]

/-! ## Grid states have integer masses -/

theorem sum_nat_of_forall {α : Type*} {s : Finset α} {f : α → ℝ}
    (h : ∀ a ∈ s, ∃ K : ℕ, f a = K) : ∃ K : ℕ, ∑ a ∈ s, f a = K := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
      obtain ⟨K, hK⟩ := h a (Finset.mem_insert_self a s)
      obtain ⟨L, hL⟩ := ih fun x hx => h x (Finset.mem_insert_of_mem hx)
      refine ⟨K + L, ?_⟩
      rw [Finset.sum_insert ha, hK, hL]
      push_cast
      ring

theorem normSq_grid_nat {b : ℕ} {m n : ℤ} :
    ∃ K : ℕ, Complex.normSq (⟨(m : ℝ) / 2 ^ b, (n : ℝ) / 2 ^ b⟩ : ℂ) * 4 ^ b = K := by
  refine ⟨m.natAbs ^ 2 + n.natAbs ^ 2, ?_⟩
  have h4 : (4 : ℝ) ^ b = (2 ^ b) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have h2 : ((2 : ℝ) ^ b) ^ 2 ≠ 0 := by positivity
  have habs : ∀ z : ℤ, ((z.natAbs : ℝ)) ^ 2 = (z : ℝ) ^ 2 := by
    intro z
    have hz : ((z.natAbs : ℕ) : ℝ) = |(z : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    rw [hz, sq_abs]
  rw [Complex.normSq_mk, h4]
  push_cast
  rw [habs m, habs n]
  field_simp

/-- Filtering keeps a state on the grid. -/
theorem OnGrid.measFilter {b : ℕ} {ψ : State} (h : OnGrid b ψ) (r : Reg) (o : ℕ) :
    OnGrid b (Model.measFilter r o ψ) := by
  intro β
  rw [measFilter_apply]
  split_ifs
  · exact h β
  · exact ⟨0, 0, by apply Complex.ext <;> simp⟩

/-- **The mass of a grid state is an integer over `4^b`.** -/
theorem norm_sq_grid_nat {b : ℕ} {ψ : State} (h : OnGrid b ψ) :
    ∃ K : ℕ, ‖ψ‖ ^ 2 * 4 ^ b = K := by
  rw [norm_sq_eq_sum, Finset.sum_mul]
  apply sum_nat_of_forall
  intro β _
  obtain ⟨m, n, hmn⟩ := h β
  rw [hmn]
  exact normSq_grid_nat

/-- **The mass of one outcome is an integer over `4^b`.** -/
theorem probMeas_grid_nat {b : ℕ} {ψ : State} (h : OnGrid b ψ) (r : Reg) (o : ℕ) :
    ∃ K : ℕ, MeasureClass.probMeas (qs := qs) r o ψ * 4 ^ b = K := by
  have hfilt : MeasureClass.probMeas (qs := qs) r o ψ = ‖Model.measFilter r o ψ‖ ^ 2 := rfl
  rw [hfilt]
  exact norm_sq_grid_nat (h.measFilter r o)

/-- **Every outcome probability of a grid state is a quotient of two natural numbers.** No
real number is needed to state it or to store it. -/
theorem ratioProb_eq_div_nat {b : ℕ} {ψ : State} (h : OnGrid b ψ) (hψ : ψ ≠ 0) (r : Reg)
    (o : ℕ) : ∃ a c : ℕ, 0 < c ∧ ratioProb r o ψ = (a : ℝ) / (c : ℝ) := by
  obtain ⟨a, ha⟩ := probMeas_grid_nat h r o
  obtain ⟨c, hc⟩ := norm_sq_grid_nat h
  have h4 : (0 : ℝ) < 4 ^ b := by positivity
  have hn : ‖ψ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hψ)
  have hcpos : 0 < c := by
    have : (0 : ℝ) < (c : ℝ) := by
      rw [← hc]
      have : (0 : ℝ) < ‖ψ‖ ^ 2 := by positivity
      positivity
    exact_mod_cast this
  refine ⟨a, c, hcpos, ?_⟩
  unfold ratioProb
  rw [← ha, ← hc, mul_div_mul_right _ _ (ne_of_gt h4)]

/-- Rounding to nearest always lands on the grid. -/
theorem roundN_onGrid {b : ℕ} (ψ : State) : OnGrid b (roundN b ψ) := by
  intro β
  refine ⟨round ((ψ β).re * 2 ^ b), round ((ψ β).im * 2 ^ b), ?_⟩
  rw [roundN_apply]
  apply Complex.ext <;> simp [rnC, rnR]

/-! ## Round to nearest deletes everything below half a step -/

theorem rnR_eq_zero_of_lt {b : ℕ} {x : ℝ} (hx : |x| < 1 / 2 ^ b / 2) : rnR b x = 0 := by
  have h2 : (0 : ℝ) < 2 ^ b := by positivity
  have hlt : |x * 2 ^ b| < 1 / 2 := by
    rw [abs_mul, abs_of_pos h2]
    calc |x| * 2 ^ b < (1 / 2 ^ b / 2) * 2 ^ b := by
          exact mul_lt_mul_of_pos_right hx h2
      _ = 1 / 2 := by field_simp
  have : round (x * 2 ^ b) = 0 := by
    rw [round_eq_zero_iff]
    constructor
    · have := (abs_lt.mp hlt).1
      linarith
    · have := (abs_lt.mp hlt).2
      linarith
  unfold rnR
  rw [this]
  simp

/-- **The threshold.** An amplitude whose real and imaginary parts are both below half a
grid step is deleted. -/
theorem roundN_eq_zero_of_lt {b : ℕ} {ψ : State} {β : ModelBasis}
    (hre : |(ψ β).re| < 1 / 2 ^ b / 2) (him : |(ψ β).im| < 1 / 2 ^ b / 2) :
    roundN b ψ β = 0 := by
  rw [roundN_apply]
  apply Complex.ext
  · simpa [rnC] using rnR_eq_zero_of_lt hre
  · simpa [rnC] using rnR_eq_zero_of_lt him

/-! ## The rounded Shor run -/

/-- **The distribution of the round-to-nearest run**, with no renormalisation: it is the
ratio distribution of the exact run scaled by `λ` and rounded once. -/
theorem ratioProb_nearest_orderFindingIdeal (b a N : ℕ) (x y : ExtReg) (b0 : ModelBasis)
    (hb0 : mToNat x.active b0 = 0) (o : ℕ) :
    ∃ c : ℝ, 1 / 2 ^ b ≤ c ∧
      ratioProb x.active o (evalR (roundN b) (orderFindingIdeal qs a N x y) (ket b0))
        = ratioProb x.active o
            (roundN b (((c * Real.sqrt 2 ^ regSize x.active : ℝ) : ℂ)
              • evalG (orderFindingIdeal qs a N x y) (ket b0))) := by
  obtain ⟨c, hc, heq⟩ := evalR_nearest_orderFindingIdeal b a N x y b0 hb0
  exact ⟨c, hc, by rw [heq]⟩

/-- Every outcome probability of that run is a quotient of two natural numbers. -/
theorem ratioProb_nearest_rational (b a N : ℕ) (x y : ExtReg) (b0 : ModelBasis)
    (hb0 : mToNat x.active b0 = 0) (o : ℕ)
    (hne : evalR (roundN b) (orderFindingIdeal qs a N x y) (ket b0) ≠ 0) :
    ∃ p q : ℕ, 0 < q ∧
      ratioProb x.active o (evalR (roundN b) (orderFindingIdeal qs a N x y) (ket b0))
        = (p : ℝ) / (q : ℝ) := by
  obtain ⟨c, _, heq⟩ := evalR_nearest_orderFindingIdeal b a N x y b0 hb0
  have hgrid : OnGrid b (evalR (roundN b) (orderFindingIdeal qs a N x y) (ket b0)) := by
    rw [heq]
    exact roundN_onGrid _
  exact ratioProb_eq_div_nat hgrid hne x.active o

#print axioms ratioProb_smul
#print axioms ratioProb_eq_div_nat
#print axioms ratioProb_nearest_rational

end Precision
end Model
end Shor
