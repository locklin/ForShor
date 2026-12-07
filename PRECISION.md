# Shor's algorithm with finite-precision amplitudes

Files: `ForShor/ShorVerification/Model/Precision/`.

Build: `lake build Precision`.

| File | Topic |
|---|---|
| `Truncation.lean` | Absolute floor, rounding toward zero |
| `Nearest.lean` | Absolute floor, rounding to nearest |
| `Relative.lean` | Floating point, high-level circuit |
| `Lowered.lean` | Floating point, lowered circuit at ForShor's gate count |
| `Underflow.lean` | Floating point with a bounded exponent |
| `Exact.lean` | Exact arithmetic in a countable field |
| `ExactRun.lean` | The field that the final state of Shor needs |
| `SchmidtRank.lean` | The entanglement that Shor needs |
| `Blocked.lean` | Shor's state is not a product of small blocks |
| `PhaseRes.lean` | Finite phase resolution bounds the modulus |
| `Ratio.lean` | Outcome probabilities without renormalisation |
| `PowTwo.lean` | The field when the order is a power of two |
| `Spectrum.lean` | The entanglement spectrum of Shor's state |
| `Semiclassical.lean` | Rounded evaluator and support bound for the readout circuit |
| `Orbit.lean` | When a readout round can halve the amplitudes |
| `Halving.lean` | Modulus bounds, and the halving of a readout round |
| `Decay.lean` | The decay carried through the branch tree |
| `Residues.lean` | Which residues the data register can hold |
| `Height.lean` | Bounded algebraic complexity of the amplitudes |
| `LowLocal.lean` | Every low gate acts only on its own registers |
| `LowUnderflow.lean` | Underflow along a lowered program |

Every theorem below depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`. No file contains `sorry`.

## The question

The rest of ForShor uses exact complex numbers for amplitudes. A physical machine may not hold an amplitude to infinite precision. This work asks one question. Does Shor's algorithm still work when every amplitude has only `b` bits?

The answer depends on the type of precision.

| Part | Precision model | Result in Lean | Bits for RSA-2048 |
|---|---|---|---|
| A | **Absolute floor, round toward zero.** Every amplitude goes to the grid `2^-b · ℤ[i]` after each gate. | Success probability is **exactly 0** when the exponent register has more than `2b` qubits. | `b ≥ 2048` |
| B | **Absolute floor, round to nearest.** | The run equals the exact run times a factor `λ`, rounded once at the end. Before the last gate, the outcome probabilities add up to **more than 1** when the exponent register has more than `2b` qubits. | `b ≥ 2048` |
| C | **Floating point.** Every amplitude keeps `b` mantissa bits. | Success probability is **at least half** of the exact bound. | `b = 25` at the high-level gate count |
| D | **Floating point, lowered circuit.** One rounding per elementary gate. | Success probability is **at least a quarter** of the exact bound. | About `(2 + ε) · log₂ n` bits. No exact number, because ForShor does not count the gates at 2048 bits in Lean. |
| E | **Floating point, bounded exponent.** Values below `2^-E` become zero. | Success probability is **at least half** of the exact bound. | `b = 26` and `E ≈ 3100`, a 12-bit exponent field |
| I | **Finite phase resolution.** The phases form a group of `k` elements. | The exact circuit needs `2^m ∣ k`, so `N² < k`. | A 500-bit phase resolution caps the modulus at about 250 bits |
| J | **Grid, read as ratios.** No renormalisation. | Outcome probabilities are exact quotients of natural numbers. The distribution itself is open. | Integer arithmetic only |
| M | **Bounded algebraic degree.** Amplitudes lie in a field of degree at most `d` over `ℚ`. | The exact circuit needs `2^(m-1) ≤ d`, so `N² < 2d`. | A degree of `2^4095` for a 2048-bit modulus |
| F | **Exact arithmetic.** No rounding. | Every amplitude of every ForShor circuit is an **algebraic number**. The final state of Shor needs exactly the field `ℚ(ω(2^m))`. `ℚ(i)` is **not** enough. | No rounding. Each amplitude has a closed form of `O(m)` bits. |

So "exact ℂ against finite bits" is the wrong split. The real split is absolute precision against relative precision.

- With an absolute floor of 500 bits, Shor stops at moduli of about 500 bits (Parts A and B).
- With floating point, the number of mantissa bits grows only as `log₂` of the gate count (Parts C and D). The exponent field needs only about `log₂` of the number of qubits (Part E).
- An exact run never needs a real number with an infinite expansion. It needs only algebraic numbers, each with a short exact description (Part F).

## How to find a theorem

Each item below names a Lean theorem in backticks. To read it, search for its name in the folder:

`grep -n "theorem evalR_dist" ForShor/ShorVerification/Model/Precision/*.lean`

The statement comes first, up to `:= by`. The proof follows. Each file starts with a comment block that explains its model and its results in plain language. The build checks every proof, so a successful `lake build Precision` means that Lean accepts every proof here.

## The common model

All files use the concrete model of `Model/Standard/`. A state is a finite sum of basis kets with complex coefficients.

A rounded run applies a gate, then applies a rounding map. It does this after every gate.

- In `Truncation`, `Nearest`, `Relative` and `Underflow`, the run uses the high-level `Gate` language. The constructor `seq` rounds after each half. The constructor `id` does not round. Every other constructor rounds once. This includes the high-level gates `QFT` and `idealCtrlModMul`. That rule is generous to the machine.
- In `Lowered`, the run uses the lowered `LowGate` language. A gate with cost `w` in ForShor's cost model gets `w` roundings. So a machine rounds once per elementary gate.

The Born rule reads probabilities from the rounded state as it is. The proofs do not normalise that state again.

## Part A: absolute floor, round toward zero (`Truncation.lean`)

`truncR b x` moves `x` toward zero onto the grid `2^-b · ℤ`. `evalT b` is the rounded run.

1. `evalT_H_reg_eq_zero`. Start a register of more than `2b` qubits at `|0…0⟩`. Apply the Hadamard layer `H_reg` with rounding after each Hadamard. The result is the zero vector. After `k` Hadamards, no amplitude part is larger than `2^(-k/2)`. Below one grid step, the truncation sets the amplitude to zero. Every gate maps zero to zero.
2. `truncated_orderFindingIdeal_success_eq_zero` and `truncated_orderFindingApprox_success_eq_zero`. Both order-finding circuits start with `H_reg`. So both succeed with probability exactly `0` when the exponent register has more than `2b` qubits.
3. `card_support_le_of_onGrid`. For every rounding rule, a unit vector with all amplitudes on the grid has at most `4^b` nonzero amplitudes.

Theorem 3 alone does not make Shor fail. One good outcome `o ≈ j·Q/r` with `gcd(j, r) = 1` gives the order `r`. A grid state that holds only that outcome would succeed. The failure comes from the dynamics of the real circuit.

## Part B: absolute floor, round to nearest (`Nearest.lean`)

`rnR b x` moves `x` to the nearest point of `2^-b · ℤ`.

1. `cube_H_reg`. After the rounded Hadamard layer on `m` qubits, all `2^m` register states have the same real amplitude `c`, with `c ≥ 2^-b`. The value `c / √2` is more than half a grid step, so it rounds back up to at least one grid step.
2. `norm_sq_before_IQFT_ge`. Next, the ideal circuit applies `X` and the exact modular multiplications. These gates are permutations of the basis. A permutation keeps a grid state on the grid, and the rounding does not change a grid state. So the squared norm of the state that enters the inverse QFT is at least `2^m / 4^b`.
3. `outcome_mass_before_IQFT_gt_one`. When `m > 2b`, the outcome probabilities of the exponent register in that state add up to more than 1. The machine state is then not a probability distribution.
4. `beforeIQFT_eq_smul`. More exactly, the state that enters the inverse QFT is `λ = c · √2^m` times the exact state at that point.
5. `evalR_nearest_orderFindingIdeal`. So the whole rounded run equals the exact run, multiplied by `λ`, and then rounded once to the nearest grid point.

Lean does not prove a statement about the final success probability in this model. The last rounding moves each amplitude by up to half a grid step. The exact output can have up to `2^m · r` nonzero amplitudes, so a bound from the norm alone is about `√r` times larger than the state.

A sketch follows. Lean does not prove it. In the exact output, a peak amplitude is about `1/r`. Multiplied by `λ`, it is about `c · 2^(m/2) / r`, which is at least about one grid step because `2^(m/2) > r`. So the peaks probably survive the last rounding, with a relative error of up to about `r / (2N)`. Most other amplitudes are smaller than half a grid step and round to zero. If this sketch is correct, round-to-nearest does not destroy the peaks. It multiplies all probabilities by about `λ²` and changes the peaks by a moderate amount.

## Part C: floating point (`Relative.lean`)

A rounding `R` has relative error `ε` when `‖R ψ - ψ‖ ≤ ε · ‖ψ‖` for every state. `roundF b` keeps `b` mantissa bits per real and imaginary part, with no limit on the exponent.

1. `evalR_dist`. After `g` roundings, the state is within `((1 + ε)^g - 1) · ‖ψ‖` of the exact state. Gates keep the norm, so the errors add. They do not multiply. While `g · ε ≤ 1/2`, this is at most `2 · g · ε` (`one_add_pow_sub_one_le`).
2. `roundF_relErr`. The map `roundF b` has relative error at most `2^(1-b)`.
3. `rounded_orderFindingIdeal_success_ge`. Let `m` be the number of exponent qubits and `D = (1 + ε)^(2m+2) - 1`. The ideal circuit succeeds with probability at least `κ / log(log₂ N + 1) - D · (2 + D)`.
4. `float_orderFindingIdeal_success_ge_half`. If `(2m + 2) · 2^(3-b) ≤ κ / (6 · log(log₂ N + 1))`, the success probability is at least half of the exact bound.

## Part D: floating point on the lowered circuit (`Lowered.lean`)

`evalRL M R` runs the lowered circuit. After a gate of cost `w` in cost model `M`, it applies `R` `w` times.

1. `evalRL_dist`. The rounded run is within `((1 + ε)^g - 1) · ‖ψ‖` of the exact run, where `g` is ForShor's gate count of the circuit.
2. `rounded_lowered_success_ge`. Use the hypotheses of ForShor's `Shor_correct_approx_lowered` at the precision `shorPrecision`. The rounded run succeeds with probability at least `κ / (2 · log(log₂ N + 1)) - D · (2 + D)`, with `D = (1 + ε)^g - 1`.
3. `float_lowered_success_ge_quarter`. If `g · 2^(3-b) ≤ κ / (6 · log(log₂ N + 1))`, the success probability is at least `κ / (4 · log(log₂ N + 1))`.
4. `float_lowered_success_asymptotic`. ForShor proves `g ≤ C · n^(2+ε)` for an admissible policy. With that bound, the condition `C · n^(2+ε) · 2^(3-b) ≤ κ / (6 · log(log₂ N + 1))` is sufficient for every `n ≥ n₀`. So about `(2 + ε) · log₂ n + log₂ log₂ n + const` mantissa bits are enough.

The constant `C` is not explicit. ForShor's `policy.json` says that its gate count at 2048 bits comes from Qualtran, not from Lean. So this part gives no number for RSA-2048.

## Part E: floating point with a bounded exponent (`Underflow.lean`)

`flE b E x` keeps `b` mantissa bits. It sets `x` to zero when `|x| < 2^-E`.

Underflow is an absolute error. Over a state with `s` nonzero amplitudes, it adds up to about `2^-E · √s`. So the proof needs a bound on `s`.

1. `roundE_err`. Let `φ` agree with the input outside a qubit set `Q`. Then `‖roundE b E φ - φ‖ ≤ 4 · 2^-b · ‖φ‖ + 2 · 2^-E · √(2^|Q|)`.
2. `localGate_orderFindingIdeal`. Every gate of the ideal circuit changes only qubits of the exponent register and the data register. For the inverse QFT, an inner-product argument gives this without the inverse matrix. So every state in the run has at most `2^(m+n)` nonzero amplitudes, with `n` the width of the data register.
3. `evalR_dist_local`. Errors of the form `ε · ‖φ‖ + δ` add up over `g` roundings to at most `((1 + ε)^g - 1) · ‖ψ‖ + g · (1 + ε)^g · δ`.
4. `underflow_orderFindingIdeal_success_ge_half`. Let `g = 2m + 2` and `L = log(log₂ N + 1)`. If `2g · 4 · 2^-b ≤ κ / (12 L)` and `2g · 2 · 2^-E · √(2^(m+n)) ≤ κ / (12 L)`, the success probability is at least half of the exact bound.

So the exponent floor must be about `E ≈ (m + n)/2 + log₂ g + 10`. The exponent field must hold numbers up to `E`, which takes about `log₂ E` bits.

## Part F: exact arithmetic in a countable field (`Exact.lean`)

Every angle in ForShor is a rational multiple of `π`, so every phase is a root of unity. The only other irrational number in a gate is `1/√2^w`, from `H` and the QFT.

1. `evalG_algebraic` and `evalLG_algebraic`. Every circuit of ForShor sends a basis state to a state whose amplitudes are all algebraic numbers. This is true in the high-level language and in the lowered language. This includes the circuits of `Shor_correct` and `Shor_correct_approx_lowered`. Inverse gates use the same inner-product argument as Part E.
2. `algebraic_countable`. The algebraic numbers are countable. So every amplitude of every exact run has a finite exact description.
3. `hadamard_not_gaussian_rational`. The amplitude `1/√2` of `H|0⟩` is not of the form `a + c·i` with rational `a` and `c`. So `ℚ` and `ℚ(i)` are not enough for the exact gates.
4. `sqrt_two_mem_of_hadamard` and `omega_mem_of_qft`. A field that holds the amplitudes of `H|0⟩` contains `√2`. A field that holds the amplitudes of the `w`-qubit QFT of `|1⟩` contains `ω(2^w) = exp(2πi/2^w)`.
5. `orderFindingIdeal_cyclotomic`. With `m ≥ 3` exponent qubits, every amplitude of the exact ideal run lies in the cyclotomic field `ℚ(ω(2^m))`. The proof writes `√2` as `ω(8) + ω(8)⁻¹`. By item 4, the exact inverse QFT on `m` qubits needs `ω(2^m)`, so this field is the smallest one for that gate.
6. `final_amplitude` (`ExactRun.lean`). At exponent outcome `o` and data value `s`, the amplitude of the exact final state is `(1/2^m) · Σ conj(ω(2^m))^(o·t)`, over the `t < 2^m` with `a^t mod N = s`.
7. `final_state_needs_omega` and `final_state_field` (`ExactRun.lean`). Let the order `r` not divide `2^m`. Then every field that holds the amplitudes of the exact final state contains `ω(2^m)`. With item 5, the final state of Shor needs exactly the field `ℚ(ω(2^m))`. This is a statement about the computation, not only about the gate.

The proof of item 7 compares two amplitudes at outcome `1`, for data values `a^k mod N` and `a^(k+1) mod N`. Both are geometric sums over one residue class modulo `r`. When the two classes have the same number of terms, the ratio of the amplitudes is `ω(2^m)⁻¹`. The geometric sum is not zero because `r` does not divide `2^m`. One of `k = 0` and `k = 1` always gives classes of equal size.

When `r` is a power of two, the amplitude at outcome `1` is zero, and the argument fails. Part K treats that case and shows the final state does live in a smaller field, namely `ℚ(ω(r))`.

### The cost of exactness

This part is a remark. Lean does not prove it.

Exact amplitudes are finite, and they are short. A final amplitude of the ideal run is a geometric series in `ω = ω(2^m)`:

`2^-m · Σ_j ω^(-(k+jr)o) = 2^-m · ω^(-ko) · (1 - ω^(-roJ)) / (1 - ω^(-ro))`

Here `J` is the number of terms. This closed form holds when `ω^(-ro) ≠ 1`. It needs only the integers `k`, `o`, `r`, `J` and `m`, which is `O(m)` bits. More generally, the circuit, the input and the basis state together determine every amplitude. So no exact amplitude needs a description longer than the circuit.

One format is long. The field `ℚ(ω(2^m))` has degree `2^(m-1)` over `ℚ`. In the coordinates `1, ω, ω², …, ω^(2^(m-1) - 1)`, the sum above can have about `2^m / r` nonzero rational coefficients. This length belongs to that format, not to the number.

So exact arithmetic does not need infinite bit strings or an exponential number of bits per amplitude. It needs a format that can hold algebraic numbers, such as closed forms or coordinates in a cyclotomic field. A general-purpose exact simulator that stores coordinates can still use exponential space. Floating point uses only logarithmic space per amplitude, and Parts C to E show that floating point is sufficient.

## Part G: entanglement (`SchmidtRank.lean`)

A state of two registers `x` and `y` is `Σ_{t,s} C[t,s] |t⟩|s⟩`. Its Schmidt rank across the cut between the registers is the rank of the coefficient matrix `C`. Rank `1` is a product state. Rank `k` needs `k` product terms, and the entanglement entropy across the cut is at most `log₂ k`. As I recall, Jozsa and Linden (2003) and Vidal (2003) showed that pure-state computations with small Schmidt ranks have efficient classical simulations.

1. `rank_powMatrix`. The 0/1 matrix `P[t,s] = [a^t mod N = s]` has rank exactly `r`. Each row has one `1`, in column `a^t mod N`, and these columns take exactly `r` values.
2. `coeff_preIQFT`. Before the inverse QFT, the coefficient matrix of the ideal run is `(1/√2^m) · P`.
3. `schmidtRank_preIQFT`. So the Schmidt rank of that state across the cut is exactly `r`.
4. `schmidtRank_final`. The inverse QFT acts on the exponent register only. It multiplies the coefficient matrix by the conjugate transpose of the unitary QFT matrix, which is invertible. So the final state also has Schmidt rank exactly `r`.

For RSA-2048, the order `r` is typically close to `N`. So Shor must hold up to about `log₂ r ≈ 2000` bits of entanglement between the two registers. If physics limits coherent entanglement below that scale, Shor fails at that scale.

`Spectrum.lean` gives the coefficients themselves, not only their number.

5. `probMeas_data_preIQFT`. Measuring the data register of the state before the inverse QFT returns `a^k mod N` with probability exactly `nClass Q r k / Q`. These numbers are the squared Schmidt coefficients across the cut.
6. `sum_probMeas_data`. They add up to `1` over the `r` values `k < r`. So no other data value carries any mass, which matches the rank of item 3.
7. `probMeas_data_near_uniform`. With `nClass_bounds`, each coefficient lies between `⌊Q/r⌋/Q` and `(⌊Q/r⌋+1)/Q`. So each is within one part in `Q` of `1/r`, and the spectrum is flat.

A flat spectrum of `r` values has entanglement entropy `log₂ r`. Writing that down needs a logarithm, which is the one real-valued object this folder otherwise keeps out of its statements. Items 5 to 7 are the part that rationals can express.

A high Schmidt rank across one cut does not make a state hard to simulate. For example, `n` Bell pairs that cross a cut give rank `2^n`, but each pair is a separate two-qubit block. So items 1 to 4 show what the circuit needs. They do not show that a classical simulation is hard. Part H addresses the simulation condition.

## Part H: Shor's state is not a product of small blocks (`Blocked.lean`)

As I recall, Jozsa and Linden (2003) showed this. Let a pure-state computation be, at every step, a product of blocks of at most `p` qubits each. Then a classical computer can simulate it efficiently. Part H shows that Shor's state is not of that form.

1. `blocked_gram_factor`. Let a state of two registers be a product over blocks. Then the reduced state of the first register is a product over the first-register parts of the blocks.
2. `gram_preIQFT_ne_zero`. Before the inverse QFT, the reduced state of the exponent register has a nonzero entry at `(t, t')` exactly when `a^t ≡ a^t' (mod N)`, so exactly when `t ≡ t' (mod r)`.
3. `card_classes_eq_prod`. Let an equivalence relation on bit strings be a product of relations on groups of bits. Then its number of classes is the product of the class counts of the groups.
4. `prime_dvd_le_of_factor`. So if "same residue mod `r`" is a product over groups of at most `p` bits, then `r = c₁ · c₂ · …` with each `c_j ≤ 2^p`. So every prime factor of `r` is at most `2^p`.
5. `shor_not_blocked`. Let Shor's state before the inverse QFT be a product over blocks with at most `p` exponent qubits each. Then every prime factor of `r` is at most `2^p`.

The blocks in item 5 can hold any number of data qubits. Only their exponent parts must be small. When `r` is a power of two, "same residue mod `r`" does split bit by bit, and the theorem allows this case. This matches the exception in Part F.

For RSA moduli, the order usually has a prime factor of hundreds of bits. This is a remark, and Lean does not prove it. If it holds, a product of blocks needs blocks with hundreds of exponent qubits. So Shor's state is outside the condition of the Jozsa–Linden simulation.

Item 5 is about the state before the inverse QFT, at one step of the computation. The Jozsa–Linden condition must hold at every step, so one bad step is sufficient to break it. Lean does not prove the simulation theorem itself.

## Part K: when the order is a power of two (`PowTwo.lean`)

Part F needs the order `r` not to divide `2^m`, and Part I inherits that condition. Part K settles the other case, and the answer is that the case is genuinely different.

1. `nClass_of_dvd`. When `r` divides `Q = 2^m`, every residue class has exactly `Q/r` elements.
2. `sum_class_pow` and `class_sum_eq_zero_of_ne_one`. The class sum factors as a power of `ζ^o` times a geometric sum in `ζ^(o·r)`. Over a full period that sum vanishes. The one exception is `ζ^(o·r) = 1`.
3. `dvd_of_pow_eq_one`. That exception happens exactly when `2^(m-s)` divides `o`, where `r = 2^s`.
4. `final_amplitude_mem_cyc_of_dvd`. So every amplitude of the exact final state lies in `ℚ(ω(2^s)) = ℚ(ω(r))`, a field of degree `r/2` instead of `2^(m-1)`.

**The two cases are exhaustive.** The divisors of `2^m` are exactly the powers of two up to `2^m`. So exactly one of two cases holds. Either `r` does not divide `2^m`: then Part F item 7 applies, and the state needs `ℚ(ω(2^m))`. Or `r = 2^s` with `s ≤ m`: then Part K applies, and the state lies in `ℚ(ω(r))`.

The algebraic obstruction of Part I therefore disappears when the order is a power of two. Such a machine can run the exact circuit at any modulus size, provided `r` divides `k`. So the bound `N² < k` is a statement about the generic case, not about every instance. A factoring algorithm cannot arrange this. The order is a property of `a` and `N`, and for an RSA modulus almost no base has an order that is a power of two. That last sentence is a remark, and Lean does not prove it.

## Part J: probabilities without renormalisation (`Ratio.lean`)

Part B leaves the state unnormalised: the round-to-nearest run is `λ` times the exact run, rounded once, and `λ ≠ 1`. Rescaling the state back to unit norm would divide grid points by the irrational `λ`, which leaves the grid at once. That move puts the continuum back into a theory built to avoid it. Part J takes the other route and reads the probability of an outcome as a ratio: the mass of that outcome over the total mass.

1. `ratioProb_smul`. The ratio does not change when the state is scaled by any nonzero complex number. So no state is ever renormalised, and no irrational factor is needed.
2. `sum_ratioProb`. The ratios over all outcomes of a register add up to `1`, for any nonzero state.
3. `norm_sq_grid_nat` and `probMeas_grid_nat`. On a grid state, the total mass and the mass of each outcome are natural numbers divided by `4^b`.
4. `ratioProb_eq_div_nat`. So every outcome probability is a quotient of two natural numbers. No real number is needed to state it or to store it.
5. `ratioProb_nearest_rational`. In particular, every outcome probability of the round-to-nearest run of the ideal circuit is such a quotient.
6. `roundN_eq_zero_of_lt`. Round to nearest deletes every amplitude whose real and imaginary parts are both below half a grid step. So the last rounding of Part B is a filter. In `λ · ψ` with `λ ≥ 2^-b · √2^m`, an amplitude survives only when `|ψ|` is at least about `2^(-m/2)`. Shor's peaks are about `1/r`, and `r < 2^(m/2)`, so the peaks survive and most of the rest is deleted.

So a machine whose amplitudes lie on the grid can report exact outcome probabilities with integer arithmetic alone. The cost is that the total mass drifts from `1`, which Part B measures: above `2b` qubits it exceeds `1`. The drift is unobservable, because every observable probability is a ratio.

What is still open is the distribution itself. A bound on how far the surviving mass moves needs the size of each amplitude of the exact output, not just its norm. `nClass_bounds` in `Blocked.lean` is one ingredient. The residue classes differ in size by at most one. So the Schmidt spectrum of Part G is flat, and the entanglement entropy is `log₂ r` minus a negligible amount.

## Part M: bounded algebraic complexity (`Height.lean`)

Part I bounds the phases a machine can hold. Part M bounds the amplitudes themselves: a machine can hold an algebraic number, but only one of bounded algebraic complexity.

"Bounded height" has two halves. A bound on the denominators says the amplitudes lie in `(1/D) · ℤ[i]`, which is the grid of Parts A and B and is settled there. The new half is the **degree**: how many rational coefficients an amplitude needs. So the model here is that every amplitude lies in a field of degree at most `d` over `ℚ`.

1. `totient_two_pow`. `φ(2^m) = 2^(m-1)`.
2. `two_pow_le_finrank`. A field containing `ω(2^m)` has degree at least `2^(m-1)` over `ℚ`. The exact final state puts `ω(2^m)` in the amplitude field, by Part F item 7.
3. `shor_degree_bound`. So `2^(m-1) ≤ d`.
4. `shor_modulus_bound_of_degree`. Hence `N² < 2d`.

A machine that holds algebraic numbers of degree at most `d` therefore runs the exact circuit only for moduli below about `√(2d)`. A 2048-bit modulus needs degree at least `2^4095`. As in Part I the obstruction is algebraic, with no error term: it is a statement about which field the amplitudes generate.

As in Part F the order `r` must not divide `2^m`. Part K is the other case, and there the amplitudes lie in `ℚ(ω(r))`, of degree `r/2`, so the bound reads `r ≤ 2d` instead, which is far weaker.

## Part I: finite phase resolution (`PhaseRes.lean`)

Parts A to E put a grid on the amplitudes and then bound an error. Part I asks a question with no error bound and no real number in it. Let the phases a machine can hold form a finite group. Every root of unity among its amplitudes is then a `k`-th root of unity, for a single `k`. How large can the modulus be?

1. `PhaseLimited F k`. Every root of unity in the field `F` is a `k`-th root of unity.
2. `dvd_of_phaseLimited`. A primitive `N`-th root of unity in such a field forces `N ∣ k`.
3. `qft_needs_phase_resolution`. By Part F item 4, the exact `w`-qubit QFT of `|1⟩` puts `ω(2^w)` in the amplitude field. So `2^w ∣ k`.
4. `shor_needs_phase_resolution`. By Part F item 7, the exact final state of the ideal circuit does the same with `ω(2^m)`. So `2^m ∣ k`, when the order `r` does not divide `2^m`.
5. `shor_phase_resolution_bound` and `shor_modulus_bound`. So `2^m ≤ k`, and ForShor's size condition `N² < 2^m` gives `N² < k`.

The obstruction is algebraic, not numerical. A primitive `2^m`-th root of unity either is a `k`-th root of unity or is not. No norm, no error term and no real number appears in the hypothesis or the conclusion. A machine with 500 bits of phase resolution, `k = 2^500`, runs the exact circuit only for `m ≤ 500`, which is moduli below about 250 bits.

Part K shows that the condition on `r` is needed: when the order is a power of two, there is no such bound. Two further limits. The bound is on the exact circuit. A machine that rounds its phases belongs to Parts A to E instead. Also, `PhaseLimited` is a hypothesis about a physical theory. Lean does not prove that any particular field satisfies it, because that is the cyclotomic containment theorem and this file does not need it.

## The numbers

Python calculated these values from the conditions above. Lean did not. An `n`-bit modulus has `m = 2n + 1` exponent qubits and `n + 1` data qubits.

| Modulus | `b` (Part C) | `b` (Part E) | `E` (Part E) | Exponent field |
|---|---|---|---|---|
| 512 bits | 23 | 24 | 792 | 10 bits |
| 1024 bits | 24 | 25 | 1561 | 11 bits |
| 2048 bits | 25 | 26 | 3098 | 12 bits |

## Part L: the semiclassical circuit (`Semiclassical.lean`)

ForShor also proves a semiclassical circuit (`Implementation/Readout/`). It uses one recycled control qubit, a measurement and reset in every round, and a phase that depends on the record of past outcomes. Its state is a family of unnormalised branches, one per record, and the branches are never normalised again. So no other part of this folder applies to it. In particular it has no `H_reg` layer for Part A to kill.

1. `evalMR`. The `MGate` evaluator with a rounding applied after every step: after a unitary gate, after a feed-forward phase, and after each measure-and-reset.
2. `evalMR_zero_of`. An all-zero family stays all zero, so once every branch dies it stays dead.
3. `MInCube` and `mInCube_readoutRounds`. Every branch of the rounded run stays supported on basis states that agree with the input outside the data register and the control qubit.
4. `card_support_semiclassicalIdeal_le`. So every branch has at most `2^(n+1)` nonzero amplitudes, with `n` the width of the data register.

Item 4 is what a precision argument needs. Take a branch of norm `λ` spread over at most `2^(n+1)` basis states. It has an amplitude of at least `λ / 2^((n+1)/2)`. An absolute floor compares that quantity against its grid step.

`Halving.lean` supplies the decay of a single round. The right invariant is a bound on the **modulus** of each amplitude, not on its real and imaginary parts separately. A diagonal phase moves size between the two parts, so it raises a part-wise bound by `√2`, and the round's second Hadamard raises it by another `√2`. Those cancel the `1/√2` of the first Hadamard, which is why a part-wise bound gives no decay at all.

9. `hadamard_apply`. The pointwise action of a Hadamard, with no freshness assumption: `(H_q ψ)(γ)` is `(ψ(γ[q:=0]) ± ψ(γ[q:=1]))/√2`, with the sign given by `γ q`.
10. `AmpAbs` and its closure lemmas. A modulus bound survives truncation, permutations, diagonal phases and filtering.
11. `QDisjoint` and `ampAbs_hadamard_of_qDisjoint`. A Hadamard on qubit `q` divides a modulus bound by `√2` whenever at most one of the two values of `q` carries an amplitude. `Fresh.qDisjoint` covers the first Hadamard of a round, because the control is fresh after the previous reset. Part L item 6 covers the second, because by then the two values of the control carry `ψ` and `a^(2^t) · ψ`.
12. `ampAbs_round`. So one round takes a modulus bound `M` to `M/2`.

**The criterion.** A ket starts at `M = 1`, so `M ≤ 2^-t` after `t` rounds, for as long as the disjointness of item 6 holds. That is about `log₂ r` rounds, after which `M` sits at about `1/r` and the halving stops. Truncation toward zero deletes an amplitude once its parts fall below `2^-b`, and a modulus bound below `2^-b` is enough. So the floor kills every branch when the order exceeds about `2^b`.

That criterion names the order, not the width of a register, so it differs in kind from Part A's `m > 2b` for the coherent circuit. For an RSA modulus the order is typically close to `N`, so any `b` below about `log₂ N` is fatal.

`Decay.lean` carries that through the branch tree of `evalMR`.

13. `fresh_measureResetBranch`. A reset leaves the control at zero, so the next round's first Hadamard again acts on a fresh qubit. This is what makes the induction close.
14. `ampAbs_round_branch`. One round on one branch, from `M` to `M / 2`.
15. `ampAbs_readoutRounds`. After `t` rounds every branch is bounded by `M / 2^t`, and its control is fresh. The induction relates round `t + 1` at record `rec` to round `t` at `rec.dropLast`, which is also the record the round's feed-forward angle uses.
16. `truncated_readoutRounds_eq_zero`. So under truncation toward zero, every branch of the run is exactly the zero vector once `M / 2^t` falls below `2^-b`.

Item 15 takes the per-round disjointness as a hypothesis, `RoundDisjoint`. That is the honest division of labour: the induction is proved, and `Orbit.lean` is what discharges the hypothesis for a concrete circuit.

`Residues.lean` discharges that hypothesis.

17. `DataIn` and `SliceIn`. The residues the data register can hold, the second split by the value of the control qubit.
18. `sliceIn_qDisjoint`. Disjoint slices make the control `QDisjoint`, which is what the halving consumes.
19. `dataIn_hadamard`, `sliceIn_idealCtrlModMul`, `dataIn_hadamard_of_sliceIn`, `dataIn_measureResetBranch`. The transfer lemmas. A Hadamard on the control leaves the data alone. The controlled multiplication keeps the `c = 0` slice and multiplies the `c = 1` slice. The second Hadamard turns the two slices into a single union. The measurement and reset leave the data alone.
20. `dataIn_readoutRounds`. So the whole run keeps `DataIn (S t)`, where `S (j+1) = S j ∪ mult j · S j`.
21. `roundDisjoint_of_dataIn`. Hence `RoundDisjoint` holds, given only that each `S j` is disjoint from its image under `mult j`.
22. `truncated_modMulRounds_eq_zero`. **Part L with no hypothesis about the state left.** Under truncation to `b` bits, every branch of the rounded run is exactly zero once the amplitude bound halves past one grid step. The only remaining input is the arithmetic disjointness of the data sets, which `Orbit.lean` supplies.

Step 19 needs the multiplication's guard to hold, so every `S j` must consist of residues below `N`. That is a hypothesis of items 20 to 22.

23. `expSet` and `expMult`. The concrete family: `expSet a N m j = {a^(k · 2^(m-j)) mod N : k < 2^j}`, and `expMult a N m j = a^(2^(m-1-j)) mod N`, which are what ForShor's readout builds.
24. `expSet_succ`. The recursion holds for `j < m`: round `j` splits the even multiples from the odd ones. It fails for `j ≥ m`, which is why items 20 to 22 take the recursion only for `j < t`.
25. `expSet_disjoint` and `coprime_expMult`. The disjointness comes from `pow_mod_ne_of_msb`, and the multiplier is coprime to `N`.
26. `truncated_semiclassical_eq_zero`. **Part L for ForShor's own circuit.** Take truncation to `b` bits. Then every branch of the rounded semiclassical readout is exactly zero. This needs the amplitude bound to halve past one grid step, and the odd part of the order to be at least `2^t`.

So Part L is closed. One hypothesis remains, and the argument needs it rather than assumes it. The odd part of `r` is at least `2^t`, which is the regime where the halving runs at all. There is no parity hypothesis on `r`.

Proving the halving per round needs the supports of `ψ` and of `a^(2^j) · ψ` to be disjoint. A maximum-amplitude bound alone gives no decay: the second Hadamard of a round can raise an amplitude by `√2`, and the projector only deletes.

`Orbit.lean` supplies that disjointness.

5. `pow_mod_inj_below_ord`. Exponents below the order give distinct residues.
6. `pow_mod_ne_of_lt_pow` and `orbitPrefix_disjoint`. After `t` rounds the data register holds the residues `{a^e mod N : e < 2^t}`. The next round multiplies by `a^(2^t)`, which shifts every exponent by `2^t`. Those two sets are disjoint while `2^(t+1) ≤ r`. So each amplitude is halved rather than combined.
7. `orbitPrefix_card`. While `2^t ≤ r`, the support has exactly `2^t` members, so it doubles every round until the orbit wraps.
8. `pow_two_pow_mod_eq_one_iff`. The multiplier of round `j` is the identity exactly when `r` divides `2^j`. For an order that is not a power of two this never happens, which is the same dividing condition as Part K.

**The order of the multipliers matters.** ForShor's readout uses `a^(2^(m-1-j))`, so the most significant exponent bit comes first. After `t` rounds the accumulated exponents are `{k · 2^(m-t) : k < 2^t}`, and round `t` shifts them by `2^(m-1-t)`. Items 6 and 7 are stated for the increasing order and do not apply to that circuit.

The difference is real, not just a matter of restating. Writing `D = 2^(m-1-t)`, a collision needs `r ∣ D · (2k - 2k' - 1)`. The **odd part** of `r` divides `r` and is coprime to `D`, so it divides `2k - 2k' - 1`. That number is odd, so it is not zero, and its size is below `2^(t+1)`. So an odd part of at least `2^(t+1)` rules the collision out. `pow_mod_ne_of_msb_oddPart` is that statement.

The hypothesis names the odd part of `r`, not `r` itself. That matters for real moduli: for an RSA modulus `N = pq` the order divides `lcm(p-1, q-1)`, which is even, so a hypothesis on `r` itself would often be unusable. `pow_mod_ne_of_msb` is the special case for an odd order, where the odd part is `r`.

Disjointness of *subsets* does not follow from the multiplier moving every residue. With `r = 3` and support `{1, a}`, multiplying by `a` gives `{a, a²}`, which still meets the support at `a`. That is why items 6 and 7 are stated for the exponent ranges the circuit actually builds, and not for arbitrary subsets of the orbit.

## Relation to known results

These notes come from memory. Check them against the papers before you cite them.

- Bernstein and Vazirani (1997) showed that `O(log T)` bits per gate are sufficient for a circuit of `T` gates. Parts C to E are results of this type for ForShor's circuits.
- Coppersmith (1994) showed that an approximate QFT, which drops very small rotations, is sufficient for Shor.
- Adleman, DeMarrais and Huang (1997) showed that rational or algebraic amplitudes give the same power as complex amplitudes. Part F is the exact counterpart for ForShor's circuits.
- Tim Palmer's "rational quantum mechanics" (invariant set theory) puts a limit on the precision of amplitudes. As far as I know, it predicts a limit on the size of quantum computers. Parts A and B give the threshold for two models of that type.

ForShor's own `Shor_correct_approx_lowered` is also a precision result of the relative type. It uses about 105 extra work bits at 2048 bits.

## Possible next steps

1. A statement about the final outcome distribution with round-to-nearest (Part B). Read the probability of outcome `o` as the ratio of `Σ_s |C[o,s]|²` to the total mass, with no renormalisation of the state. Every grid amplitude is `(p + qi)/2^b` with `p` and `q` integers. So the ratio is an exact rational, and no real number enters. Part J provides that framework, proved. What remains is the size of each Fourier peak of the exact output, from ForShor's estimates in `Shor_correct`. Those are `private`, so they have to be re-derived first. That is the hard half.
2. A bounded exponent on the lowered circuit. Both halves are now proved. `LowLocal.lean` does the locality: every one of the fourteen `LowGate` constructors acts only on its own registers, and `LocalLow` lifts that to programs. `LowUnderflow.lean` does the error bookkeeping. `iterate_dist_local` carries an error of the form `ε‖φ‖ + δ` across `w` roundings in a row. `evalRL_dist_local` then carries it along a whole lowered program, with `gateCount M U` roundings per primitive. What remains is only the circuit-level input: a qubit set for the lowered Shor program, and the number of basis states its cube admits. ForShor's `lowerGate_reach_named` bounds the reach of `Policy.lowerGate` by the high-level gate's `qubitSupport`, so that set comes from the development rather than from new work.
3. An exact gate count at 2048 bits in Lean. This would turn Part D into a number.
4. The entropy as a number (Part G items 5 to 7 give the full spectrum). All that remains is a definition of entropy, which needs a logarithm.
