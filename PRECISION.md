# Shor's algorithm with finite-precision amplitudes

Branch `precision-floor`. Files: `ForShor/ShorVerification/Model/Precision/Truncation.lean` and `Relative.lean`.

Build: `lake build Precision`.

## The question

The rest of ForShor uses exact complex numbers for amplitudes. A physical machine may not hold an amplitude to infinite precision. This work asks one question. Does Shor's algorithm still work when every amplitude has only `b` bits?

The answer depends on the type of precision.

| Precision model | Result in Lean | Bits for RSA-2048 |
|---|---|---|
| **Absolute floor.** Every amplitude goes to the grid `2^-b · ℤ[i]` after each gate. Values below one grid step are lost. | Success probability is **exactly 0** when the exponent register has more than `2b` qubits. | `b ≥ 2048` |
| **Relative (floating point).** Every amplitude keeps `b` mantissa bits. The exponent is free. | Success probability is **at least half** of the exact bound. | `b = 25` at this circuit's gate count |

So "exact ℂ against finite bits" is the wrong split. The real split is absolute precision against relative precision. With an absolute floor of 500 bits, Shor stops at moduli of about 500 bits. With floating point, the number of bits grows only as `log₂` of the gate count.

## The model in both files

Both files use the concrete model of `Model/Standard/`. A state is a finite sum of basis kets with complex coefficients.

A rounded run applies the gate, then applies the rounding map. It does this after every gate. The constructor `seq` rounds after each half. The constructor `id` does not round. Every other constructor counts as one gate. This includes the high-level gates `QFT` and `idealCtrlModMul`.

This rule is generous to the machine. A machine that splits these gates into elementary gates rounds more often.

The Born rule reads probabilities from the rounded state as it is. The proof does not normalise that state again.

## Part A: an absolute floor kills Shor (`Truncation.lean`)

### Definitions

- `truncR b x` moves the real number `x` toward zero onto the grid `2^-b · ℤ`.
- `truncC b` applies `truncR b` to the real part and to the imaginary part.
- `roundState b` applies `truncC b` to every amplitude.
- `evalT b` is the rounded run with `roundState b`.

### Theorems

1. `evalT_H_reg_eq_zero`. Start a register of more than `2b` qubits at `|0…0⟩`. Apply the Hadamard layer `H_reg` with rounding after each Hadamard. The result is the zero vector.
   - After `k` Hadamards, no amplitude is larger than `2^(-k/2)` in its real or imaginary part.
   - When that bound falls below one grid step, the truncation sets every amplitude to zero.
   - Every gate maps zero to zero, so the state stays zero for the rest of the circuit.
2. `truncated_orderFindingIdeal_success_eq_zero` and `truncated_orderFindingApprox_success_eq_zero`. Both order-finding circuits in ForShor start with `H_reg` on the exponent register. So both succeed with probability exactly `0` when that register has more than `2b` qubits.
3. `card_support_le_of_onGrid`. This result is true for every rounding rule. A unit vector with all amplitudes on the grid has at most `4^b` nonzero amplitudes.

A worked example at `N = 15`, `a = 2`, `b = 1` shows that the hypotheses can all be true together.

### Limits of Part A

- **The rounding rule matters.** Truncation toward zero sends small amplitudes to zero. Round-to-nearest behaves differently. The value `2^-b / √2` rounds back up to `2^-b`. The amplitudes then stay at one grid step while their number doubles at each Hadamard. The norm grows like `2^(m/2 - b)`, so the state stops being a probability distribution. That is a different failure. Lean does not prove it here.
- **Theorem 3 alone does not make Shor fail.** One good outcome `o ≈ j·Q/r` with `gcd(j, r) = 1` gives the order `r` through continued fractions. A grid state that holds only that outcome would succeed. The failure comes from the dynamics of the real circuit, not from the support bound.
- **The semiclassical circuit is not covered.** The circuit in `Implementation/Readout/` uses one recycled control qubit. Its data register still holds about `2^t` amplitudes of size `2^(-t/2)` after `t` rounds. The same mechanism probably applies, but Lean does not prove it.

## Part B: floating point keeps Shor (`Relative.lean`)

### Definitions

- A rounding `R` has relative error `ε` when `‖R ψ - ψ‖ ≤ ε · ‖ψ‖` for every state `ψ`.
- `evalR R` is the rounded run with `R`. `nRound U` counts the rounding events in gate `U`.
- `flR b x` scales `x` by a power of two into `[1/2, 1)`, truncates the result to `b` bits, and scales back. The exponent has no limit.
- `roundF b` applies `flR b` to the real and imaginary part of every amplitude.

### Theorems

1. `evalR_dist`. After the rounded run of `U`, the state is within `((1 + ε)^nRound U - 1) · ‖ψ‖` of the exact state. Gates keep the norm, so the errors add. They do not multiply. `one_add_pow_sub_one_le` gives the simple form: the error is at most `2 · g · ε` while `g · ε ≤ 1/2`.
2. `roundF_relErr`. The map `roundF b` has relative error at most `2^(1-b)`.
3. `rounded_orderFindingIdeal_success_ge`. Use any rounding with relative error `ε`. Let `m` be the number of exponent qubits and `D = (1 + ε)^(2m+2) - 1`. The ideal circuit then succeeds with probability at least `κ / log(log₂ N + 1) - D · (2 + D)`. The ideal circuit has at most `2m + 2` rounding events (`nRound_orderFindingIdeal_le`).
4. `float_orderFindingIdeal_success_ge_half`. Use `b` mantissa bits. If `(2m + 2) · 2^(3-b) ≤ κ / (6 · log(log₂ N + 1))`, the success probability is at least `κ / (2 · log(log₂ N + 1))`. That is half of the exact bound in ForShor's `Shor_correct`.

### What the condition gives

The values below come from the condition in theorem 4. Python calculated them. Lean did not.

| Modulus size | Exponent qubits `m` | Mantissa bits `b` |
|---|---|---|
| 512 bits | 1025 | 23 |
| 1024 bits | 2049 | 24 |
| 2048 bits | 4097 | 25 |

### Limits of Part B

- **Gate count.** The count `2m + 2` treats each modular multiplication and the QFT as one gate. A real machine runs elementary gates. Theorem 1 is true for every `Gate`, so a finer circuit gets the same bound with a larger `g`. For example, `10^11` elementary gates would need about 49 bits by the same formula. That number is an estimate. The lowered `LowGate` language has its own evaluator, and these files do not cover it.
- **Exponent range.** The model lets the exponent grow without limit. The smallest amplitude in the circuit is about `2^(-m/2)`, so an exponent field of about `log₂ m` bits is probably sufficient. That is about 12 bits for RSA-2048. Lean does not prove this bound.

## Relation to known results

These notes come from memory. Check them against the papers before you cite them.

- Bernstein and Vazirani (1997) showed that `O(log T)` bits per gate are sufficient for a circuit of `T` gates. Part B is a result of this type for ForShor's circuit.
- Coppersmith (1994) showed that an approximate QFT, which drops very small rotations, is sufficient for Shor.
- Adleman, DeMarrais and Huang (1997) showed that rational or algebraic amplitudes give the same power as complex amplitudes.
- Tim Palmer's "rational quantum mechanics" (invariant set theory) puts a limit on the precision of amplitudes. As far as I know, it predicts a limit on the size of quantum computers. Part A gives the threshold for one model of that type.

ForShor's own `Shor_correct_approx_lowered` is also a precision result of the relative type. It uses about 105 extra work bits at 2048 bits.

## Possible next steps

1. A rounded evaluator for the `LowGate` language. This would replace the 49-bit estimate with a proof at the elementary-gate count.
2. A proof that about `log₂ m` exponent bits are sufficient.
3. The round-to-nearest model for Part A.
4. The semiclassical circuit for Part A.
