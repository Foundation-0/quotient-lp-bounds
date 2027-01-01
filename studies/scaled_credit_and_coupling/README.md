# Debt counters, reweighted distributions, renewal rates, block matrices and skew steps

Five small groups of exact theorems over the rational numbers, proved in Lean 4 with no outside library. Each group is independent of the others.

## The ideas in plain words

**1. How to limit your losses when an adversary decides what pays off.** At each step you choose a width `k`. Width `0` is the safe step: it costs 1 and gains 1. A step of width `k` costs more the larger `k` is, and gains between 1 and `k + 1`. The adversary picks the gain after you commit.

Keep a running debt. Add what a step cost beyond the safe price and subtract what it earned. When the debt reaches a ceiling, take `R` safe steps, then return with the debt one below the ceiling.

That alone is not enough, because a wide step taken near the ceiling can overshoot it by a lot. The remedy is a simple rule: the closer you are to the ceiling, the narrower the step. With this rule the worst case is as good as it can be for any player that cannot see the future, whatever the costs are.

**2. How much can a distribution move when its weights are changed?** Suppose every weight is multiplied by some factor between `1/r` and `r`, and the weights are then scaled to sum to 1. The total variation between the old and the new distribution is at most `(r - 1)/(r + 1)`, and this value is reached.

**3. When is a longer attempt worth it?** An attempt of length `k` stops at its first failure. Longer attempts gain more, but each extra unit gains less than the one before. The gain per cost rises, then falls. A fixed charge for making any attempt can make length 1 a loss while length 2 is a win.

**4. What does the best linear prediction leave over?** The error of any linear prediction is the error of the best one plus a square. Predicting from more data never leaves more over, and the exact difference is a product of three matrices.

**5. What happens to a small change after many steps?** A step that shrinks everything makes the change fade. A pure rotation keeps it. A step of the form `1 + h K` with `K` skew looks like a rotation, but it stretches, so the change grows.

## Corrections found on the way

These statements were expected at the start and turned out to need a change.

- **The two-sided bound is `(r - 1)/(r + 1)`, not `(r^2 - 1)/(r^2 + 1)`.** If each weight changes by a factor between `1/r` and `r`, two weights can move apart by `r^2`. The larger formula is true, but for `r > 1` it is never reached (`two_sided_lt_coarse`). The largest total variation for a spread `s` is `(sqrt(s) - 1)/(sqrt(s) + 1)`, and `s = r^2` gives the smaller formula.
- **The one-sided bound is smaller still.** If each weight changes by a factor between `1` and `r`, then `(r - 1)/(r + 1)` is true but never reached for `r > 1` (`one_sided_lt`). The exact condition on the total variation `t` is `(1 + t)^2 <= r (1 - t)^2`.
- **The two-outcome inequality needs `r^2` for equality.** The rise `r^2 p/(r^2 p + 1 - p) - p` equals `(r - 1)/(r + 1)` exactly at `p = 1/(r + 1)`. With `r` in place of `r^2`, the rise at that point is only half of the bound (`two_point_single_value`).
- **A longer cooldown does matter for very short cooldowns.** The streak counter with limit 4 and width 4 has worst case `8/5` for every `R >= 3`. For `R = 1` it is `9/5`, and for `R = 2` it is `5/3`.
- **The best length need not be unique.** With `p = 1/2`, base cost 1, marginal cost `1/5` and no overhead, lengths 1 and 2 tie.
- **A fixed width can reach the floor**, but only if it is the least width (`fixed_reaches_iff`).
- **The matrix identity needs `GAB` to be the transpose of `GBA`.** Symmetry of `GAA` is not enough (`pythagorean_needs_symmetry`).
- **The step `1 + h K` stretches `v` only if `h` and `K v` are both nonzero** (`euler_expands_iff`).

## What is proved

Names are in the namespace `ScaledCreditCoupling`. All numbers are rational and all sizes are arbitrary unless stated.

### Debt counters (`Game`, `MultiWidthCredit`)

Parameters are natural numbers `A, q, R, D, low >= 1` and `E >= 0`. A step of width `k >= 1` costs `(q + E + A k)/q` and gains `a + 1`, where the adversary picks `a` from `0` to `k`. The debt becomes `max(0, d + E + A k - q a)`. The envelope is `min(high, low + (D - 1 - d)/A)`, rounded down.

A ratio `r` is guaranteed if some constant `c` satisfies `cost <= r * gain + c` for every finite sequence. The worst-case ratio is the least guaranteed one. The floor is `1 + (E + A low)/(q (R + 1))`.

| Lean theorem | Statement |
|---|---|
| `Setup.settle_eq` | The debt update used in the proofs is the formula above |
| `Setup.le_safeCap_iff` | The envelope allows `k` exactly when `k <= high` and `d + A k <= D - 1 + A low` |
| `Setup.safe_cost_le` | Under the envelope every finite sequence obeys the floor ratio, with an explicit constant |
| `Setup.safe_loop_le` | Every loop obeys the floor ratio with no constant |
| `Setup.safe_worstRatio` | The worst case under the envelope is exactly the floor, with no condition linking `E, A, q, R` |
| `Player.floor_le` | No causal player guarantees less, if its active widths are at least `low` and at most `R` safe steps follow each other. The state may be infinite |
| `Setup.minimax_value` | Both halves together, for every rule that picks widths under the envelope, even from the whole history |
| `Setup.entry_width_forced` | Any other cap that reaches the floor allows only the least width at debt `D - 1` |
| `Setup.fixed_worstRatio` | One fixed width `k` gives exactly `1 + (E + A k)/(q (R + 1))` |

### Exact worst cases (`Separation`)

Here `q = 4`, `E = 0`, `A = 1`, `R = 8`, unless stated.

| Rule | Exact worst case | Lean theorem |
|---|---|---|
| Width 4 for ever | `2` | `constant_four` |
| Streak counter, limit 4, width 4, any `R >= 3` | `8/5` | `streak_eight_fifths` |
| Width up by one on a gain, down by one on a failure, any `R >= 1` | `5/4` | `stepwise_worstRatio` |
| Debt counter, fixed width 4 | `10/9` | `fixed_four` |
| Envelope for `D = 12`, exceeded by one unit at debt 8 only | `23/22` | `breach_worstRatio` |
| Envelope, any `D >= 1`, any greatest width | `37/36` | `safe_std` |
| `A = 5`, `D = 15`: envelope with widths 1 to 3 | `41/36` | `steep_separation` |
| `A = 5`, `D = 15`: fixed width 2, fixed width 3 | `23/18`, `17/12` | `steep_separation` |

### Reweighted distributions and couplings (`CouplingTVBound`)

| Lean theorem | Statement |
|---|---|
| `two_point_bound`, `two_point_eq_iff` | The two-outcome inequality with `r^2`, and its single equality case for `r > 1` |
| `tv_allowed` | If no two ratios `v i / w i` differ by a factor above `s`, then `(1 + t)^2 <= s (1 - t)^2` |
| `tv_two_sided` | Factors between `1/r` and `r` give `t <= (r - 1)/(r + 1)`, for every number of outcomes |
| `two_sided_range` | The values that occur are exactly the rationals from `0` to `(r - 1)/(r + 1)` |
| `one_sided_range` | Factors between `1` and `s`: the values that occur are exactly the `t` in `[0, 1)` with `(1 + t)^2 <= s (1 - t)^2` |
| `two_sided_witness` | Weights `(1, r)` and `(r, 1)` give equality |
| `eq_of_excess_zero`, `coupling_identity` | Keep `i` with chance `min(1, q i / p i)`, otherwise draw from the normalized positive part of `q - p`. The result has distribution exactly `q` |
| `IsCoupling.diag_le`, `maximal_isCoupling`, `maximal_diag` | No coupling agrees with chance above `1 - t`, and an explicit one reaches it |
| `lead_stable`, `lead_sharp` | A lead above `2 eps` survives every change of size at most `eps`. A lead of `2 eps` or less can be removed |

### Renewal rates (`RenewalUnimodality`)

The mean gain is `N k = 1 + p + ... + p^k` with `0 < p < 1`. The cost is `C 0 = c0` and `C k = c0 + eta + c1 k`. Let `g k = C k p^(k+1) - c1 N k`, which has the sign of the change of `N/C` from `k` to `k + 1`.

| Lean theorem | Statement |
|---|---|
| `Renewal.g_succ_sub` | `g (k+1) - g k = -C (k+1) (1 - p) p^(k+1)` for `k >= 1` |
| `Renewal.unimodal` | The rate rises strictly up to some `m`, does not rise from `m` to `m + 1`, and then falls strictly |
| `Renewal.beats_zero_iff`, `Renewal.breakEven_concave` | Length `k` beats length 0 exactly when `eta` is below a threshold, which is strictly concave in `k` |
| `Renewal.no_jump_without_overhead` | If `eta = 0` and some length beats 0, then length 1 does |
| `Renewal.jump_values` | With `eta = 1/2`: rates `1`, `64/65`, `28/25` at lengths 0, 1, 2, and the best length is 3 |
| `Renewal.ratio_of_means` | Mean successes divided by mean trials is exactly `p` |
| `Renewal.mean_of_ratios_lt`, `Renewal.ratio_example` | The mean of successes divided by trials is strictly below `p` for `k >= 2`. At `p = 3/4`, `k = 3` it is `39/64` |

### Block matrices (`Matrix`, `SchurBlock`)

| Lean theorem | Statement |
|---|---|
| `pythagorean` | The error of any `W` is the Schur complement plus `(W - W*) GAA (W - W*)^T` |
| `trace_error_ge`, `trace_error_eq_iff` | For weights `L^T L` and `GAA = R^T R`, the error is least at `W*`, with equality exactly when `L (W - W*) R^T = 0` |
| `ThreeBlocks.nested`, `nested_schur_inverse` | `S(C given A) - S(C given A, B) = S(CB given A) V S(BC given A)`, where `V` is the inverse of `S(B given A)` or any generalized inverse |
| `ThreeBlocks.monotone` | This difference is positive semidefinite |
| `SchurExample.drop_nonsingular`, `SchurExample.drop_singular` | Exact traces `358/27` and `269/135` |
| `SchurExample.four_errors`, `SchurExample.rank_one_ge` | Errors `2 < 3 < 11 < 87` for four choices of `W`. `3` is the least error of any matrix of rank at most one |
| `SchurExample.weight_matters` | Two choices of rank one change places when the weight changes |

### Skew steps (`SkewSymRollout`)

| Lean theorem | Statement |
|---|---|
| `euler_normSq` | For skew `K`, the squared length of `(1 + h K) v` is that of `v` plus `h^2` times that of `K v` |
| `cayley_exists`, `cayley_unique`, `IsCayley.normSq` | `(1 - h K) C = 1 + h K` has exactly one solution `C` for every size and every `h`, and it keeps every length |
| `Skew.trace_diagonal`, `Skew.diagonal_distance` | `tr(D K) = 0` for diagonal `D`, and no diagonal matrix is closer to `1 + K` than the identity |
| `effect_shrink`, `effect_cayley`, `effect_euler` | The squared effect of leaving out one step, after `m` more steps: it fades, stays, or grows |
| `effect_ratio`, `effect_ratio_four` | At step size `1/2` in the plane, the ratio of growing to fading effect is `5^m`, which is `625` for `m = 4` |
| `three_way` | Three steps that move a vector by the same distance `14/25` have strictly ordered effects for every `m >= 1` |

## Limits

- **The baseline for costs is the safe step.** Nothing is claimed against the best choice in hindsight, or about average costs.
- **Players are deterministic.**
- **Everything is rational.** For a spread `s` that is not a square, the largest total variation is irrational. The theorem describes the rational values below it.
- **Positive semidefinite weights are given as `L^T L`.** That every such rational matrix has this form is not proved.
- **The growth formula `effect_euler` assumes that `K` scales all lengths equally.** For any other skew `K`, `effect_euler_ge` shows only that the effect does not fade.
- **No literature search was made.** Most of the ingredients are classical, and no priority is claimed.

## Check it

Lean 4.36.0, no other packages:

```sh
cd studies/scaled_credit_and_coupling
sha256sum -c SHA256SUMS
lake build
lake env leanchecker --fresh ScaledCreditCoupling
lake env lean Audit.lean
```

`Audit.lean` reads every declaration from the compiled library and fails if any of them is an axiom or uses one other than `propext`, `Classical.choice` and `Quot.sound`. A planted `sorry`, `axiom` or `native_decide` makes it fail. The other two commands do not reject a `sorry`, so run all of them.
