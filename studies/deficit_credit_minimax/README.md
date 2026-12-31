# How to stop a controller from being baited

This study asks how well a simple controller can do when an adversary decides which of its risky steps pay off. It gives exact worst-case ratios for two controllers, a floor that no causal controller can beat, and Lean 4 proofs that use no outside library.

## The idea in plain words

There are three possible moves: safe, full fast, and a cheaper probe. The safe move costs 1 and makes 1 unit of progress. The fast move costs more, say `7/4`. It may make up to 4 units of progress, or only 1. You learn which after you have paid. An adversary decides.

If you always move fast, the adversary makes every fast move fail. You pay `7/4` per unit of progress, forever.

**A streak counter seems like the fix.** After 4 failures in a row, move safely for `R` steps. A single success resets the count to zero.

**The adversary baits it.** It lets you fail 3 times, gives you one small success, and repeats. The count goes 1, 2, 3, 0, 1, 2, 3, 0. It never reaches 4, so the safe period never starts. You pay 7 for every 5 units, a ratio of `7/5`. Making the safe period longer changes nothing, because you never enter it.

**A leaky bucket fixes this.** Keep a running deficit. A failure adds what it cost you, `3/4`. A success subtracts only what it earned, so a small success no longer wipes out three failures.

When the deficit reaches a threshold, move safely for `R` steps, then try one cheap probe that costs `5/4`. If the probe fails, start another safe period. If it succeeds, return to fast mode with the bucket still almost full, so that one more failure sends you back.

While you are in fast mode, your total loss is never more than the rise of the bucket. A loop returns the bucket to its old level, so no loop inside fast mode can lose anything. No bait works.

**One loss remains, and nobody can avoid it.** To find out whether fast moves pay off again, you must try one. The adversary makes every try fail.

If you try at least once in every `R + 1` steps, you lose at least `1/4` in every `R + 1` steps. The ratio is therefore at least

```
1 + 1/(4R + 4)
```

for every controller that tries this often and cannot see the future, however much memory it has. The leaky bucket reaches this number exactly: `37/36` for `R = 8` and `69/68` for `R = 16`.

## Two corrections found on the way

**The formula needs fast steps that are not too expensive.** Let a step take `q` ticks when safe, `q + F` when fast and `q + P` when probing. The exact worst case of the leaky bucket, re-entering one below the threshold `D`, is

```
1 + max( P/(R+1), (P + F - q)/(R+3) ) / q
```

The first term is a failed probe after each safe period. The second is a good probe followed by one failed fast step. The first is the larger exactly when `F (R+1) <= q (R+1) + 2P`.

With `q = 4` and `P = 1` this holds for every `R` when `F <= 4` and fails for every `R >= 2` when `F >= 5`. For `F = 5` and `R = 8` the exact ratio is `23/22`, not `37/36`, for the leaky bucket, and no re-entry level repairs it. This does not make the universal floor unattainable by other controllers.

**Re-entry at `D - 1` is optimal, but it is not the only sharp choice.** At the original weights `D - 2` also reaches the floor, for every `R`. `D - 3` does so only if `R <= 4` or `D = 3`. Anything lower fails.

## Terms

- **Excess**: ticks spent beyond `q` per unit of progress.
- **Guaranteed ratio** `r`: some constant `C` satisfies `cost <= r * progress + C` for every input of every length.
- **Exact worst-case ratio**: a guaranteed ratio such that nothing smaller is guaranteed.
- **Potential**: a number for each state such that no step has more reduced cost than the rise of that number. Reduced cost is ticks minus `q r` per unit of progress.

The comparison is always with the safe move, which costs 1 per unit. It is not a comparison with the best choice in hindsight.

## What is proved

Parameters are arbitrary natural numbers subject to the conditions shown. Costs `(q + F)/q` and `(q + P)/q` cover every pair of rational costs of at least 1. All ratios are rational numbers. Names are in the namespace `DeficitCredit`, and those marked (M) are in `DeficitCredit.Machine`.

### The streak counter (`StreakReset`)

| Lean theorem | Statement |
|---|---|
| `bait_never_cools` | For every `L >= 1` and every `R`, the word `0^(L-1) 1`, repeated any number of times, never leaves fast mode |
| `bait_cost` | On that word the cost is exactly `L (q + F) / (q (L + 1))` times the progress |
| `streak_ge_bait` | For every `R`, no smaller ratio is guaranteed |
| `streak_worstRatio` | The exact worst case is `1 + max( P/(R+1), (L F - q)/(L+1) ) / q` |
| `streak_worstRatio_bait` | Once the bait is the worse term, a longer cooldown leaves the ratio unchanged |

### The leaky bucket (`Automaton`, `Entry`)

| Lean theorem | Statement |
|---|---|
| `deficit_potential` | The explicit potential: `d` in fast mode, `D - 1 + F - lam - lam r` in cooldown step `r`, and the same with `r = R` at the probe |
| `deficit_cost_le` | For every input of every length and every entry level, `cost <= (1 + lam/q) * progress + (D - 1 + F)/q`, for every `lam` that satisfies two linear conditions |
| `no_bait_loop` | A loop inside fast mode costs at most 1 per unit of progress |
| `deficit_worstRatio` | For all `D, R >= 1` and entry `D - 1`, the exact worst case is the formula with two terms given above |
| `entry_pred_optimal` | Any ratio guaranteed by some entry level is also guaranteed by `D - 1`, for all weights |
| `slack_entry` | Any entry level within `q - F + 2 lam` of `D - 1` is as good |
| `sharp_entry_iff` | At the original weights, entry `e` reaches the floor exactly when `D <= e + 2`, or `D = e + 3` and (`D = 3` or `R <= 4`) |

### The floor for every controller (`Minimax`)

A controller is any state type, finite or infinite, with a mode for each state and a next state for each outcome. The mode is fixed before the outcome is seen.

| Lean theorem | Statement |
|---|---|
| `floor_le` (M) | If at most `R` safe steps ever follow each other and every other step costs at least `m` extra ticks, no ratio below `1 + m / (q (R + 1))` is guaranteed |
| `floor_le_of_recovers` (M) | The same floor holds if the controller learns nothing from safe steps and always tries a fast step within `R + 1` steps of a good stream |
| `minimax_value` | The leaky bucket is in this class and has exactly this worst case, provided `0 < P <= F` and `F (R+1) <= q (R+1) + 2P` |
| `deficit_reaches_floor_iff` | For the leaky bucket with entry `D - 1`, that last condition is necessary as well as sufficient |
| `minimax_std` | At the original weights the floor is `1 + 1/(4R + 4)` for all `D, R >= 1` |
| `burst_price` (M) | Staying fast through `b` failures forces the additive constant to be at least `b (F - lam)/q` |
| `tolerates_burst`, `good_recovers` | The leaky bucket stays fast through `b` failures while `b F < D`, and `R + 1` good outcomes bring it back to fast mode from any state |

Some limit on safe periods is needed. The controller that always moves safely has ratio 1 (`alwaysSafe_guarantees`) and never gains anything.

The adversary behind the floor plays one fixed input, all failures, against every controller.

### Potentials and loops (`Duality`)

`PROOF.md` section 1 lifts a function `h` with `h(u) - h(v) <= w(u, v)` from a quotient graph to a concrete system. The potential here is such a function, with edge length `ratio * progress - cost`. These lengths may be negative, unlike the costs in `PROOF.md`.

| Lean theorem | Statement |
|---|---|
| `duality` (M) | With finitely many reachable states, three statements agree: the ratio is guaranteed, a potential exists, and no reachable loop has positive reduced cost |
| `exists_potential_of_bound` (M) | A bound for all inputs gives a potential, also with infinitely many states |
| `lipschitz_lift` (M) | The inequality of `PROOF.md` section 1 holds on the quotient and lifts to any system that maps onto it |
| `histories_quotient` (M) | Every controller is a quotient of the tree of its input histories |
| `deficit_primal_dual` | For the leaky bucket, the potential above and an explicit loop with reduced cost exactly 0 certify the same ratio, so there is no gap |
| `deficit_worst_word` | Repeating that loop costs exactly the worst-case ratio per unit of progress, on every repetition |

## Exact examples

At the original weights: safe `1`, probe `5/4`, fast `7/4`.

| Controller | Exact worst case | Lean theorem |
|---|---|---|
| Always fast | `7/4` | `alwaysFast_std` |
| Streak counter, `L = 4`, any `R >= 1` | `7/5` | `streak_std` |
| Leaky bucket, `R = 8`, any `D >= 1`, entry `D - 1` | `37/36` | `deficit_std_eight` |
| Leaky bucket, `R = 16`, any `D >= 1`, entry `D - 1` | `69/68` | `deficit_std_sixteen` |
| Leaky bucket, `R = 8`, entry `D - 2` | guarantees `37/36` | `entry_two_below` |
| Leaky bucket, `R = 8`, entry `D - 3`, `D >= 4` | does not guarantee `37/36` | `entry_three_below` |
| Fast step `9/4`, `R = 8`, entry `D - 1` | `23/22` | `wide_std` |

## Limits

- **The baseline is the safe move.** Nothing is claimed against the best choice in hindsight.
- **Only the worst case is treated.** Average speed under random outcomes is not covered.
- **Controllers are deterministic.** The all-failures input does not depend on the controller, so the same count applies to each run of a randomized one. That remark is not formalized.
- **The full list of sharp entry levels is proved only at the original weights.** For other weights, `slack_entry` gives a sufficient condition.

## What is classical and what is added

Leaky buckets, the link between potentials and loops without positive weight, and the counting argument behind the floor are standard. The parts worked out here are the exact formulas for both controllers in all parameters, the condition on fast steps, the list of sharp entry levels, and the formal proofs. No literature search was made, so no priority is claimed.

## Check it

Lean 4.36.0, no other packages:

```sh
cd studies/deficit_credit_minimax/lean
lake build
lake env leanchecker --fresh DeficitCredit
lake env lean Audit.lean
```

`Audit.lean` reads every declaration from the compiled library and fails if any of them uses an axiom other than `propext`, `Classical.choice` and `Quot.sound`. A `sorry` or a `native_decide` makes it fail.
