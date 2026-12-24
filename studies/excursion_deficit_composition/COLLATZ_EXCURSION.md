# The 3x+1 map inside the excursion program

## Overview

Take the shortcut Collatz map: an odd `n` goes to `(3n+1)/2`, an even `n` goes to `n/2`. Track only the residue of `n` modulo `2^k`. An odd step then plays the role of a "bad guess" step with negative weight `-log(3/2)`, and an even step has weight `log 2`. A run of consecutive odd steps is a run of trailing 1 bits, and it is exactly what the excursion program bounds by a cap `L`.

The question: can a "size times residue" potential certify that orbits come down, when runs of odd steps are capped at `L`?

**Answer: yes if and only if `L <= 1`.** For every cap `L >= 2` and every level `k`, the 3-edge cycle `-5 -> -7 -> -10 -> -5` (two odd steps, one even step, growth ratio 9/8) already defeats every such potential. A bounded gauge on the residue and run counter fails in the same way, even if the gauge may look at the whole history.

Two things this does not say. It is a specialization of one program inside another, not an isomorphism of theories. And it says nothing about whether the Collatz conjecture is true.

Corrections to the natural guesses:

1. The bound `(L+1)|V|` on refuting cycles is not violated by the orbit of `2^m - 1` with `m > L`. That orbit breaks the hypothesis that runs stay within `L`, so the theorem does not apply to it.
2. The run of 1s refutes no finite cap. Its loop is a negative cycle only when runs are uncapped.
3. The obstruction does not wait for `L` to go to infinity. It appears at `L = 2`.

A repair: also require at least `R` even steps after each run of at most `L` odd steps. A certificate then exists exactly when `3^L < 2^(L+R)`.

| L | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---|---|---|---|---|---|---|---|
| least R | 1 | 2 | 2 | 3 | 3 | 4 | 5 | 5 |

The repair table is checked in Python only, not in Lean.

## Technical receipts

Files:

- `lean/ExcursionDeficit/CollatzExcursion.lean` (imports `ExcursionDeficit.Dichotomy` from this study)
- `verify_collatz_excursion_isomorphism.py` (standard library, exact integers and fractions, no bare asserts)

The Lean file works over any ordered group and uses only `0 < r`, `r <= d`, `d < 2r` (that is `3 <= 2^2` and `2^3 < 3^2`). Logarithms are not formalized.

| Theorem | Content |
|---|---|
| `ones_run`, `ones_run_not_covered` | `2^m - 1` takes `m` odd steps, so for `m > L` its path is not `L`-bounded |
| `neg_one_loop`, `uncapped_infeasible` | the loop at `-1` makes the uncapped program infeasible at every level |
| `odd_cycle_never_refutes` | a cycle of odd steps alone never refutes a finite cap |
| `neg_five_refutes` | for `L >= 2` a 3-edge refuting cycle exists at every level |
| `feasible_iff_cap_le_one` | feasible if and only if `L <= 1` |
| `gauge_fails` | a positive integer gauge of (residue, run counter) rises within one odd-odd-even turn |
| `bounded_gauge_fails` | if `1 <= g <= B`, then for every window `W` some `n` has `n*g(n) < T^j(n)*g(T^j n)` for all `1 <= j <= W` |
| `isolated_odd_reaches_one` | an orbit with no two consecutive odd steps reaches 1 |

Reproduce, from `studies/excursion_deficit_composition/lean`:

```
lake build
lake env leanchecker --fresh ExcursionDeficit.CollatzExcursion
```

Then, from `studies/excursion_deficit_composition`, run the verifier in all three modes. The output is byte-identical:

```
python3 -I -B verify_collatz_excursion_isomorphism.py
python3 -I -O -B verify_collatz_excursion_isomorphism.py
python3 -I -B -W error verify_collatz_excursion_isomorphism.py
```

Results at submission: Lean 4.36.0, core only, no `sorry`, axioms at most `propext`, `Classical.choice`, `Quot.sound`; `lake build` succeeds; `leanchecker --fresh` passes; all three Python modes print `ALL CHECKS PASSED`.

Not covered: unbounded stopping times, gauges that are unbounded near every negative cycle, and potentials not of the form size times gauge.

Credit: the cycle `-5` with growth `(9/8)^m` and the link between parity words and rational cycles are classical (Terras, Lagarias). New here are the sharp threshold `L <= 1`, the identification with the excursion program, the bounded-window result, and their Lean proofs.

Stacking: this branch is based on the branch of the open pull request that adds `ExcursionDeficit` (#19) and must merge after it.
