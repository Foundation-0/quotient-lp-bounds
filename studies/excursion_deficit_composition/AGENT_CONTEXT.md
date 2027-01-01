# Context for editing this study

Read [README.md](README.md) first for the result. This page fixes the conventions that the Lean files and the Python script share.

## Definitions

| Name | Meaning |
|---|---|
| `Edge V K` | `(src, wt, dst)`. Parallel edges are allowed |
| `IsPotential E φ` | `φ dst <= φ src + wt` on every edge |
| `bump i w` | `i + 1` if `w < 0`, otherwise `0` |
| `LiftRel L E` | Edges on `V × {0..L}` that follow `bump` and never pass `L` |
| `ExcursionBounded L es` | Every run of consecutive negative edges in `es` has length at most `L` |
| `IsExcursionPotential L E φ` | `φ` is a potential on the lifted graph. This is the `L`-step program |
| `RefutingCycle L E u c` | `c` is closed at `u`, nonempty, of negative weight, and every repetition of it stays within `L` |
| `ProjectsTo step cost H κ E lab` | Each step `s -> s'` lies over an edge from `κ s` to `κ s'` with `wt <= cost - (H s - H s')` |

The corrected bound is `H s - φ (κ s, 0)`. The theorem needs `H g <= 0` and `0 <= φ (κ g, i)` for goals `g` and `i <= L`.

## Lean files

| File | Role |
|---|---|
| `Walk.lean` | Walks, pigeonhole, shortest walks, potential or negative loop on a finite graph |
| `Lift.lean` | The counter, the lifted graph, and the match between lifted and plain walks |
| `Dichotomy.lean` | The alternative for `L`-bounded walks, attained minimum, behaviour in `L` |
| `UniformBound.lean` | Equivalence with a uniform bound, using repeated loops |
| `Composition.lean` | The transition system theorem and the earlier theorem as `L = 0` |
| `Sharpness.lean` | The two-loop family that needs `L + 1` edges |
| `Examples.lean` | The dip and the triangle over `Rat`, checked by the kernel |

Weights live in any linearly ordered additive group. `UniformBound.lean` also assumes `NegArchimedean`: repeating a negative amount passes below any value. `Int` and `Rat` are shown to satisfy it.

The package uses core Lean only. `VerifyAxioms.lean` prints the axioms of 29 theorems. Allowed: `propext`, `Classical.choice`, `Quot.sound`.

## Python script

- The solver (`least_to`, `solve`) and the checkers (`check_*`) are separate. Checkers read certificates and never call the solver.
- `enumerate_least` lists walks one by one and does not use the lift. Random instances compare it with the program.
- `solve` returns `φ` with `-φ(v)` equal to the least weight of a lifted walk from `v` to a goal.
- Checks raise `CheckFailed`. There are no `assert` statements, so `-O` removes nothing. There are no floats.
- Output is deterministic. A change to any reported number changes `receipt_sha256`, which README.md quotes.

## Random sample

Seed `20261223`, 2,000 graphs with 1 to 3 classes and `L` from 0 to 2:

| Outcome | Count |
|---|---:|
| Program solvable, equal to the listed minimum | 1,577 |
| Program solvable, goal not reachable from the start | 276 |
| No solution, loop checked | 147 |
| Of those, loop longer than the number of classes | 63 |

## Easy mistakes

- Do not shorten the loop bound to `|V|`. `refutingCycle_length_tight` proves that false.
- Do not say that the program fails at `L = 0`. The zero function solves it (`zero_horizon_feasible`). Coverage fails.
- A loop made only of negative edges is not a refuting loop, since repeating it breaks every limit.
- The size claim is about the program. Checking `ProjectsTo` on a listed system reads every step.
