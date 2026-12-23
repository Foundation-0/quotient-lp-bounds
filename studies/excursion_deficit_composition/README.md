# Deficit bounds that survive short losses

This study gives a small certificate for a cost bound on a large system. The bound may be wrong for a few steps in a row, as long as the number of such steps has a known limit `L`. The proofs are in Lean 4, and a Python script checks worked examples in exact fractions.

It extends `zeroSelfLoop_deficit_composition`, which this repository already uses. That theorem allows no wrong step at all. It is the case `L = 0` here.

## The idea in plain words

A search program guesses the remaining cost from each state. A guess is safe when it never drops by more than the cost of a step. Suppose it does drop too fast, but never more than `L` steps in a row.

Group the states into a few classes. Give each class one number per counter value `0, 1, ..., L`, where the counter says how many bad steps were just taken. If these numbers satisfy one inequality per class edge and counter value, they correct the guess for every path, however long.

If no such numbers exist, there is a short closed loop of class edges that loses value on every turn. That loop is the reason, and it can be checked by hand.

## What is proved

An edge weight is the step cost minus the drop in the guess, so a bad step has negative weight. Write `V` for the classes and `E` for the class edges.

| Lean theorem | Statement |
|---|---|
| `excursion_deficit_composition` | The corrected guess is a lower bound on the cost of every path to a goal whose bad runs have length at most `L` |
| `excursion_dichotomy` | Either the `L`-step program has a solution, or a refuting loop with at most `(L + 1) * \|V\|` edges exists |
| `infeasible_iff_short_refutingCycle` | The two cases exclude each other |
| `excursion_bound_attained` | When a solution exists, the least path weight is reached by an actual path |
| `uniformBound_iff_potential` | Over the integers or rationals, a bound for all path lengths exists exactly when the program has a solution |
| `refutingCycle_length_tight` | For every `L >= 1`, one class with two loops needs a refuting loop of `L + 1` edges |
| `zeroSelfLoop_deficit_composition` | The earlier theorem with its statement unchanged, derived from the case `L = 0` |

The program has at most `(L + 1) * |E|` inequalities. Neither the number of states nor the path length appears in it.

## Worked examples

**A dip of two steps.** The system has 32 states in 6 classes. Two steps in a row each lose `1/4`. The guess at the start is `4` and the true cost is `7/2`.

| `L` | Program | Bound on total weight | Covers the system |
|---:|---|---:|---|
| 0 | solvable | `0` | no |
| 1 | solvable | `-1/4` | no |
| 2 | solvable | `-1/2` | yes |
| 3 | solvable | `-3/4` | yes |
| 4 | solvable | `-1` | yes |
| 5 | no solution, loop of 8 edges with weight `-1/4` | none | yes |

At `L = 2` the corrected guess is `4 - 1/2 = 7/2`, which is the true cost. The same 25 inequalities serve versions with 302 and 3,002 states. For the 32-state system, paths from the start with 1 to 2,000 steps were checked, and the least weight stays `-1/2`.

Without the counter there is no certificate at all, because merging the two dip states creates a class loop of weight `-1/4`.

**A triangle with no bound.** Three edges have weights `-1, -1, 1`. At `L = 2` the program has no solution. Adding its three inequalities cancels every unknown and leaves `0 <= -1`. Each turn of the loop loses `1`.

## Limits

- **The loop bound is `(L + 1) * |V|`, not `|V|`.** In the dip example at `L = 5`, the shortest refuting loop has 8 edges and there are 6 classes. A loop of at most `|V|` edges is guaranteed in one case: when a path breaks the limit and `L + 1 >= |V|` (`long_excursion_closes_cycle`).
- **At `L = 0` the program always has a solution.** What can fail there is coverage: the system may take a bad step.
- **Two facts about the full system must be supplied.** Each step must lie over a class edge that is no heavier than the step allows, and bad runs must have length at most `L`. The example script checks both by reading every step, so that part does grow with the system.
- **A larger `L` is safer but weaker.** The bound can only get worse as `L` grows, and the program can stop having a solution.
- **The ingredients are classical.** Potentials and negative loops go back to shortest path theory, and counting with extra copies of the graph is standard. This study contributes the combined statement and its Lean proof.

## Check it

Lean 4.36.0, no other packages:

```sh
cd studies/excursion_deficit_composition/lean
lake build
lake env leanchecker --fresh ExcursionDeficit
lake env lean VerifyAxioms.lean
```

Python 3.10 or later, standard library only:

```sh
python3 -I -B studies/excursion_deficit_composition/verify_excursion_deficit.py
python3 -I -B -m unittest discover -s tests -p 'test_excursion_deficit_composition.py' -v
```

The script ends with `receipt_sha256 7da011a006dcc04f7d121c9a7dfc3ce55890908b6905b9349ad2a3e8701fdc52`.

[WHY_IT_WORKS.md](WHY_IT_WORKS.md) explains which assumptions matter and where the method stops. [AGENT_CONTEXT.md](AGENT_CONTEXT.md) lists definitions, conventions and file roles for people and programs that edit the code.
