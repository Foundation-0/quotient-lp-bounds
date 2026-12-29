# Complementary-Cap Presolver and CUT Certificates for Projected Swap Tariffs

This study adds an exact rational presolver for linear programs and constructive cut-cone certificates for projected swap-array lower bounds. Everything runs in pure Python with `fractions.Fraction`, no floats, no external solvers. The presolver detects when a multi-column row matches its box minimum exactly and substitutes the forced coordinates, with a replayable Farkas certificate for each elimination.

## What the presolver does

Given `max c.x + offset` subject to `Ax <= b, x >= 0`, the presolver scans for rows where every coordinate sits at its strongest available singleton bound and the row total equals its right-hand side. When that happens, every variable in the row is forced to a fixed value.

The certificate records the row and the positive multipliers that sum to zero, so an independent checker can replay the proof without trusting the detection code.

Substitution preserves the objective value of every feasible point, not just the optimum. A lift map recovers the original coordinates. The solver checks the actual optimum both before and after.

One scan, proof generation, replay and substitution take expected linear time in the explicit input size. Detection is sufficient and incomplete: it performs no general inference of missing cover inequalities.

### When the squeeze is sound

With subadditivity alone, the valid squeeze is `B <= z <= sum x_i <= sum b_i = B` where `b_i = D w_i`. Every nonnegative slack `b_i - x_i` is zero. The opposite squeeze, with `x_i >= b_i` and `z <= B`, requires `sum x_i <= z`. Subadditivity gives the other direction.

A counterexample with unit weights: `(x_1, x_2, z) = (3/2, 1, 2)` obeys all proposed lower marginals, the upper total, subadditivity and total equality. Adding `x_1 <= 3/2` and maximizing `x_1` gives `3/2`. An invalid substitution would give 1. The lower-marginal implication fails under subadditivity alone; it needs the complementary-cap hypothesis.

### Optional ordered-path pass

For inputs that supply an ordered metric path, an optional pass derives upper bounds on all chords by adding triangle and shorter-path inequalities. Each extra row is a sum of two earlier rows with both parent IDs recorded. This uses O(k^2) additions on the complete k-point metric and supplies the result to the same checker.

## Results

### Exact agreement

The general simplex matched 27/27 optima before and after presolve across 23 distinct input models. The native network study matched 4/4 against the repository's own synthesizer and independent checker, including three overlapping inputs. Ten simplex comparisons eliminated variables.

### Projected swap tariffs

All nine projected SwapArrayLowerBound optima for n = 2, 3, 4 at gamma = 1/2, 3/4, 1 are realized explicitly inside the cut cone CUT with zero pentagonal violations. For n = 2, gamma = 1 the value is 2/5 and d_11 = 4/5. For n = 3, 4 the six optima are irrational; the proofs use rational polynomial identities, rational root isolation and rational LP witnesses enclosing each value.

Each certificate includes a primal cut decomposition and a dual multiplier proof. The dual replay expands multipliers against the original inequalities with no symmetry restriction. Every pair coefficient cancels identically as a polynomial.

An independent all-cut packing LP recovers the decomposition or produces a separating hyperplane.

### Timing

The best measured result is 15.78x on a 12-point metric instance with a supplied ordered path, where the path pass fixes all chords before simplex. The same instance without the path pass takes 0.06x the baseline speed because basic substitution increases negative right-hand sides and adds phase-I work.

### Negative scope

The three bundled generic benchmarks had zero eliminations. The presolver found no tight complementary-cap blocks in any of them. Blind application without block structure costs 0.06x. The rule is opt-in for model builders supplying tight covers or explicit path structure.

## Files

| File | Purpose |
|---|---|
| `complementary_cap_presolve.py` | Detection, certificate replay, substitution, lift |
| `exact_lp.py` | Two-phase exact rational simplex with dual checking |
| `cut6_tariff_cert.py` | Projected tariff certificates, CUT membership, mass formula |
| `benchmarks.py` | Input builders, repository adapter, timing harness |
| `verify_complementary_cap_tariff.py` | Standalone verifier, rebuilds CERTIFICATES.json in memory |
| `check.sh` | R4 3/3 byte-identical replay under three Python modes |
| `CERTIFICATES.json` | Proof bundle (regenerated and byte-compared) |
| `BENCHMARK.tsv` | Recorded simplex measurements |
| `NATIVE.tsv` | Recorded native network measurements |

## Reproduce

```sh
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1
./check.sh
python3 -I -B benchmarks.py
python3 -I -B benchmarks.py --native
```

Set `QUOTIENT_LP_REPO` to override repository discovery. The adapter searches ancestor directories for `certificate.json` and `verify_independent.py`.

## What is not proved

- Detection is incomplete. Missing cover inequalities are not inferred.

- The bundled generic benchmarks show no speedup. Default use is unsupported.

- The lower-marginal implication requires the complementary-cap hypothesis, not subadditivity alone.

- No uniqueness of MET completions or extension to arbitrary Stock protocols is claimed.

- Timing ratios are machine-specific observations, excluded from deterministic proof output.
