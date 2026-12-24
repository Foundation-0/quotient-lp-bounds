# When a partly known correlation matrix can be completed

Some correlations between variables are measured and others are not. A *completion* fills in the missing ones so that the result is a real correlation matrix: symmetric, with ones on the diagonal, and *positive semidefinite*, meaning `vᵀ X v ≥ 0` for every vector `v`. This library proves when a completion exists and gives short exact certificates when none does.

1. **Four variables in a cycle.** A polynomial test decides the question. It needs no square roots or angles, and it always finds a rational completion when one exists.
2. **Six variables in two known blocks.** There are examples where every five variables can be completed and all six cannot. For two families the exact limit is proved.
3. **Forced negative values.** Five observed correlations can all be positive while every completion makes the sixth one negative. Four variables are enough for this, three are not.

Everything is proved in Lean 4.37.1 over the rational numbers. Only the core library is used, with no external packages.

## How a certificate works

Take vectors `v` with weights `w ≥ 0` and add up `Z = ∑ w v vᵀ`. If `X` is positive semidefinite, the sum of all products `Z i j * X i j` is never negative. Call this sum the *pairing* of `Z` with `X`.

Now let `Z` be zero on every hidden cell. The pairing then uses observed cells only. If it is negative, no completion exists (`sos_dual_infeasibility`). The same number bounds how far the observed cells must move, and how much they must shrink towards zero, before a completion can exist (`dual_frob_and_shrinkage_bounds`).

`ExactTest.lean` proves that elimination with exact fractions decides whether a rational matrix is positive definite or semidefinite (`isPd_iff`, `isPsd_iff`). The Lean kernel runs this test on the numerical examples.

## How far the observed entries must move

Write `D = X - M` on the pairs we can change and count each pair once. Let `A` be the entries of the certificate on those pairs and `g = -⟨Z,M⟩ > 0`. Hölder’s inequality gives

```
g ≤ 2 Σ Aₑ Dₑ ≤ 2 min(‖A‖∞ ‖D‖₁, ‖A‖₁ ‖D‖∞)
g² ≤ 4 Σ Aₑ² Σ Dₑ²
```

The three norms measure the largest change, the sum of absolute changes and the Euclidean length. `Holder.elliptope` counts both entries of each pair. Averaging certificates over symmetries of the data preserves the pairing. By convexity, none of the three norms of the certificate increases (`Holder.average_pairing`, `Holder.reynolds`).

On the five cycle at `5/6`, the shift sends the last coordinate to the first and flips its sign. Averaging the five shifts leaves the pairing at `-55/81`. The lower bound on the sum rises from `11/96` to `55/468`, five times the bound on the largest change. The bound on the squared length rises from `121/43848` to `605/219024` (`Holder.c5_repair`).

The oracle compares the largest change bound to the distance to each uniform threshold. Squaring positive rational endpoints gives strict brackets for the ratio. In the last row the two diagonal blocks stay fixed.

| Data | Bound | Reference distance | Ratio |
| :--- | :--- | :--- | :--- |
| Four cycle | `1/24` | `3/4 - 1/√2` | 97.1% to 97.2% |
| Five cycle | `11/468` | `5/6 - (1+√5)/4` | 96.6% to 96.7% |
| Cyclic cross block, K₃,₃ minus a matching | `1/45` | `3/5 - 1/√3` | 98.1% to 98.2% |

## Cycles

The observed correlations run around a cycle and the chords are hidden.

| Statement | Lean name |
| :--- | :--- |
| Edges `a, b, c, d` in `[-1, 1]` can be completed exactly when `Φ ≥ 0` or `Δ ≥ 0` | `c4_completable_iff` |
| An explicit completion from one chord `x` with `x² < 1` | `c4_primal_cond_indep_psd` |
| The cycle `(r, r, r, -r)` can be completed exactly when `2r² ≤ 1` | `c4_frustrated_iff` |
| At `r = 3/4` all edges must shrink by a factor of at most `33/35` | `c4_frustrated_dual_family` |
| For `r ≥ 1/2`, three squares pair with the cycle `(r, r, r, r, -r)` to `-4r(r+1)(4r² - 2r - 1)` | `c5_chebyshev_sos_refutation` |
| At `r = 5/6` this pairing is `-55/81`, yet deleting any vertex leaves a completable matrix | `c5_drop_one_completable` |
| At `r = 4/5` five rational unit vectors give a completion | `c5_feasible_four_fifths` |

Here `Φ = 2 + 2abcd - a² - b² - c² - d²` and `Δ = 4(1-a²)(1-b²)(1-c²)(1-d²) - Φ²`.

## Two known blocks

The blocks `A` and `B` are known, and the cross block is partly observed. This happens in genetics, where correlation between variants is called linkage disequilibrium (LD). The Lean names use `cross_ld` for this case.

Let `u` and `v` be lists of vectors such that `∑ u vᵀ` is zero on every hidden cell. Every completion then satisfies `(∑ uᵀ M v)² ≤ (∑ uᵀ A u)(∑ vᵀ B v)`, where `M` holds the observed cells (`cross_ld_zero_sqrt_wall`). A certificate also gives a direction in which to move the observed cells, and the shortest step it allows (`cross_ld_per_locus_descent`).

The next examples have two blocks of three variables with correlation `ρ` inside each block. Three cross cells, one per row and column, are hidden. The observed cells form eight groups of three variables with all pairs observed (`clique_complete`).

| Cross cells | All small parts can be completed | The whole can be completed | Lean name |
| :--- | :--- | :--- | :--- |
| all `r` | every fully observed triple is positive definite when `2r² < 1 + ρ` | exactly when `3r` is between `-(2+ρ)` and `2+ρ` | `sym6_cliques_pd`, `sym6_completable_iff` |
| `r` and `-r` in cyclic order | every five variables when `0 ≤ ρ` and `9r² < 4(1-ρ)²` | exactly when `3r² ≤ (1-ρ)²` | `skew6_drop_one_completable`, `skew6_completable_iff` |

Both rows assume `-1/2 < ρ < 1`.

* `sym6_cross_ld_exact_gap` treats `ρ = 0, r = 7/10` and `ρ = 1/4, r = 39/50`. It also proves that for `r > (2+ρ)/3` the largest shrink factor is `(2+ρ)/(3r)` and the least squared distance is `6(r - (2+ρ)/3)²`. Both are attained.
* `skew6_all_5x5_local_vs_6x6_global` treats `ρ = 0, r = 3/5` and `ρ = 1/4, r = 9/20`. In both cases all six matrices of order five have positive definite completions and the full matrix has none.
* `toeplitz_ar1_hetero_bracket` uses two different blocks, with correlations `1/2, 1/4` and `3/5, 9/25` at distance one and two. The cyclic pattern works at `r = 7/25`. It fails for every `r ≥ 29/100`, although all eight triples are positive definite at `29/100`.

## Hidden correlations that must be negative

All observed values below are nonnegative. In a chain of four variables, `r` is the correlation at distance one, `e` at distance two, and the end pair is hidden.

| Statement | Lean name |
| :--- | :--- |
| Three variables: the product `ab` is always a valid nonnegative value | `n3_nonneg_always_completable` |
| Four variables: a value `y` works exactly when `(r+e)² ≤ (1+r)(1+y)` and `(r-e)² ≤ (1-r)(1-y)` | `band_psd_iff` |
| `r = 2/3, e = 0`: the hidden value is at most `-1/3`, attained | `mandatory_negativity_sharp_dim4` |
| `r = 2/3, e = 1/24`: the hidden value is at most `-11/64`, attained | `mandatory_negativity_sharp_dim4` |
| Two uncorrelated blocks of three, cross cells `3/5`: the hidden cells average at most `-1/5`, attained | `mandatory_negativity_sharp_dim4` |

## Check it yourself

`./check.sh` runs everything below. It needs Lean, Python 3 and no other package.

```sh
sha256sum -c SHA256SUMS
lake build
lake env lean Audit.lean
lake env leanchecker --fresh PsdCorrCompletion
python3 -I -B verify_psd_corr_completion.py
python3 -I -B test_planted_faults.py
```

* `lake build` treats every compiler warning as an error.
* `Audit.lean` reads all declarations from the compiled library: 179 theorems, 86 definitions and 950 declarations in total (including generated ones) in 8 modules. It prints the axioms of every theorem. It fails if one uses an axiom besides `propext`, `Classical.choice` and `Quot.sound`, if a count changes, or if a main statement no longer matches.
* `leanchecker --fresh` checks the library and everything it imports again with the Lean kernel.
* `verify_psd_corr_completion.py` checks the matrices and certificates again in exact fractions, without Lean. It runs 45 checks, and its output is the same under `-O` and `-W error`.
* `test_planted_faults.py` changes one constant, sign or weight at a time, 24 times in the Lean files and 13 times in the Python file. Each change must be rejected at the place it affects.

## Modules

| File | Content |
| :--- | :--- |
| `FiniteSums.lean`, `Core.lean` | Sums, matrices, completions, certificates and their bounds |
| `ExactTest.lean` | The exact test for positive definite and semidefinite matrices |
| `CycleElliptope.lean` | Cycles of length four and five |
| `CrossLdDuality.lean` | Two known blocks |
| `LocalGlobalObstructions.lean` | The examples of order six |
| `MandatoryNegativity.lean` | Forced negative values |

## Limits

* All entries are rational, and "no completion" means no rational completion. The certificate argument is the same over the real numbers, but only the rational version is stated in Lean.
* For the five cycle, failure is proved above the limit `4r² - 2r - 1 = 0`. Below it only `r = 4/5` is completed.
* For the two different blocks the exact limit is not found. It is between `7/25` and `29/100` for this pattern.
* The result for every five variables is proved for `ρ ≥ 0` only.

## Related work

The theory behind these results is classical and no claim of priority is made.

* Grone, Johnson, Sá and Wolkowicz (1984) proved that checking the fully observed groups is enough exactly when the graph of observed cells is chordal, meaning every cycle longer than three has a shortcut.
* Barrett, Johnson and Tarazaga (1993) gave the condition for a single cycle in terms of angles. Barrett, Johnson and Loewy (1996) and Laurent (1997, 2001) studied which graphs need only conditions on groups and cycles.
* Parrott (1978) solved the block completion problem for norms. The book by Bakonyi and Woerdeman (2011) covers the whole subject, including certificates by sums of squares.

This folder adds machine-checked proofs with rational numbers only, a form of the four cycle test that produces a rational completion, and explicit examples with exact limits. No systematic literature search was made for the two families of order six, so they may be known.
