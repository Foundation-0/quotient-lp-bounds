# Mixing two balanced tables: exact cycle obstructions, thresholds and ranks

This folder is a self-contained Lean 4 project with no external library. It studies what happens when two balanced tables of numbers are combined, either by adding them or by taking the larger entry. It gives exact conditions, exact thresholds and exact counterexamples. All numbers are rational.

## Plain-English overview

### Balance, and how mixing breaks it

Take a table with a number for every ordered pair of points. Walk around a loop and multiply the entries you pass. Then walk the same loop backwards and multiply again. The table is *balanced* if the two products agree on every loop.

The simplest way to build a balanced table is to start with a symmetric one, where `i` to `j` equals `j` to `i`, and divide each row by its own positive number. That row number is a *gauge*. It cancels around every loop.

Now combine two such tables. Each has its own gauge, and the gauges need not agree. The mixture can then favour one direction around a loop. The *discrepancy* of a loop measures by how much.

There are two natural ways to combine tables:

- **Add them.** This is the ordinary world of positive numbers.
- **Take the larger entry**, and replace products by sums. This is the *max-plus* or *tropical* world. It is what remains of the ordinary one when every entry is a power `q^a` and `q` is very large.

### The two worlds agree on "always balanced"

Going around a loop of length `k` gives a forward list of `k` numbers and a backward list. The mixture is balanced at **every** mixing ratio exactly when one list is a rearrangement of the other. This holds in both worlds, with the same lists. There are `k!` ways to rearrange, so the balanced configurations form `k!` flat pieces: 6 for a triangle, 24 for a square, 120 for a pentagon.

### They can disagree at a finite base

Suppose the max-plus discrepancy is a positive whole number `d`. Does the ordinary mixture lean the same way? For large `q`, yes. The exact condition for all loops of length `k` is

```
q^d >= 2^(k-1) - 1
```

Below that, some loop goes the wrong way. For a triangle with `d = 1`, base 3 is always enough and base 2 is not: one explicit triangle has ordinary ratio `81/88`, below one, at base 2 and `196/183`, above one, at base 3.

### The direction can flip several times

As the mixing ratio changes, a loop may lean forward, then backward, then forward again. With two tables and a loop of length `k`, the direction flips at most `k - 2` times, and this is reached for every `k >= 3`. With three tables on a triangle, a straight path of mixtures can flip three times and a quadratic path six times. Both are the largest possible numbers for such paths.

### How many balanced tables do you need?

This depends sharply on what is allowed.

| Way of combining | Tables needed |
|---|---|
| Larger entry of two tables, for any table with zero diagonal and no positive entry | 2 always suffice |
| Sum, with any positive gauges | 2 always suffice for positive tables |
| Weighted average, each table with rows adding to one | sometimes 3 |

The last row is a real gap. In a weighted average of two such tables, every directed triangle has an edge whose forward entry exceeds its backward entry by at most `1/2`. Explicit tables on three and four points have all three differences equal to `5367/10000`. They need three tables, although two are enough once the gauges are free.

### One table never argues in circles, two can

Let every point rank the *other* points by the size of its entries. In one balanced table, there is never a loop in which each point prefers the next one to the previous one. With two tables there can be one. On four points, all four triangles can have such a loop at once. In fact two tables realize every choice of rankings of the other points, ties included. The entry of a point for itself is not controlled, so nothing is said about rankings that include it.

## Terms

- **Gauge**: one number per row. It is subtracted from the row in max-plus form, and divides the row in ordinary form.
- **Detailed balance** (`DB`): some positive row weights `w` make `w i * A i j` symmetric.
- **Stochastic** (`Stoch`): nonnegative entries, each row adding to one.
- **Hinge**: `z₊ = max(0, z)`.
- **Curl** of `W` on `i, j, k`: `(W i j - W j i) + (W j k - W k j) + (W k i - W i k)`.
- **Cycle data**: with gauge differences `α` and score differences `σ` around a loop, `x_i = σ_i + α_i` and `y_i = σ_i + α_{i+1}`. The two lists always have equal sums.
- **Gap**: `Σ (λ + x_i)₊ - Σ (λ + y_i)₊`, the max-plus discrepancy when the second table is shifted by `λ`.
- **Flips**: strict sign changes along increasing rational sample points. No real numbers are used.

## Theorem index

Names are in the namespace `GrandBraid`. Sizes are arbitrary and finite unless a row says otherwise.

### Cycle data and the max-plus mixture

| Lean theorem | File | Statement |
|---|---|---|
| `gap_eq_hinges` | `TropicalMix` | The discrepancy of the mixture on any closed walk is the hinge difference above |
| `inverse_zero_gauge`, `inverse_unique_mod_shift` | `CycleData` | Any two lists with equal sums come from gauges and scores. These are unique up to adding a constant to the gauges and subtracting it from the scores |
| `multiplicative_inverse` | `CycleData` | The same for positive lists with equal products, without logarithms |
| `skew_exact_iff_zeroCurl`, `DB_iff_triangles` | `CycleData` | On complete tables, triangles decide balance |
| `gap_zero_tails` | `TropicalMix` | The gap is zero below all knots and above all knots |
| `trapezoids_eq_area`, `area_eq_signed_sum` | `TropicalMix` | The area under the gap is `(Σ x² - Σ y²) / 2 = Σ σ_i (α_i - α_{i+1})` |
| `gap_all_iff_perm` | `TropicalMix` | The gap is zero for every `λ` exactly when `x` is a rearrangement of `y` |

The area is an exact trapezoid sum over any grid containing all knots. `gap_affine_between` proves that the gap is affine between knots, so no real integral is needed.

### From max-plus to ordinary sums

| Lean theorem | File | Statement |
|---|---|---|
| `overlap_sandwich`, `cycle_sandwich` | `Tropicalization` | If `b > 0` edges carry both tables, the ordinary ratio lies strictly between `2^(-b) q^Δ` and `2^b q^Δ`. If `b = 0` it equals `q^Δ` |
| `sparse_all_iff_offset_zero_perm` | `Tropicalization` | With unshared edges, balance at every shift means zero offset and equal shared lists |
| `linProd_all_iff_perm`, `tropical_iff_ordinary` | `Poly`, `Tropicalization` | The ordinary condition for all ratios is the same rearrangement condition |
| `tests_suffice`, `two_tests_insufficient` | `Poly`, `ChiralityFlip` | `k - 1` distinct nonzero parameters decide all of them. For a square, two do not |
| `dense_pref_lift` | `Tropicalization` | A strict max-plus preference cycle of integer tables survives at every base `q >= 2`, and rules out a potential under any positive row weights |
| `sparse_pref_lift`, `sparse_tie` | `Tropicalization` | With missing entries it survives for `q > 2`. Base 2 can give an exact tie |
| `separate_normalization_reverses` | `Tropicalization` | Normalizing the two summands separately can reverse a preference, by `-8/287` |

### The sharp threshold

| Lean theorem | File | Statement |
|---|---|---|
| `sharp_threshold` | `SharpBound` | For `k >= 2`, `d >= 1`, `q > 1`: every pair of integer lists of length `k` with equal sums and gap `d` has ratio above one **if and only if** `2^(k-1) - 1 <= q^d` |
| `failure_family` | `SharpBound` | Below the threshold, a failing pair with gap exactly `d` exists |
| `sandwich_optimal` | `SharpBound` | No constant below `2^k` works in the sandwich for all gaps, in either direction |
| `base_two_fails`, `least_base_triangle` | `SharpBound` | Lists `(3, 3, -1)` and `(5, 0, 0)`: `81/88` at base 2, `196/183` at base 3. Three is the least integer base for triangles with gap 1 |

### Strata and shared edges

| Lean theorem | File | Statement |
|---|---|---|
| `compatible_iff_union` | `Strata` | The always-balanced set is the union of the `k!` spaces `x_i = y_{π(i)}` |
| `stratum_dim`, `stratum_incomparable` | `Strata` | Each has dimension `k + 1` in `2k` variables, so codimension `k - 1`. None contains another |
| `strata_count`, `strata_345`, `orbit_counts` | `Strata` | `k!` strata: 6, 24, 120. Up to rotation: 4, 10, 28 |
| `triangle_four_cases` | `Strata` | The four cases on a triangle |
| `joint_dim`, `maximal_iff`, `joint_distinct` | `SharedEdge` | Two `k`-cycles sharing one edge: dimension `2k` if both permutations fix the shared edge, `2k - 1` otherwise. A pair is maximal exactly when both or neither fix it |
| `diamond_census` | `SharedEdge` | Two triangles: 36 pairs, 4 of dimension 6 and 32 of dimension 5. 20 are maximal |
| `domino_census` | `SharedEdge` | Two squares: 576 pairs, 36 of dimension 8 and 540 of dimension 7. 360 are maximal |
| `simultaneous_balance_iff` | `SharedEdge` | At a given shift, balance on both cycles is the same as one potential on the whole graph |
| `different_matchings_coexist` | `SharedEdge` | The two cycles may need different permutations and still be balanced together at every shift |

The dimension counts cover all pairs. Among the maximal spaces, the diamond has 4 of dimension 6 and 16 of dimension 5. The domino has 36 of dimension 8 and 324 of dimension 7. `HasDim.unique` proves that the dimension is well defined.

### Direction flips

| Lean theorem | File | Statement |
|---|---|---|
| `triangle_flip`, `triangle_flip_support` | `TropicalMix` | A triangle with zero area and gaps `-1, 0, 1`, zero outside `(-4, 0)` |
| `triangle_lift`, `triangle_dense` | `ChiralityFlip` | Its base 2 lift has ratios `24/25, 1, 25/24`, and `17/18, 18/17` at the ends of the interval. It is balanced at one positive parameter only |
| `cofinite_obstruction` | `ChiralityFlip` | A pair that is not always balanced is balanced at no more than `k - 2` positive parameters |
| `square_exactly_two`, `square_factor` | `ChiralityFlip` | A rational square flipping exactly twice, at `1/2` and `2` |
| `pentagon_exactly_three`, `pentagon_factor` | `ChiralityFlip` | A rational pentagon flipping exactly three times, at `1/2`, `1` and `2` |
| `two_kernel_max_flips`, `stochastic_max_flips` | `ChiralityFlip` | For every `k >= 3` the maximum is exactly `k - 2`. It is reached by positive stochastic matrices in detailed balance |
| `path_flips_le` | `ChiralityFlip` | With entries of degree at most `e` in the path parameter, at most `k e` flips, for any number of tables |
| `affine_exactly_three`, `quadratic_exactly_six` | `ChiralityFlip` | Three tables on a triangle: exactly 3 flips on an affine path and 6 on a quadratic one, on the open interval `(0, 1)` |

### Representation and rank

| Lean theorem | File | Statement |
|---|---|---|
| `tropical_two_kernel` | `Universality` | Every rational `M <= 0` with zero diagonal equals `max(S i j - max_k S i k, T i j - max_k T i k)` for symmetric `S`, `T` |
| `max_pair_iff_step` | `Universality` | The explicit formula with step `H` works exactly when `(j - i) H >= abs(M i j - M j i)` for `i < j` |
| `zero_diagonal_needed` | `Universality` | Zero row maxima do not replace the zero diagonal |
| `fiberMax_eq`, `quotient_loses_potential` | `Universality` | Every matrix is the fibre maximum of a table on two copies of each point that has a potential. A positive curl below makes the constraints infeasible |
| `fiberMax_adjusted_symm` | `Universality` | Adding the source gauge before the maximum repairs this |
| `free_rank_le_two` | `ClassicalRank` | Every positive matrix is a sum of two positive symmetric tables with free positive row gauges |
| `nonneg_two_iff_symmetric_support` | `ClassicalRank` | For nonnegative matrices this holds, with nonnegative tables, exactly when the support is symmetric |
| `convex_two_margin_le_half` | `ClassicalRank` | For a convex combination of two stochastic matrices in detailed balance, every closed walk has a step with `M i j - M j i <= 1/2` |
| `convex_rank_three_3`, `convex_rank_three_4`, `triangle_margins` | `ClassicalRank` | Positive stochastic matrices of order 3 and 4 with convex rank exactly 3 and margins `5367/10000` |
| `free_two_convex_three` | `ClassicalRank` | Both have free-gauge rank exactly 2 |

### Preferences among the other points

| Lean theorem | File | Statement |
|---|---|---|
| `single_kernel_no_prefCycle` | `Preferences` | A matrix in detailed balance has no preference cycle |
| `offdiag_interpolate` | `Preferences` | Two positive stochastic matrices in detailed balance match any table off the diagonal, up to a positive row scale and a row shift |
| `two_kernels_realize_orders` | `Preferences` | So two realize every family of rankings of the other points |
| `four_simultaneous_triangles`, `five_cycle` | `Preferences` | Small integer tables: cycles on all four triangles of four points, and one 5-cycle through five points |
| `one_to_two` | `Preferences` | One table never, two tables sometimes |

## Known results and what is added

`N0` means known, or a repackaging of known facts. `N1` means a specific refinement whose exact form we have not seen stated. It is not a priority claim. Nothing here is claimed beyond `N1`.

| Topic | N0 | N1 |
|---|---|---|
| Cycle data, sandwich, thresholds | Detailed balance, the cycle criterion, leading powers, the sandwich, the basic preference bound, the rearrangement criterion | Sparse overlap version and ties, normalization reversal, the `81/88` example, the exact threshold |
| Strata | Linear inverse, permutation subspaces, dimension and rotation counts, the triangle cases | Rank rule for a shared edge, maximal counts, witnesses with different permutations |
| Flips | Hinge areas, degree bounds, finitely many balanced parameters | The explicit triangle, square, pentagon and three-table examples, the sharp alternating family |
| Representation and rank | Potentials and difference constraints | The two-table formula with its sharp step, the two-copy example, free-gauge rank, the convex rank-three examples |
| Preferences | Acyclic edge rankings, two-point interpolation | The normalized two-table construction and the integer examples |

Background: [Litvinov](https://arxiv.org/abs/math/0507014) on dequantization and tropical mathematics, [Viro](https://arxiv.org/abs/math/0611382) on patchworking, [Pistone and Rogantin](https://arxiv.org/abs/1007.4282) on the algebra of reversible Markov chains, [Wolfer and Watanabe](https://arxiv.org/abs/2106.05669) on their geometry.

Related projects in this repository:

- [Pull request 21](https://github.com/Foundation-0/quotient-lp-bounds/pull/21), `SimplexCurl`: zero curl, potentials, and the four-case theorem for blends of two positive kernels. `triangle_four_cases` is the additive form of those four cases.
- [Pull request 22](https://github.com/Foundation-0/quotient-lp-bounds/pull/22), `QuotientDichotomy`: when potentials pass to a quotient. The two-copy example here takes differences **after** the fibre maximum, which is a different operation. The link is only that the resulting table has no potential.

Nothing is imported from either one.

## How to check it

Needs only the Lean toolchain named in `lean-toolchain` (4.37.1).

```bash
cd certificates/grand_braid_tropical_gauge
sha256sum -c SHA256SUMS
lake build
lake env lean GrandBraid/Audit.lean
lake env leanchecker --fresh GrandBraid
```

| Check | Result |
|---|---|
| `lake build` | exit 0, no warnings |
| `Audit.lean` | exit 0. 327 theorems and 1797 declarations in 14 modules. Only `propext`, `Classical.choice` and `Quot.sound` are used |
| Planted faults inside `Audit.lean` | a `sorry`, a declared axiom and a `native_decide` are each caught, and an honest proof is accepted |
| Audit of throwaway copies with the same faults in the library | exit 1 for each fault, exit 0 for an honest control |
| `leanchecker --fresh GrandBraid` | exit 0, in about 45 s |

The count of 1797 includes declarations that Lean generates. Concrete rational facts are settled by `decide +kernel`, so the kernel does the arithmetic and no compiled code is trusted.

## Limits

- **All statements are over the rationals.** There are no real numbers, integrals or logarithms. The logarithm of a positive rational is usually irrational, so ordinary data are compared with max-plus data only through integer powers of a base.
- **A sign change does not produce a rational zero.** Flips are certified by samples on both sides.
- **The sharp threshold covers loops where both tables are present on every edge.** With missing entries only the sandwich is proved.
- **The best ordinary ratio for each fixed gap is not computed here.** Only the threshold for its sign is.
- **The bound `k - 2` on flips is proved for ordinary sums.** No upper bound on flips is proved for the max-plus mixture.
- **Convex rank three is shown for two explicit matrices.** No general upper bound on convex rank is proved.
- **The strata are described on cycles and on two cycles sharing one edge**, not on general graphs.
