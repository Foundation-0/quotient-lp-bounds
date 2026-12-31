# When does a shared score exist?

This study asks when a system of moving shares can be described by one score that every move improves or worsens. It gives exact tests, exact counterexamples, and Lean 4 proofs that use no outside library.

## The idea in plain words

Picture a fixed amount of traffic spread over a few sites. Each site feels pressure from the others. A table of numbers says how strongly site `i` feels site `j`.

Suppose the table is fair: `i` feels `j` as much as `j` feels `i`. Then one score describes the whole system. Moving traffic changes the score by an amount that depends only on where you start and end, so a round trip changes it by zero.

**Dividing by row totals can break this.** People often rescale each row so that it adds up to one. A busy site and a quiet site are then divided by different totals, so `i` no longer feels `j` as `j` feels `i`. A round trip can now gain or lose. Four sites on a line show it: one small triangle has an imbalance of `1/45`. Four sites on a ring all have the same total, and nothing breaks.

**One rescaled table can always be repaired.** Multiply each row by its old total and the fair table is back.

**A blend of two may not be repairable.** Each table needs its own repair, and the two repairs can disagree. In the example below, site 0 favours site 1, site 1 favours site 2, and site 2 favours site 0. No choice of positive row weights removes that cycle. Neither table has such a cycle alone, and a single rescaled fair table never can.

**What this rules out.** With a nonzero imbalance there is no score, near any point and at any scale. With a cycle of preferences there is no score after any row reweighting.

**What this does not say.** Lack of a score does not prove that a system never settles. Curl turns a state without pushing it outward. Outward growth appears in finite steps, and the exact threshold is given below.

## Terms

- **Tangent vector**: a change whose entries add up to zero, so the total stays fixed.
- **Curl** of `A` on `i, j, k`: `(A i j - A j i) + (A j k - A k j) + (A k i - A i k)`.
- **Potential**: the score described above. Its change along a straight segment equals the work of the field `x -> A x` on that segment.
- **Reversible**: some positive row weights make the matrix symmetric.
- **Kernel**: a symmetric matrix `B`. Its row-scaled form divides row `i` by a weight `d i`. Row normalization uses the row sum as the weight.

## What is proved

All sizes are arbitrary and finite unless a row says otherwise. All numbers are rational. Names are in the namespace `SimplexCurl`.

### Zero curl and potentials

| Lean theorem | File | Statement |
|---|---|---|
| `omega_diff` | `Curl` | The form `uᵀ(A - Aᵀ)v` at `e_i - e_k` and `e_j - e_k` equals the curl on `i, j, k` |
| `zeroCurl_equivalences` | `Curl` | Zero curl is equivalent to each of: the form vanishes on tangent vectors; `A i j - A j i = a i - a j` for some `a`; `A i j = S i j + c i` with `S` symmetric; `A i j = S i j + b j` with `S` symmetric |
| `sum_curl` | `Curl` | Summing the curl over the third corner gives `n` times the part of `A i j - A j i` that row averages do not explain |
| `rectangleWork_eq`, `triangleWork_eq` | `Potential` | Work around a rectangle with sides `u, v` is minus the form at `u, v`; a triangle gives half of that |
| `no_potential_near` | `Potential` | One nonzero curl rules out a potential in every box around every point |
| `zeroCurl_iff_potential` | `Potential` | Zero curl holds exactly when a potential exists on the points with total one |
| `zeroCurl_add_transpose` | `Curl` | `N + Nᵀ` always has zero curl |

The two shift forms use opposite signs: `c = a` for rows and `b = -a` for columns.

### One row-scaled kernel

| Lean theorem | File | Statement |
|---|---|---|
| `curl_scaleRows` | `RowScaled` | The curl is `B i j (1/d i - 1/d j) + B j k (1/d j - 1/d k) + B k i (1/d k - 1/d i)` |
| `scaleRows_reversible` | `RowScaled` | Every row-scaled symmetric kernel becomes symmetric again under its own weights |
| `zeroCurl_iff_dividedDifference` | `RowScaled` | Zero curl holds exactly when some `a` satisfies `B i j = (a i - a j) / (1/d i - 1/d j)` wherever weights differ, and `a i = a j` wherever they agree |
| `zeroCurl_twoValued_iff` | `RowScaled` | If `B` takes only two distinct values off the diagonal and no weight is zero, zero curl holds exactly when the weights agree on all pairs with the first value, or on all pairs with the second |
| `exists_zeroCurl_with_profile` | `RowScaled` | Any positive profile of inverse row sums is reached, up to a common factor, by a strictly positive kernel with zero curl |
| `curl_eq_zero_iff_of_weak_direct_link` | `RowScaled` | If the link `i, k` is weaker than both links through `j`, and `d i <= d j <= d k`, the curl is zero only when all three weights agree |
| `hollow_curl` | `RowScaled` | Three sites with links `x, y, z` and zero diagonal have curl `-(x-y)(y-z)(z-x) / ((x+y)(y+z)(z+x))` |

Equal row sums and rank-one kernels both give zero curl (`zeroCurl_of_constant_weight`, `zeroCurl_rankOne`). They are not the only ones. The kernel with rows `(1,5,4), (5,7,3), (4,3,23)` is positive, has row sums `10, 15, 30`, is not rank one, and has zero curl (`kernelT_facts`).

For a simple graph with no isolated vertex, `zeroCurl_twoValued_iff` reads as follows: the graph is a disjoint union of regular graphs, or a join of regular graphs. A join connects every vertex of one part to every vertex of the others. This graph wording is a reading of the theorem and is not formalized separately.

### Blends of two kernels

| Lean theorem | File | Statement |
|---|---|---|
| `reversible_iff_cycleGap` | `Mixture` | A positive matrix is reversible exactly when `A i j A j k A k i = A i k A k j A j i` on every triangle |
| `cycleGap_mix_of_reversible` | `Mixture` | For a blend `u A + v C` of reversible matrices, the difference of the two products is `u v (u P + v Q)`, with `P` and `Q` free of `u` and `v` |
| `crossGaps_zero_iff_two_ratios` | `Mixture` | Testing the blends `1:1` and `1:2` decides all ratios |
| `all_mixtures_reversible_iff` | `Mixture` | All positive blends of two positive kernels are reversible exactly when every triangle falls in one of the four cases below |
| `no_weightedPotential_of_preferenceCycle` | `Mixture` | If `i` favours `j` over `k`, `j` favours `k` over `i`, and `k` favours `i` over `j`, no positive row weights give a potential |
| `scaleRows_no_preferenceCycle` | `Mixture` | A single row-scaled symmetric kernel never has such a cycle |
| `weightedPotential_three_iff` | `ThreeSite` | On three sites, positive weights that give a potential exist exactly when the three preferences are all zero or two have opposite signs |

Let `rho i` be the ratio of the two row weights at site `i`, and `sig i j` the ratio of the two kernel entries on a link. The four cases on a triangle are:

1. `rho` is constant.
2. `sig` is constant.
3. `sig i j * rho i * rho j` is constant.
4. Two sites share the same `rho`, and the third site has the same `sig` to both.

Cases 1 and 2 are the expected ones. They do not cover everything. The kernels with rows `(1,1,1), (1,1,2), (1,2,3)` and `(3,2,1), (2,1,1), (1,1,1)` have three different weight ratios and three different link ratios. Every positive blend of them is still reversible, by case 3 (`kernelRS_always_reversible`).

### Three sites: turning and growth

| Lean theorem | File | Statement |
|---|---|---|
| `act_skewHalf_sq` | `Rotation` | Let `K = (A - Aᵀ)/2` and let `P` remove the average. On tangent vectors, `(P K)² = -(1/12) w²`, where `w` is the curl of `A` |
| `dot_act_skewHalf` | `Rotation` | This rotation does no work on the vector it turns |
| `step_grows_iff` | `Rotation` | With uniform damping `m` and step size `h > 0`, a step increases the distance from balance exactly when `12 (2m - h m²) < h w²` |
| `discriminant_split` | `Rotation` | The discriminant of `P A` on the plane is a stretch term minus `w²/3` |
| `no_fixed_direction` | `Rotation` | If `w²` exceeds three times the stretch term, no rational tangent direction is kept |

So the turning rate is `|w| / sqrt(12)`. The projection `P` is needed: `unprojected_square_fails` gives a skew matrix with zero curl whose plain square is nonzero on a tangent vector.

## Exact examples

| Example | Result | Lean theorem |
|---|---|---|
| Four sites on a line, `B i j = 2^(-distance)` | row sums `15/8, 9/4, 9/4, 15/8`; curl `1/45`; no potential; reversible | `path_rowSums`, `path_curl`, `path_no_potential`, `path_reversible` |
| Four sites on a ring, same rule | zero curl; a potential exists | `ring_zeroCurl`, `ring_potential` |
| Line kernel after normalization, minus its squared entries | curl `9/128` when weighted by the line's row sums | `mixedField_weighted_curl` |
| Same field, weights `55, 39, 39, 55` | zero curl, so `9/128` belongs to one choice of weights | `mixedField_repaired` |
| Same field, any positive weights | never symmetric | `mixedField_not_reversible` |
| Blend of `(4,1,2), (1,1,3), (2,3,1)` and `(1,3,2), (3,4,1), (2,1,1)`, each normalized | no positive blend is reversible or has a potential | `mixture_never_reversible`, `mixture_no_potential` |
| The same pair at equal shares | no positive row weights give a potential | `mixture_no_weightedPotential` |

## Limits

- **Reversible is stronger than having a weighted potential.** The mixed field above has a weighted potential and is not reversible.
- **Only row weights are considered.** A general change of metric, with entries off the diagonal, is outside these theorems.
- **The four-case theorem needs positive entries.** The equal-weight case also holds without that (`mixture_reversible_of_proportional_weights`).
- **Work is defined by the exact midpoint formula for a linear field on a segment.** The link to a differentiable score over the real numbers is the usual fundamental theorem of calculus, which is not formalized here.
- **Growth is proved for one step with uniform damping.** Nothing here shows that a given nonlinear system cycles forever.

## What is classical and what is added

The triangle test for zero curl is known in game theory as triangular integrability. The product test for reversibility is Kolmogorov's criterion. The projection formulas for three sites are standard linear algebra. Their Lean proofs here are written from scratch.

The parts assembled here are the two-value classification, the four-case theorem for blends, the preference cycle obstruction with its three-site converse, and the exact examples. A short literature search did not find these statements. That search was not exhaustive, so no priority is claimed.

## Check it

Lean 4.36.0, no other packages:

```sh
cd studies/simplex_curl_integrability/lean
lake build
lake env leanchecker --fresh SimplexCurl
lake env lean Audit.lean
```

`Audit.lean` reads every declaration from the compiled library and fails if any of them uses an axiom other than `propext`, `Classical.choice` and `Quot.sound`. A `sorry` or a `native_decide` makes it fail.
