# Averages of reversible Markov chains

A Markov chain on `N` states is a table `P` of transition probabilities: every entry is at least zero and every row adds to one. The chain is *reversible* if it comes from a symmetric table of weights. Put a weight `S(i,j) = S(j,i) ≥ 0` on each pair of states, then divide every row by its total. A random walk on a weighted undirected network is the standard example.

One reversible chain cannot keep circulating in one direction. An average of several reversible chains can circulate a little. This library answers two questions exactly.

1. **Which tables are averages of reversible chains, or limits of such averages?** For every `N`, exactly the tables that satisfy one simple family of counting inequalities. The corners of this region are the ways to choose one outgoing arrow per state without creating a directed loop of length three or more.
2. **How strongly can an average of `m` reversible chains circulate around a loop of `k` states?** The library proves the general upper and lower laws and works out the exact values for short loops. Getting arbitrarily close to the largest possible circulation takes exactly `k` chains.

Everything is proved in Lean 4.37.1 over the rational numbers. Only the core library is used, with no external packages.

## The region of averages

Choose a set `U` of states and draw at most one arrow between any two of them. The *score* of the drawing is the sum of `P(i,j)` over its arrows. Three regions are compared:

* `F_N`: averages of 0-1 tables that choose one arrow (or a loop) per state, with no directed cycle of length three or more. Two states may point at each other.
* `T_N`: tables whose score is at most `|U| - 1` for every nonempty set `U` and every drawing.
* `C_N`: tables that satisfy this bound for directed cycles only.

| Statement | Lean name |
| :--- | :--- |
| Every reversible chain has score at most `\|U\| - 1` | `reversible_score_le` |
| With `\|U\| ≥ 3`, equality holds only for an inward star whose leaves send all their weight to the center | `inStar_of_score_eq`, `score_eq_of_inStar` |
| The bound is strict for directed cycles and strongly connected drawings, for every finite average, even if some weights are zero | `conv_cycle_lt`, `conv_strong_lt` |
| Every allowed arrow choice is within `N / K` of a reversible chain with positive weights, for every `K ≥ 1` | `height_witness` |
| **`F_N = closure(averages of reversible chains) = T_N` for every `N`** | `reversible_mixture_polytope` |
| The corners of the region are exactly the allowed arrow choices | `extreme_iff` |
| For `N = 2, 3, 4, 5` there are `4, 25, 218, 2451` corners | `vertices_spec`, `vertices_two` to `vertices_five` |
| `T_N = C_N` holds exactly when `N ≤ 3` | `CN_eq_TN_iff` |
| For every `N ≥ 4` an explicit table obeys all cycle bounds but has a four-state score of `15/4 > 3` | `TN_ssubset_CN`, `gap_score` |
| For `N = 3`, eleven inequalities describe the region and none can be dropped | `slack3_iff`, `eleven_facets` |

**How the main theorem is proved.** Take a table in `T_N` and look at the sets whose bound holds with equality. Overlapping sets of this kind can be merged, so the largest ones split the states into blocks. Inside each block, a counting argument finds an arrow choice that leads to any prescribed exit and also uses up the full budget of every smaller tight set. Joining the blocks gives a corner that attains every inequality the table attains. Moving away from this corner makes one more inequality tight, so repeating the step writes the table as a finite average of corners.

**Why the proof needs slack.** One might hope to keep, for each pair of states, the probability of using that pair equal to the larger of its two entries. This fails already for three states with all off-diagonal entries `1/2`. The larger entries add to `3/2`, but every decomposition uses two pairs in total (`halfTri_pairs`).

## Circulation around a loop

Let `C_k` move every state one step forward around a loop of `k ≥ 3` states. Consider the tables `a C_k + (1 - a) C_kᵀ`, which step forward with probability `a` and backward with probability `1 - a`. `Realizable k m a` says that this table is an average of at most `m` reversible chains.

The table lists the least upper bound of `a`. For `m = 1` only `a = 1/2` is possible. For `m ≥ 2` no bound in the table is attained.

| `k` | `m = 1` | `m = 2` | `m = 3` | `m = 4` | `m ≥ 5` |
| :---: | :---: | :---: | :---: | :---: | :---: |
| 3 | `1/2` | `(1 + 2√2)/7` | `2/3` | `2/3` | `2/3` |
| 4 | `1/2` | `4/7` | `2/3` | `3/4` | `3/4` |
| 5 | `1/2` | `0.5868313645...` | `0.6702621629...` | `3/4` | `4/5` |

Irrational bounds are stated through polynomial tests on rational numbers:

* `k = 3`, `m = 2`: every average satisfies `7a² - 2a - 1 < 0`. For `1/2 < b < 1`, some average passes `b` exactly when `7b² - 2b - 1 < 0` (`triangle_two_terms`, `triangle_two_terms_iff`). No symmetry is assumed. A second proof, `triangle_direct`, works directly with the three weights of one chain. `triangle_witness` gives an explicit average above `204/373`.
* `k = 5`, `m = 2`: the bound is the root above `1/2` of `2021b⁴ - 2964b³ + 1374b² - 148b - 27` (`five_two_iff`, `five_two_bracket`).
* `k = 5`, `m = 3`: the bound is `1 - 1/(3 + s²(1 + 2s³)/3)`, where `s⁶ + 3s³ + 3s = 1` (`five_three_iff`, `five_three_bracket`).

| Statement for every `k ≥ 3` | Lean name |
| :--- | :--- |
| Two chains, with `n = k - 1`: the bound is `1 - 1/(2 + (n-1)t/n)`, where `n tⁿ⁻¹ + (n-1) tⁿ = 1` | `two_term_upper`, `two_term_lower`, `two_term_iff` |
| The same bound in closed form: the root in `(1/2, 1)` of `nⁿ b (2b-1)ⁿ⁻¹ = (n-1)ⁿ⁻¹ (1-b)ⁿ` | `two_term_closed` |
| `m` chains with `k + 2 ≤ 2m ≤ 2k`: the bound is `1 - 1/m` | `linear_range` |
| `m ≥ k` chains: the bound is `1 - 1/k` | `saturated_range` |
| Fewer than `k` chains stay below a fixed number smaller than `1 - 1/k` | `gap_of_few_terms` |
| `m` chains come arbitrarily close to `1 - 1/k` exactly when `m ≥ k` | `approach_iff` |
| General upper and lower laws for `2 ≤ m < k` | `upper_law`, `lower_law` |

## Check it yourself

```sh
sha256sum -c SHA256SUMS
lake build
lake env lean Audit.lean
lake env leanchecker --fresh RevPolytope
```

`lake build` treats every compiler warning as an error. `Audit.lean` reads all declarations from the compiled library: 353 theorems, 90 definitions and 1841 declarations in total (including generated ones) in 13 modules. It fails if any of them uses an axiom besides `propext`, `Classical.choice` and `Quot.sound`, if the counts change, or if one of the main statements written out in the file no longer matches. `leanchecker --fresh` checks the library and everything it imports again with the Lean kernel.

## Modules

| File | Content |
| :--- | :--- |
| `Finite.lean`, `Basic.lean` | Finite sums and products, definitions |
| `OrientedBarrier.lean` | The score bound, equality and strictness |
| `HeightWitness.lean` | Reversible chains close to each arrow choice |
| `TightBlocks.lean`, `AllNIntegrality.lean` | The main theorem for every `N` |
| `Separation.lean`, `SmallCases.lean` | Comparison with cycle bounds, exact small cases |
| `CycleRows.lean`, `RowInequality.lean` | Averages on a loop, the key inequality |
| `GeneralCycleHierarchy.lean` | Laws for every loop length |
| `AsymmetricRank2Triangle.lean`, `CycleValues.lean` | Two chains, exact values for three, four and five states |

## Limits

* All tables have rational entries. An irrational bound appears as a polynomial test or as a pair of upper and lower laws, not as a real number.
* When `3 ≤ m` and `2m < k + 2`, the general laws reduce the exact value to maximizing one explicit expression in finitely many numbers. That maximum is evaluated here only for `k = 5`, `m = 3`.
* For `N = 4` and `N = 5` the corners are counted. That no strong four-state or five-state inequality can be dropped is not proved here.
