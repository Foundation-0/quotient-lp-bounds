# Quotients, tight cuts and cycle repairs: a Lean 4 proof

This folder is a self-contained Lean 4 project with no external library. It proves four groups of exact statements about compressing a problem into a smaller one: when the small version tells the truth, how much information a masked matrix keeps, how to repair a graph that contains a bad loop, and when merging states loses information.

Several natural conjectures turned out to be false. They are listed below with the counterexamples, which are proved too.

## Plain-English overview

### What a quotient is, and why naive compression lies

Take a large graph whose arrows carry costs. A *quotient* glues many vertices into one and keeps one arrow for each bundle of arrows. A *potential* assigns a number to each vertex so that the number never rises by more than the cost along an arrow. Potentials are useful because they bound the cost of every path at once, and on a finite graph they exist exactly when no loop has negative total cost.

The hope is to find a potential on the small graph and use it on the large one. The obvious recipe keeps the cheapest arrow of each bundle. That is safe for plain costs, but it fails when the rules depend on the sign of a cost. Suppose at most `L` negative steps are allowed in a row, and any other step resets the count. One vertex with two loops, of cost `-1` and `0`, breaks the recipe. Keeping only the cheaper loop forgets the reset. The small graph then looks safe, while the large one has an endless losing loop: `-1, 0, -1, 0, ...`.

The repair is to keep one arrow for each sign. Going the other way, from large to small, also works if every vertex of the small graph stands for finitely many vertices and small arrows lift. With infinitely many it can fail: a ray `0 -> 1 -> 2 -> ...` with every step costing `-1` has a potential, but it folds onto a single losing loop.

### Why connected and disconnected masks split into 1, 2 and infinity

Take a table of numbers with a simple pattern: entry `(i, j)` is `u_i * v_j`. Hide some entries. The standard way to fill them in looks for the matrix with the smallest trace norm. Suppose the original is a best answer. How sharply does the cost rise as a competitor moves away from it?

Draw a graph with one dot per row and one per column, and join them when the entry is visible. Spread weight over the visible entries so that row `i` gets total `u_i^2` and column `j` gets `v_j^2`. Such a table exists exactly when the original is optimal (background, not proved here in full). Some visible entries may be forced to carry zero in every such table. Removing them splits the graph into *active blocks*. Three things can happen.

- **One block: exponent 1.** The cost rises in proportion to the distance.
- **Connected, but two or more blocks: exponent 2.** The cost rises only like the square of the distance. There is a direction in which moving by `ε` costs about `ε^2`.
- **Disconnected: no exponent.** Two separate pieces can be rotated against each other for free. Other matrices fit all visible entries at exactly the same cost, so the hidden entries cannot be recovered.

These are the only cases, and nothing lies in between. The reason is geometric. Give each row and each column an arrow in space. A visible entry forces its two arrows to agree, up to an error controlled by the extra cost. Agreement passes along paths of visible entries. If the graph is connected, a path reaches every hidden entry. If not, nothing does.

### Why zeroing creates new bad loops, and deleting works

Suppose a loop earns reward every time around, so a learner walks it forever. One repair sets the reward of a chosen arrow to zero. This fails in two ways:

- Rewards `+1, +1`: zeroing one arrow leaves a loop that still earns `+1`.
- Rewards `-2, +1`: this loop was harmless. Zeroing the `-2` leaves `+1` and creates a bad loop.

Deleting arrows does work, under an exact condition: the deleted arrows must hit every bad loop. If the number of rewarded steps in a row is capped, the loops to look at are the ones in the graph with a counter attached, or equivalently the walks of at most `(L + 1) * |V|` steps that can be repeated forever inside the cap. Simple loops of the original graph are the wrong list.

A third idea leaves the loop alone and clamps the final score. That does not help either. After enough laps the looping run has the highest score, and it is positive, so the clamp lets it through. The exact threshold is `P + m g > max(0, M)`, where `P` is the score before looping, `g` the gain per lap, `m` the number of laps and `M` the best score of the others.

### When merging states loses information

Merging two states of a random process is called a strong lumping when both give the same odds for what comes next. It is tempting to think nothing is lost. A fair coin refutes this: merge heads and tails, the condition holds, and one bit per toss becomes zero.

A different loss comes from cutting a message in the wrong place. If a symbol of two bits is split across two blocks, the last block alone no longer predicts the next as well as it could. Looking back two blocks repairs this completely, for every longer history.

### Conjectures that did not survive

| Tempting claim | Why it is false | Lean name |
|---|---|---|
| Keeping the cheapest arrow per bundle is safe under a cap | Two loops of cost `-1` and `0` | `two_loops_defeat_minimum` |
| Potentials always descend to a quotient | An infinite ray over one loop | `ray_defeats_descent` |
| Preserving signs makes the quotient equivalent | An open path folded onto a point | `signed_quotient_need_not_reflect` |
| Quadratic growth means one facial reduction is enough | A 2 by 2 triangular mask needs two | `triangular_degree_two` |
| The diameter of the block graph controls the error | A long path hidden inside one of two blocks | `quotient_diameter_fails` |
| Zeroing a loop's reward repairs it | Rewards `(+1, +1)` and `(-2, +1)` | `zeroing_leaves_bad_cycle`, `zeroing_creates_bad_cycle` |
| Hitting simple loops of the base graph is the right test under a cap | Two loops at one vertex | `base_simple_cycles_miss` |
| A looping run beats the clamp as soon as `m g > max(0, M - P)` | `P = M = -2`, `g = m = 1` | `old_threshold_fails` |
| Strong lumping preserves entropy | A fair coin | `strong_lump_loses_entropy` |

## The main theorem

Setting: positive weights `a_i = u_i^2` and `b_j = v_j^2` with total 1, a mask `E`, and a nonnegative table on `E` with margins `a` and `b`. A competitor is any product `X = A Bᵀ`, of any inner width, that agrees with `M = u vᵀ` on `E`. Its excess is

```
η = (‖A‖² + ‖B‖²) / 2 - 1
```

**Path bound** (`path_bound_matrix`). If all weights are at least `μ` and every row reaches every column by at most `D` visible entries, then

```
‖X - M‖²  ≤  4 (1 + D²)² (η/μ + (η/μ)²)
```

**Trichotomy** (`growth_trichotomy`). Say growth of order `r/s` holds when `c ‖X - M‖^(2r) ≤ η^(2s)` for some `c > 0` and all competitors with `‖X - M‖ ≤ 1`. Exactly one case applies:

| Mask | Orders that hold | Upper half | Matching family |
|---|---|---|---|
| One active block | `r/s ≥ 1`, and no others if an entry is hidden | `linear_bound` | `single_cell_family` |
| Connected, two or more blocks | exactly `r/s ≥ 2` | `quadratic_growth` | `tight_ray` |
| Disconnected | none | | `flat_family` |

"One active block" means that the residual graph of the table is strongly connected. `strong_iff_no_tight_cut` shows that this is the same as having no tight cut, so it does not depend on which table was chosen.

**Chain** (`chain_modulus`). For `m ≥ 2` equal weights with visible entries `(i, i)` and `(i + 1, i)`, every competitor in the unit ball has `‖X - M‖² ≤ 324 m² η`, and some competitor has `m² η ≤ 8192 ‖X - M‖²`. The best constant is therefore of order `1/m²`. The constants 324 and 8192 are not optimized.

### What is proved, and the step to real matrices

| | Status |
|---|---|
| Every bound and family above, in terms of the factor excess `η` | Proved in Lean, in **every linearly ordered field**, `Rat` included. No square roots are taken |
| `‖X‖_* = min (‖A‖² + ‖B‖²) / 2` over factorizations of a real `X` | **Not proved here.** Standard, by the singular value decomposition |

Over the real numbers the second line turns `η` into the trace norm excess `δ = ‖X‖_* - 1`. The upper bounds hold for every factorization, so they hold for the one built from singular values, where `η = δ`. The matching families only need `δ ≤ η`. Lean's core library has no real numbers, so this step stays outside the project. `ray_trace_identity` checks the algebra of the 2 by 2 trace norm along the tight ray, given the usual formula for that norm.

## Novelty and scope

`N0` means known. `N1` means a specific refinement or correction whose exact form we have not seen stated. It is not a priority claim.

| Item | Grade | Notes |
|---|---|---|
| Potentials, negative cycles, graphs with counters, hitting sets | N0 | Textbook duality |
| Splitting a mask into blocks along tight cuts | N0 | Minimum cut structure, Dulmage-Mendelsohn decomposition |
| Quadratic growth, qualitatively | N0 | [Fadili, Nghia and Phan, Theorem 5.2](https://arxiv.org/abs/2308.09224) characterizes quadratic growth for nuclear norm problems by a tangent condition, and that theorem already implies it here |
| Linear growth from a strict certificate | N0 | See also [Fadili, Nghia and Tran](https://arxiv.org/abs/2111.05444) on sharp and strong minima |
| Path bound with the constant `4 (1 + D²)²` and the smallest margin | N1 | Explicit constants for one special case |
| Exact orders with explicit matching families | N1 | A sharp form of the special case |
| Order `1/m²` for the uniform chain; failure of the block diameter | N1 | |
| Two facial reductions for the 2 by 2 mask | N1 | One worked example. No general count is claimed here |
| Sign-graded pullback, gauge descent, cooldown threshold | N1 | Repairs of statements that were false as first written |
| Deletion criterion under a cap, clamp threshold | N1 | Repairs, as above |
| Entropy of lumpings and split blocks | N0 theory, N1 examples | Finite exact checks plus one statement for all histories |

## Lean declarations

`225` theorems in `12` files. The ones to read first:

| Statement | Lean name | File |
|---|---|---|
| **Quotients.** Minimum quotient is unsound at every cap `L ≥ 1` | `two_loops_defeat_minimum` | `Descent.lean` |
| Sign-graded quotient potentials pull back | `signed_pull` | `Descent.lean` |
| Equivalence through a gauge when fiber minima are attained | `gauge_iff` | `Descent.lean` |
| Finite fibers attain minima, so descent holds | `finite_fiber_min`, `finite_fiber_descent` | `Descent.lean` |
| Infinite ray, plain and at every cap | `ray_defeats_descent`, `capped_ray_defeats_descent` | `Descent.lean` |
| Cooldown ring is feasible iff `L r ≤ R d`, any ordered abelian group | `cooldown_iff`, `cooldown_iff_mul` | `Cooldown.lean` |
| **Matrices.** Excess is the average squared distance over the table | `flow_identity` | `PathBound.lean` |
| Quadratic path bound, per entry, summed, and in matrix form | `path_bound_pointwise`, `path_bound`, `path_bound_matrix` | `PathBound.lean` |
| Linear bound for one block | `linear_bound` | `PathBound.lean` |
| One block iff no tight cut | `strong_iff_no_tight_cut` | `Dichotomy.lean` |
| Three matching families | `single_cell_family`, `tight_ray`, `flat_family` | `Dichotomy.lean` |
| Exponents 1, 2, none | `growth_one_block_iff`, `growth_tight_iff`, `no_growth_disconnected`, `growth_trichotomy` | `Dichotomy.lean` |
| Chain constant is of order `1/m²` | `chain_lower`, `chain_family`, `chain_modulus` | `Chain.lean` |
| Block diameter does not control the error | `quotient_diameter_fails` | `Diameter.lean` |
| Two facial reductions needed and enough | `feasible_unique`, `first_step_blind`, `triangular_degree_two` | `Facial.lean` |
| **Cycles.** Potential iff no negative simple cycle | `potential_iff_simple` | `Walk.lean` |
| Deletion is a repair iff it hits the bad cycles, without and with a cap | `deletion_iff_hits_simple`, `capped_deletion` | `Transversal.lean` |
| Zeroing: exact criterion and failures | `zeroing_iff`, `zeroing_leaves_bad_cycle`, `zeroing_creates_bad_cycle`, `capped_zeroing_creates` | `Transversal.lean` |
| Clamp: general operators, exact threshold, growth per lap | `clamp_persistence`, `clamp_threshold`, `clamp_growth` | `Clamp.lean` |
| **Entropy.** Lumping and skipping can lose bits | `strong_lump_loses_entropy`, `deterministic_merge_loses_entropy` | `Entropy.lean` |
| Same last block, forecasts `2/3` and `1/2` | `split_forecasts` | `Entropy.lean` |
| More than `7/4` bits at order 1, exactly `7/4` at orders 2 and 3 | `split_entropy` | `Entropy.lean` |
| Two blocks of history suffice, for every history | `order_two_sufficient` | `Entropy.lean` |

Entropy is handled without logarithms. If the counts add up to `N`, then `2^(N H)` is a ratio of whole numbers, and `H = 7/4` becomes an identity between whole numbers.

## How to check it

Needs only the Lean toolchain named in `lean-toolchain` (4.37.1). Nothing is downloaded beyond it.

```bash
cd certificates/trio_quotient_dichotomy
lake build
lake env lean Audit.lean
lake env leanchecker --fresh QuotientDichotomy
```

| Check | Result |
|---|---|
| `lake build` | exit 0, no warnings |
| `Audit.lean` | exit 0. It covers 297 theorems, counting the ones Lean generates. Only `propext`, `Classical.choice` and `Quot.sound` are used |
| Audit of a throwaway copy with a planted `sorry` | exit 1, as it should be. The copy was then deleted |
| `leanchecker --fresh QuotientDichotomy` | exit 0. The kernel replays every proof, including the parts of the Lean core that are used, in about 40 s |
| `sorry`, `native_decide`, declared axioms | none |

`Audit.lean` walks every declaration in the project and stops with an error if one depends on another axiom. The finite entropy tables are settled by `decide +kernel`, so the Lean kernel does that arithmetic and no compiled code is trusted.

## Limits

- The matrix results assume that a table with the given margins exists. From that, `gap_nn` proves that the target is optimal. The converse is not proved here.
- They cover positive rank-one targets only.
- For two or more blocks the bound is quadratic on the unit ball. Far away the cost grows linearly, which is why the path bound has two terms.
- The number of facial reductions is proved for the 2 by 2 mask only.
- `quotient_diameter_fails` rules out bounds of the form `C (η/μ + (η/μ)²)` with one constant for all masks of block diameter 1.
- The clamp results treat returns as plain sums. Discounting and time limits are not covered.
- `split_entropy` checks orders 1, 2 and 3. Longer histories are covered by `order_two_sufficient`, which is a statement about forecasts.
