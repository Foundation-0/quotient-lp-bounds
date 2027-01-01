# When a partly hidden table can be recovered

Some cells of a table are hidden. You know that the full table is simple: it is a product `u vᵀ` of one column and one row, or a sum of `r` such products (*rank* `r`). A common way to fill in the hidden cells is to choose the completion with the smallest *nuclear norm*, a standard measure of how simple a table is. This library proves when that choice returns the original table, and shows with exact small examples where a natural test for it stops working.

The test counts weight. Take a set `S` of rows and all columns `N(S)` in which those rows have a visible cell. If the rows of `S` carry more weight than the columns of `N(S)`, there is not enough visible data to pin them down. This is Hall's condition from matching theory, applied to weights.

1. **Rank one.** The original table is the only best completion exactly when no set of rows fails the weight test and the visible cells connect all rows and columns.
2. **Higher rank.** The weights become small matrices. The test is still necessary, and every failure gives an explicit better completion.
3. **Passing is no longer enough at rank two.** A `3 × 4` table with only two hidden cells passes strictly wherever hidden cells matter, and another completion still has a smaller nuclear norm.

Everything is proved in Lean 4.37.1 over the rational numbers. Only the core library is used, with no external packages.

## Words used below

* A *certificate* is a table `Y` that is zero on hidden cells and satisfies `Y V = U` and `Uᵀ Y = Vᵀ`. The columns of `U` and `V` have length one and are perpendicular. For rank one these are the vectors `u` and `v`.
* Its *residual* is `W = Y - U Vᵀ`. If the residual never makes a vector longer, the original table is a best completion. The *residual norm* is the largest factor by which `W` stretches a vector.
* For a row set `S`, `A` is the part of `Uᵀ U` that comes from the rows in `S`, and `B` is the part of `Vᵀ V` that comes from the columns in `N(S)`. For rank one they are the two weight shares `a` and `b`.

## Rank one

| Statement | Lean name |
| :--- | :--- |
| Every residual norm squared is at least `a(1-b) / ((1-a)b)`, for every row set with `a, b` strictly between 0 and 1 and every signed certificate | `cut_test_vectors`, `odds_wall` |
| If `a > b`, changing only hidden cells gives a strictly smaller nuclear norm | `primal_descent` |
| At `a = b`, a step `t < 0` raises the squared norm by `a(1-a)(t² - 4t)` | `tight_step` |
| The weight test, a nonnegative routing, a certificate with residual norm at most one, and optimality are equivalent | `hall_operator_equivalence` |
| **The original is the only best completion exactly when the test holds and the visible cells are connected** | `unique_iff_connected_hall` |
| Row sets with `a = b` are closed under union and intersection | `tight_join_meet` |
| A certificate can have nonzero cells across such a set exactly when the visible cells there contain a cycle | `tight_crossing_iff_cycle` |
| Examples of this with three rows and with four equally weighted rows | `weighted_crossing_three`, `uniform_crossing_four` |

**Negative entries help.** The table lists the smallest residual norm when negative entries are allowed, and when they are not.

| Visible cells | Signed | Nonnegative | Lean name |
| :--- | :---: | :---: | :--- |
| Star with two leaves, hub weight `1/9` | `4/5` | `7/8` | `star_one_ninth` |
| Star with `d ≥ 3` leaves, equal weights | `d/(d+2)` | `(d-1)/d` | `uniform_star_optima` |
| Order three, rows `(3,3,3)/9`, columns `(1,4,4)/9` | `(6√3 - 2)/13` | `5/(4√3)` | `skew_signed_iff`, `skew_nonneg_iff` |

For the equal stars, even `d` reaches the lower bound from the weight test and odd `d` does not (`uniform_star_even`, `uniform_star_odd`).

**Block designs.** Suppose `v` rows and `v` columns have equal weights and every row and column has `k` visible cells, with `1 ≤ k < v`. The weight test for one row bounds the squared residual norm below by `(v-k)/((v-1)k)`. This bound is reached exactly when any two rows share the same number `λ` of visible columns, that is `A Aᵀ = (k-λ) I + λ J` for the 0-1 table `A` of visible cells and the all-ones table `J`.

The certificate must then be `1/k` on every visible cell, even if signs are allowed (`wall_attained_iff_bibd`, `wall_forces_bibd`). The Fano plane reaches its bound `2/9`. The cycle of length eight does not: its smallest squared residual norm is `1/2` and its bound is `1/3` (`fano_opt`, `cycleEight_gap`).

## Every rank

Here `A` and `B` are matrices and need not commute. `A ≤ B` means `zᵀ(B - A)z ≥ 0` for every `z`.

| Statement | Lean name |
| :--- | :--- |
| Explicit test vectors with squared lengths `cᵀA(I-A)c` and `dᵀB(I-B)d` and residual pairing `cᵀA(I-B)d` | `grassmannian_wall`, `grassmannian_rayleigh` |
| `(I-B)(Odds B - Odds A)(I-A) = B - A`, where `Odds A = A(I-A)⁻¹` | `resolvent_identity`, `resolvent_polynomial` |
| Twice the gain minus the squared costs is `zᵀ(A-B)z + ‖(A-B)z‖²` | `descent_identity` |
| **If `zᵀ(A-B)z > 0` for some `z`, some completion has nuclear norm below `r`** | `violating_vector_descent` |
| A certificate with residual norm at most one forces `A ≤ B` for every row set | `weak_matrix_hall` |
| A strict certificate forces `A < B` when `A` and `I - A` are positive definite | `strict_matrix_hall` |

## Rank two: passing the test is not enough

In each example `A < B` holds for every row set that has a hidden rectangle, meaning a column hidden from all its rows. The original table has nuclear norm `2`, and another completion has less.

| Example | Bound from the test | Smallest residual norm | Lean name |
| :--- | :---: | :---: | :--- |
| `3 × 4`, two hidden cells | `3/4` | `√(9/8)`, exact | `rect_cut_wall`, `rect_optimum` |
| `4 × 4`, two hidden cells | `3/4` | `√(9/8)`, exact | `split_obstruction` |
| `4 × 4`, hidden diagonal | `4/5` | `31/25`, exact | `diag_optimum`, `diag_obstruction` |
| `6 × 6`, four visible cells in a cyclic pattern per row | not computed | at least `169474583496739644/135395056062845371 > 5/4` | `circ_lower`, `circ_obstruction` |

For the `3 × 4` table the better completion is written out. Its rational factors match all ten visible cells and cost `307147/153600`, which is less than `2` (`rect_cheaper`, `rect_not_minimizer`).

The lower bounds use one idea. Take a matrix that is zero on visible cells. Every certificate has the same pairing with it, so its part perpendicular to `U` and `V` forces a minimum size on every residual (`resid_pairing`, `hole_lower_bound`). If the pairing is large enough, it also gives a better completion (`hole_descent`).

**Negative entries can be unavoidable.** None of these four examples has a nonnegative certificate of any size (`examples_need_negative_entries`). Two general rules apply when `Uc` and `Vc` are positive for some `c`:

* If the nonzero cells of a nonnegative certificate connect all rows and columns, the rank is at most one (`nonneg_connected_rank_one`).
* If the ratios `(Vd)ⱼ / (Vc)ⱼ` take more than `r` different values, every nonnegative certificate has residual norm at least one (`nonneg_many_ratios`).

## Check it yourself

```sh
sha256sum -c SHA256SUMS
lake build
lake env lean Audit.lean
lake env leanchecker --fresh HallGrassmannian
```

`lake build` treats every compiler warning as an error. `Audit.lean` reads all declarations from the compiled library: 472 theorems, 172 definitions and 2000 declarations in total (including generated ones) in 17 modules.

The audit fails if any of them uses an axiom besides `propext`, `Classical.choice` and `Quot.sound`, if the counts change, or if one of the main statements written out in the file no longer matches. `leanchecker --fresh` checks the library and everything it imports again with the Lean kernel.

## Modules

| File | Content |
| :--- | :--- |
| `FiniteSums.lean`, `CoreRatMatrix.lean`, `QuadraticForms.lean`, `NuclearNorm.lean` | Sums, matrices, norm bounds, costs of factorizations |
| `RankOneOddsWall.lean`, `HallRouting.lean`, `WeakHallUniqueness.lean` | The rank one test, routings, unique recovery |
| `TightCutLattice.lean`, `ResidualGraph.lean`, `CrossingCycles.lean` | Row sets with equality, the cycle criterion |
| `SignedAcceleration.lean`, `UniformStars.lean` | Signed and nonnegative optima |
| `BibdConverse.lean` | Block designs |
| `GrassmannianRankRWall.lean` | Every rank |
| `HoleCertificates.lean`, `RankTwoObstructions.lean` | Rank two examples |
| `MandatoryNegativity.lean` | Limits of nonnegative certificates |

## Limits

* All entries are rational. Irrational values are stated as polynomial tests on rational numbers.
* The nuclear norm is defined through factorization costs. `NucLt X c` says that some rational factorization of `X` costs less than `c`.
* At rank two, `A < B` is claimed only for row sets with a hidden rectangle. In the `3 × 4` example the first two rows together see every column, and there only `A ≤ B` holds (`rect_full_cut_singular`).
* That no smaller table shows the rank two failure is not proved here.

## Related work

Parts of this subject are known, and no claim of priority is made. Haemers bounded eigenvalues of block partitions by interlacing. Alon and Chung used the second eigenvalue to control edges between vertex sets. Xiao and Boyd studied weights, including negative ones, that make averaging on a network fastest.

Cosse and Demanet studied rank one completion with semidefinite relaxations ([arXiv:1801.00368](https://arxiv.org/abs/1801.00368)). Capponi and Stojnic studied when the nuclear norm recovers a table with one hidden block ([arXiv:2401.00578](https://arxiv.org/abs/2401.00578)); their equations 17 to 19 and 27 already contain the product of two projected Gram factors that corresponds to the bound for one row set here.
