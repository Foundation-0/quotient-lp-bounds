# Grouping the states of a Markov chain: exact defects, exact rollout, and two contractions that must alternate

This folder is a self-contained Lean 4 project with no external library. It studies what is lost when the states of a finite Markov chain are grouped, and proves exact formulas for the loss. All numbers are rational.

## Plain-English overview

### Grouping states, and what can go wrong

A Markov chain moves between states with fixed probabilities. Suppose we put the states into blocks and only watch the current block. We can average the transition probabilities inside each block and get a smaller chain. Is the smaller chain faithful?

After one step it always is, on average. After two steps it may not be. The state inside the block still matters, and the small chain has forgotten it. The *two-step defect* is the true two-step block chain minus the square of the small chain.

### The defect has two sources with opposite signs

Every chain splits in one way into two parts:

- a **reversible** part, which looks the same run forwards or backwards;
- a **curl** part, which changes sign when time is reversed. It carries the net circulation.

Each part can leak across the grouping. Call the two leaks `A` and `B`. The trace of the two-step defect compares, summed over blocks, how often the chain is back in its block after two steps with what the small chain predicts. It is exactly

```
|A|^2 - |B|^2
```

Reversible leakage makes the chain return too often. Circulation makes it return too rarely. The two can cancel, and then the grouping looks perfect although neither part respects it.

### All later steps follow from the first

The defect after `t` steps is an exact finite sum. Each term says when the chain first leaves the block-averaged description, how long it stays outside, and when it comes back. This gives a bound that grows no faster than `t (t - 1) / 2` times the product of the two one-step defects.

### Two ways to shrink a chain

- **Contract time.** If the next state is certain, skip ahead to the next real choice.
- **Merge states.** If two states have the same outgoing law and the same incoming law, treat them as one.

Each stalls when repeated alone. On an explicit chain with 18 states, contracting stops at 12, merging stops at 18 (or 12, if only outgoing laws are compared), and merging before contracting stops at 12 (or 6). Contract, merge, contract reaches the true 2-state chain exactly.

## Terms

- **Weight** `p`: one positive number per state, invariant under the chain where stated.
- **Adjoint**: `(X^*) j i = p i * X i j / q j`. For a chain this is the time reversal.
- **Norm** `hsq`: `|X|^2`, the sum of `p i * (X i j)^2 / q j`.
- **Lift, average, projection**: `S = lift`, `R = avg`, `Q = S R`, and `Q' = 1 - Q`.
- **Quotient**: `R P S`. **Defect after `t` steps**: `E_t = R P^t S - (R P S)^t`.
- **Leaks**: `A = Q' P_rev Q` and `B = Q' P_curl Q`.
- **One-step defects**: `L_fwd = Q' P S` and `L_bwd = R P Q'`.

## Theorem index

Names are in the namespace `DeepCoarseGraining`, or in `DeepCoarseGraining.Chain` for the list-based chains. Sizes are arbitrary and finite unless a row gives numbers.

### Weighted geometry

| Lean theorem | Statement |
|---|---|
| `hodge_split`, `hodge_unique` | `P = P_rev + P_curl`, and the split is unique |
| `hodge_orthogonal`, `hodge_pythagoras` | The parts are orthogonal, so the squared norms add |
| `jensen_contraction` | A chain does not increase the norm weighted by an invariant weight |
| `weighted_cs`, `hs_cs`, `hsq_mul_le` | Cauchy-Schwarz, and `\|X Y\|^2 <= \|X\|^2 \|Y\|^2` |

### Defect calculus

These hold for every square rational matrix `P`, every positive weight and every partition. `P` need not be stochastic.

| Lean theorem | Statement |
|---|---|
| `defect_two` | `E_2 = L_bwd L_fwd` |
| `hodge_block`, `hodge_block_parts` | `S E_2 R = (A*A - B*B) + (A*B - B*A)`, the self-adjoint and skew-adjoint parts |
| `trace_law` | `tr E_2 = \|A\|^2 - \|B\|^2` |
| `parallelogram_law` | `(\|L_fwd\|^2 + \|L_bwd\|^2) / 2 = \|A\|^2 + \|B\|^2` |
| `asymmetry_law` | `(\|L_fwd\|^2 - \|L_bwd\|^2) / 4 = <A, B>` |
| `product_bound` | `\|E_2\|^2 <= (\|A\|^2 + \|B\|^2)^2 - 4 <A, B>^2` |
| `commute_iff_leaks_zero`, `leaks_zero_iff_defects` | `P` commutes with `Q` iff `A = 0` and `B = 0`, iff both one-step defects vanish |
| `Lfwd_zero_iff` | Forward lumpability is exactly `B = -A` |
| `trace_curlScale` | With the curl scaled by `g`: `tr E_2 = \|A\|^2 - g^2 \|B\|^2`, for every chain |
| `curl_cancellation` | If `B = -A` or `B = A`, then `E_2` scales by exactly `1 - g^2` |

### Many steps

| Lean theorem | Statement |
|---|---|
| `renewal_identity` | For every `t >= 2`: `E_t` is the sum over `j + r <= t - 2` of `(R P S)^j L_bwd (Q' P Q')^r L_fwd (R P^(t-2-j-r) S)` |
| `rollout_bound` | `\|E_t\|^2 <= (t (t - 1) / 2)^2 \|L_bwd\|^2 \|L_fwd\|^2` for every chain with an invariant weight |
| `rollout_bound_mixing` | If `Q' P Q'` contracts by `rho`, the weight `t (t - 1) / 2` improves to the sum of `rho^r` over `j + r <= t - 2` |
| `defect_zero_of_lumpable` | If either one-step defect vanishes, so does `E_t` for all `t >= 2` |

No extra contraction hypothesis is needed. All the contractions used in `rollout_bound` are proved from invariance.

### Contractions

| Lean theorem | Statement |
|---|---|
| `lossless`, `sameLaw_leaks_zero` | Merging states with equal two-sided laws loses nothing |
| `S1_idempotent` | After one two-sided merge, a second merge finds nothing |
| `schur_eq_follow`, `nilpotent_inverse` | Following certain steps computes a Schur complement |
| `schur_row`, `schur_none` | The contracted rows add to one. With nothing to remove, nothing changes |
| `Tdet_fixed_iff` | A chain is unchanged by temporal contraction iff every state is kept |
| `star_idempotent` | Each contraction, repeated until it stabilizes, is idempotent |
| `subdivision_power` | If each step of `P` is subdivided into `l` steps, then `l` steps give one copy of `P` in each phase |
| `strict_separation`, `varG2_T`, `varG2_S`, `varG2_TS`, `varG2_TST` | The 18-state separation in the table below |

| Contraction word on the 18-state chain | States, two-sided / forward-only | Mean length |
|---|---|---|
| none | 18 | 1 |
| temporal, once or twice | 12 | 3/2 |
| spatial, stabilized | 18 / 12 | 1 |
| spatial, then temporal | 12 / 6 | 3/2 |
| temporal, spatial, temporal | 2 / 2, equal to `[[3/4, 1/4], [1/4, 3/4]]` | 9/2 |

**Two single passes that are not idempotent.** It is tempting to say that one pass of either contraction is always enough. That is false in two of the three cases:

- `Tdet_not_idempotent`: a valid 6-state chain contracts to a certain 2-cycle, which contracts again to a single state.
- `S1_forward_not_idempotent`: a valid 4-state chain needs two passes when only outgoing laws are compared.

Only the two-sided merge is idempotent in one pass for every chain. The stabilized versions are idempotent in all cases.

### Chi-squared defect and reversibility

| Lean theorem | Statement |
|---|---|
| `l1_sq_le_chi2`, `l1_avg_sq_le` | The mean squared total deviation is at most the chi-squared defect |
| `chi2_zero_iff` | The chi-squared defect is zero iff the chain is forward lumpable |
| `cut_chi2`, `cut_trace` | On a 3-state reversible family: `chi^2 = e^2 / (2 d (1 - d))` and `tr E_2 = 2 e^2` |
| `cut_interior`, `cut_boundary`, `cut_ratios` | At `d = 1/2` the defect is `2 e^2`. At the tight cut `d = e` it lies between `e / 2` and `e`. A tenfold smaller `e` (from `1/10` to `1/100`) divides it by 100 in the first case and by 11 in the second |
| `quot_reversible` | Every quotient of a reversible chain is reversible, lumpable or not |
| `schur_reversible` | Every Schur complement of a reversible chain is reversible |
| `reversible_triangle`, `G3curl_not_mixture` | A reversible 3-state chain has `P01 + P12 + P20 <= 2`. A chain with sum `12/5` is not a mixture of two reversible chains |

### Exact examples

| Lean theorem | Example | Values |
|---|---|---|
| `cycle4_witness` | Directed 4-cycle, only curl | `tr E_2 = -1` |
| `fwd_witness`, `fwd_scaling`, `fwd_all_times` | Forward lumpable, `B = -A`, neither part lumpable | `\|A\|^2 = \|B\|^2 = 3/140`, `E_t = 0`, but the reversible part has trace `3/140` |
| `late_witness` | The defect first appears at step 3 | `\|L_fwd\|^2 = 2/9`, `\|L_bwd\|^2 = 8/27`, `E_2 = 0`, `E_3 != 0` |
| `blind_witness` | The reversible part alone suggests a wrong merge | `A = 0`, `\|B\|^2 = 4/9`, `tr E_2 = -4/9`, `chi^2 = 3/14` |
| `freq_greedy`, `freq_exact` | The most frequent neighbouring pair is the wrong one to merge | Pair `{2,3}` has frequency `3/11`, `chi^2 = 63/176`, `tr E_2 = -99/196`. Pair `{0,1}` never occurs and merges exactly |
| `bracket_excess`, `bracket_quotient` | 12 states, matched opening and closing symbols | Cutting where the next symbol is most uncertain costs `1/3` bit per symbol. Cutting after the closing symbol costs `0`. After merging, only closing symbols branch |

## Known results and what is added

Lumpability, exact lumpability and bisimulation, stochastic complements, Pinsker-type inequalities, and the additive reversible split are classical. See Kemeny and Snell, *Finite Markov Chains* (1960); Buchholz, *Exact and ordinary lumpability in finite Markov chains* (1994); Meyer, *Stochastic complementation, uncoupling Markov chains, and the theory of nearly reducible systems* (1989).

The specific refinements here are the signed trace law with its curl scaling, the parallelogram and asymmetry laws, the renewal sum with an explicit rational bound, the strict separation on the 18-state chain, and the examples. We have not seen them stated in this form. This is not a priority claim.

## How to check it

Needs only the Lean toolchain named in `lean-toolchain` (4.37.1).

```bash
cd certificates/hodge_lumpability_coarse_graining
sha256sum -c SHA256SUMS
lake build
lake env lean Audit.lean
lake env leanchecker --fresh DeepCoarseGraining
```

| Check | Result |
|---|---|
| `lake build` | exit 0, no warnings |
| `Audit.lean` | exit 0. 222 theorems, 128 definitions and 880 declarations in 12 modules. Only `propext`, `Classical.choice` and `Quot.sound` are used |
| Planted faults inside `Audit.lean` | a `sorry`, a declared axiom and a `native_decide` are each caught, and an honest proof is accepted |
| Throwaway copies with the same three faults in the library | the audit exits 1 for each |
| Throwaway copies with a wrong constant or sign | `lake build` fails for each of four |
| `leanchecker --fresh DeepCoarseGraining` | exit 0 |

The declaration count includes those that Lean generates. Concrete rational facts are settled by `decide +kernel`, so the kernel does the arithmetic and no compiled code is trusted.

## Limits

- **All statements are over the rationals.** Norms appear squared. There are no logarithms, so the relation between the chi-squared defect and relative entropy is not proved here.
- **The entropies in the 12-state example are rational** because every probability there is a power of `1/2`. The chunk entropy is that of a single chunk divided by its length, so the excess compares chunks treated as independent.
- **The 18-state separation is a statement about one chain.** It shows that the alternating word can be strictly better, not that it always is.
- **The executable contractions act on lists.** `S1_idempotent` and the Schur theorems are proved for matrices. No general theorem links the two forms.
- **Reversible mixtures** are treated for two chains on three states only.
