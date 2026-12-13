# Exact-$\mathbb{Q}$ Reciprocal Scaling, Sparse Farkas Reduction, Coupled Peeling & Spherical Delsarte LP Duals

Pure Python 3.10+ standard library, zero-float, zero-division-operator exact rational verification bundle extending `Foundation-0/quotient-lp-bounds` without altering any root `SHA256SUMS`-pinned files or existing study bundles.

## Scope & Distinction from Existing Studies

This study complements [`studies/exact_farkas_delsarte_bench/`](../exact_farkas_delsarte_bench/) (which covers binary Hamming Krawtchouk coding LPs, $N=48$ cyclic quotient flow, $355/113$ interval-cone Farkas infeasibility, and wall-clock timings) and [`timecut_duality/`](../../timecut_duality/) by certifying a distinct exact-arithmetic corpus with **zero wall-clock or hardware timing claims**:

1. **Exact Reciprocal Diagonal Scaling ($D_+ D_- = I$):** Certifies exact preservation of LP primal feasibility, primal objective, recovered exact solution ($x_{\text{rec}} = x_{\text{direct}}$), and Farkas dual infeasibility across ill-conditioned $d \times d$ systems ($d \in \{2, 4, 8, 12, 16\}$), compressing max rational bit-length (`27 -> 5` at $d=2$ up to `167 -> 10` at $d=16$).
2. **Carathéodory Conic Pivot Reduction ($|\operatorname{supp}(y')| \le \operatorname{rank}(A) + 1$):** Reduces dense Farkas rays ($m = d + 4$ constraints, $d \in \{2, 4, 8, 12, 16\}$) in 3 exact-$\mathbb{Q}$ RREF nullspace steps to sparse support $d + 1 = \operatorname{rank}(A) + 1$ while cross-checking matrix rank against fraction-free Bareiss elimination.
3. **32-State Coupled 2-Resource Peeling & $8 \times 5$ 1-Cochain Farkas Pruning:** Certifies zero-gap 3-layer quotient peeling ($\pi_x \to \pi_y \to \pi_{\text{imbalance}}$, $\sum_s H(s) = \sum_s d^*(s) = 124$, pointwise match across all 32 states) and exact 2-step conic reduction of an $8 \times 5$ rank-3 1-cochain Farkas ray (`|supp|: 6 -> 5 -> 2 <= 4`, $b^\top y' = -4 < 0$) alongside $D_+ D_- = I$ scaling invariance.
4. **Frank–Tardos Degree-Quarantine Boundary ($D = (d+1)^6$):** Documents the rational bit-growth boundary $D(d) = (d+1)^6 \in \{64, 729, 4096, 15625\}$ for $d \in \{1, 2, 3, 4\}$, where compression modulus exponent $M = D + 1 \ge 65$ exceeds 64-bit word integers (`2^65 > 2^64`).
5. **Spherical Gegenbauer Delsarte LP Duals:** Certifies exact cross-polytope PSD optimality ($N \le 2d$ for $d \in \{4, 8\}$), the $E_8$ kissing bound on $S^7$ ($N \le 240$ via degree-6 Gegenbauer expansion), and the $S^3$ angular cap bound ($s = 17/21 > (1+\sqrt{5})/4 \implies N \le \lfloor 28800/217 \rfloor = 132 < 720$).

## Pure-$\mathbb{Z}/\mathbb{Q}$ & Security Verification Guarantees

- **Closed-Allowlist AST Self-Audit:** `verify_reciprocal_farkas.py` reads its own regular source via `O_NOFOLLOW | O_NONBLOCK` + `fstat(S_ISREG)` and fails closed on `ast.Div` (`/`), `ast.FloorDiv` (`//`), `ast.Mod` (`%`), `ast.Assert`, `ast.FormattedValue.format_spec`, `float`/`complex` literals, negative or non-constant `ast.Pow` / `pow(...)`, reflection/dunder attributes, unallowlisted imports or aliases, string/1-arg/kwarg `Fraction(...)` calls, and unguarded `json.loads(...)`.
- **Strict JSON & Deterministic Certificate Binding:** Refuses symlinks, FIFOs, directories, CRLF line endings, duplicate keys, floats, `NaN`/`Infinity`, $>1024$-digit integers, nesting depth $>32$, $>1\text{ MiB}$ files, and host path leaks. Every `--check` recomputes the exact-$\mathbb{Q}$ certificate from scratch and requires raw-bytes and type-strict equality.

## Reproduce and Verify

```sh
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  PYTHONDONTWRITEBYTECODE=1 python3 ${flags} \
    studies/reciprocal_scaling_sparse_farkas/verify_reciprocal_farkas.py --check --require-pinned
  PYTHONDONTWRITEBYTECODE=1 python3 ${flags} \
    tests/test_reciprocal_scaling_sparse_farkas.py -v
done
python3 -O -B -m unittest discover -s tests -p 'test_*.py' -v
```

## What Is Not Proved

- Strongly polynomial iteration counts under Frank–Tardos rounding rely on exact rational arithmetic (`pure_rational_ram_only`) because $D(d) = (d+1)^6$ yields modulus $2^{D+1} > 2^{64}$ for all $d \ge 1$.
- The spherical Delsarte dual certificates prove upper bounds for the verified dimensions/caps ($N \le 2d$ at $d \in \{4,8\}$, $E_8 \le 240$, $S^3$ cap $17/21 \implies N \le 132 < 720$); they do not claim general spherical-code bounds in unverified dimensions.
- The 32-state peeling zero-gap theorem certifies the supplied 32-state coupled 2-resource transition graph under the $(\pi_x, \pi_y, \pi_{\text{imbalance}})$ quotient chain rather than arbitrary unverified state spaces.
