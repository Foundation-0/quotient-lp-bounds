# Subspace and Covering Code Bounds: Infinite Families

Exact rational verification of improved upper bounds for subspace codes and lower bounds for covering codes, with machine-checked Lean 4 theorems. This study reports 207 strict improvements over the strongest located published comparisons, including two polynomial bounds that hold for infinitely many field sizes and dimensions.

## What This Is

Subspace codes are sets of subspaces of a vector space where any two distinct subspaces have small intersection dimension. Covering codes are sets of vectors where every vector in the space is within a fixed Hamming distance of some codeword. This package provides:

1. **Improved upper bounds on subspace codes** $A_q(n,d;k)$ for 48 base parameter sets across 10 field sizes, plus 156 consequences via Johnson-type recursions, and 3 improved lower bounds on covering codes $K_q(n,R)$.
2. **Two infinite-family theorems**: a universal polynomial bound for $A_q(10,6;4)$ valid for all prime powers $q \ge 3$, and a bivariate bound for $A_q(3k-2, 2k-2; k)$ valid for all prime powers $q \ge 2$ and all $k \ge 4$.
3. **A Lean 4.37.1 formalization** (`lean/SubspaceCoveringBounds.lean`, pure-`Init`, 53 theorems, 0 sorry/axiom/admit/native_decide/unsafe, `leanchecker --fresh` RC=0) with the algebraic core of both infinite-family arguments and the finite covering-code dual certificates.
4. **An exact Python verification suite** that replays every certificate from scratch using only integer and rational arithmetic, rejecting 51,518 mutated inputs across three independent interpreter modes.

## Key Results

### Infinite Families

For every prime power $q \ge 3$, writing $U = q^{12}+q^9+q^8+q^6+q^5+q^4+1$:

$$A_q(10,6;4) \le U - 2q^4(q-1) + 1.$$

For every prime power $q \ge 2$ and every $k \ge 4$, with $n = 3k-2$, $A = [n-1]/[k-1]$, $z = q^{k-4}$:

$$A_q(n, 2k-2; k) \le \left\lfloor\frac{A[n]-1-\operatorname{isqrt}((q^5-4)^2 z^3 [k]^2)}{[k]}\right\rfloor.$$

Both strictly improve the strongest located general bounds throughout their respective families.

### Finite Improvements

| Parameter | Prior best located | New bound | Gain |
|---|---:|---:|---:|
| $A_3(10,6;4)$ | 558,731 | 558,370 | 361 |
| $A_4(10,6;4)$ | 17,110,259 | 17,108,359 | 1,900 |
| $A_5(10,6;4)$ | 246,503,728 | 246,497,039 | 6,689 |
| $K_2(27,2)$ | 380,673 | 380,750 (lower) | 77 |
| $K_4(8,1)$ | 2,731 | 2,737 (lower) | 6 |
| $K_4(10,1)$ | 34,953 | 35,031 (lower) | 78 |

The full tables are in `results/subspace_n1_table.csv` (204 exact comparisons) and `results/covering_n1_table.csv` (3 strict improvements).

## Repository Layout

```
.
├── lean/                          Lean 4.37.1 formalization
│   ├── SubspaceCoveringBounds.lean  (pure-Init, 0 sorry/axiom/admit)
│   ├── lakefile.toml
│   └── lean-toolchain             (leanprover/lean4:v4.37.1)
├── certificates/                  Exact proof certificates (JSON)
│   ├── subspace/                  Moment, pair, plane, recurrence certificates
│   ├── covering/                  LP dual certificates for covering bounds
│   └── upper/                     Construction verification data
├── results/                       Comparison tables (CSV)
├── search/                        Proof derivations and helper modules
├── prior_art/                     Comparator sources and transcriptions
├── verify_subspace_covering_wave2_exact.py  Main entry point
├── verify_subspace.py             Subspace certificate verification
├── verify_cover.py                Covering lower-bound verification
├── verify_upper.py                Covering upper-bound (construction) verification
├── run_r4.py                      3-mode parity runner
├── R4.txt                         Replay receipt
└── SHA256SUMS                     File integrity manifest
```

## Reproduce

Requires Python 3.10+ (standard library only, zero external dependencies, zero floats).

```sh
export CUDA_VISIBLE_DEVICES=""
python3 -I -B verify_subspace_covering_wave2_exact.py
python3 -I -B run_r4.py
sha256sum -c SHA256SUMS
```

`run_r4.py` executes the full audit under three interpreter modes (`-I -B`, `-I -O -B`, `-I -B -W error`) and confirms byte-identical output. Each run rejects 51,518 mutated inputs. `R4.txt` records the receipt.

For the Lean formalization:

```sh
cd lean
lake build
lake env leanchecker --fresh SubspaceCoveringBounds
```

## Method Summary

The subspace bounds use a codimension-two section argument. Trim to the first excluded size $M$. Point deficits from the partial-spread cap have sum $D$ and square sum $Q$. An integral inequality on section counts, affine increasing in $Q$, combined with a largest-deficit point argument on uncovered lines, bounds $Q$ and hence $M$. The universal $q \ge 3$ polynomial and the bivariate all-$k$ identity are verified by exact coefficient comparison in `search/codim.md` and `codim.py`.

The covering lower bounds use exact rational LP duality. For binary length 27, a noncenter root parity argument combines with 19 Krawtchouk rows and five products of local slacks. The 153 dual certificates cover all binary lengths 14-38 at radii 2-4 and ternary/quaternary lengths 6-18 at radii 1-3.

## What Is Not Claimed

- No optimality of the codes or worldwide priority is claimed. All comparisons are against the strongest located published tables and public releases as of 29 December 2026.
- The Lean formalization takes explicit geometric incidence, covariance, and distance-row hypotheses. The finite-field geometry and Fourier derivations remain in the mathematical notes (`search/`) and the exact Python replay.
- OBSTRUCTION results show that specified scalar relaxations accept witnesses at the reported sizes. Realizability of the corresponding codes remains open.
