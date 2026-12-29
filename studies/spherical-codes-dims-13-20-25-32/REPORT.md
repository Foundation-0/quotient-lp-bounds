# Exact-rational spherical codes: dimensions 13 to 20 and 25 to 32

280 distinct, nonredundant improvements clear the twelve-place ceilings in Henry Cohn's table at spherical-codes.org, pinned on 29 December 2026. The independent verifier checked 44,410 rational unit vectors and 3,714,523 unordered pairs per run. All three interpreter modes passed with byte-identical stdout. Every requested dimension has at least three improvements.

These are constructive upper bounds on the minimum possible maximum inner product. Their novelty is relative to the archived public comparisons. No submission was made. Worldwide priority, optimality, and table acceptance remain open.

## Results by dimension

The first dimension range (13 to 20) contributes 80 improvements and 1,080,169 pairs. The second range (25 to 32) contributes 200 improvements and 2,634,354 pairs. "Explicit" and "inherited" describe the old benchmark. "Design" and "refined" describe the new starting geometry. A tick is 10^-12.

| Dimension | Explicit | Inherited | Design | Refined | Wins | Exact pairs | Largest drop in ticks |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 13 | 11 | 0 | 0 | 11 | 11 | 139,257 | 7 |
| 14 | 6 | 0 | 0 | 6 | 6 | 81,034 | 1 |
| 15 | 3 | 0 | 0 | 3 | 3 | 43,892 | 3 |
| 16 | 15 | 0 | 0 | 15 | 15 | 254,846 | 1 |
| 17 | 17 | 1 | 0 | 18 | 18 | 220,404 | 52,691 |
| 18 | 12 | 0 | 0 | 12 | 12 | 167,894 | 2 |
| 19 | 4 | 4 | 4 | 4 | 8 | 51,091 | 8 |
| 20 | 2 | 5 | 0 | 7 | 7 | 121,751 | 84 |
| 25 | 20 | 0 | 0 | 20 | 20 | 219,685 | 90 |
| 26 | 30 | 1 | 3 | 28 | 31 | 386,333 | 4,247,362 |
| 27 | 30 | 1 | 1 | 30 | 31 | 410,460 | 6,146,300 |
| 28 | 16 | 0 | 0 | 16 | 16 | 234,353 | 86 |
| 29 | 27 | 0 | 0 | 27 | 27 | 377,452 | 96,511 |
| 30 | 24 | 0 | 0 | 24 | 24 | 271,583 | 5,069,306 |
| 31 | 18 | 2 | 0 | 20 | 20 | 302,388 | 1,597,851 |
| 32 | 30 | 1 | 0 | 31 | 31 | 432,100 | 1,310,150,505 |
| **All** | **265** | **15** | **8** | **272** | **280** | **3,714,523** | **1,310,150,505** |

Each improved ceiling is strictly lower than every larger new ceiling in its dimension. Removing points from any larger new code therefore cannot supply the reported smaller ceiling by monotonicity alone.

### Twelve gains of at least one million ticks

| Dimension | Size | Source size | Old | New | Drop in ticks | Maximizing pair |
|---:|---:|---:|---:|---:|---:|---:|
| 32 | 178 | 179 | 0.120307105730 | 0.118996955225 | 1,310,150,505 | 96-136 |
| 32 | 177 | 177 | 0.119524059424 | 0.118758823604 | 765,235,820 | 99-175 |
| 32 | 191 | 191 | 0.127700806188 | 0.127694275843 | 6,530,345 | 36-42 |
| 27 | 112 | 112 | 0.090635278280 | 0.090629131980 | 6,146,300 | 4-66 |
| 30 | 149 | 149 | 0.105508659379 | 0.105503590073 | 5,069,306 | 32-39 |
| 30 | 177 | 177 | 0.127643553945 | 0.127638933967 | 4,619,978 | 66-88 |
| 32 | 192 | 192 | 0.127851886373 | 0.127847330114 | 4,556,259 | 17-158 |
| 27 | 133 | 133 | 0.110390121716 | 0.110385681329 | 4,440,387 | 8-60 |
| 26 | 182 | 182 | 0.142703323869 | 0.142699076507 | 4,247,362 | 82-177 |
| 32 | 193 | 193 | 0.127942324780 | 0.127938429203 | 3,895,577 | 123-158 |
| 31 | 189 | 190 | 0.128222883465 | 0.128221285614 | 1,597,851 | 57-94 |
| 27 | 184 | 184 | 0.141961576171 | 0.141960441928 | 1,134,243 | 8-125 |

Of the 280 decreases, 189 are one tick, 91 are at least two ticks, and 35 are at least 100 ticks. All 280 clear their new ceilings by more than 4.383828 x 10^-15.

## Eight improvements from algebraic starts

Four use Reed-Muller code lifts in dimension 19, building on the Ericson-Zinoviev 96-point construction and Cohn's 102-point extension. Three use a Butson matrix in dimension 26, building on Drew Garman's (25,72) reference. One uses an affine plane of order five in dimension 27, drawing on Cohn's (25,55) and (26,57) and Crawford's (27,58).

| Dimension | Size | Source size | Old | New | Drop in ticks | Maximizing pair |
|---:|---:|---:|---:|---:|---:|---:|
| 19 | 95 | 102 | 0.142857142858 | 0.142857142850 | 8 | 31-33 |
| 19 | 96 | 102 | 0.142857142858 | 0.142857142853 | 5 | 31-33 |
| 19 | 97 | 102 | 0.142857142858 | 0.142857142856 | 2 | 33-65 |
| 19 | 98 | 102 | 0.142857142858 | 0.142857142857 | 1 | 25-29 |
| 26 | 72 | 72 | 0.067311028588 | 0.067311028490 | 98 | 18-45 |
| 26 | 73 | 74 | 0.067311028589 | 0.067311028560 | 29 | 31-61 |
| 26 | 74 | 74 | 0.067311028589 | 0.067311028570 | 19 | 48-72 |
| 27 | 59 | 59 | 0.039966730086 | 0.039966671416 | 58,670 | 37-58 |

## Public-coordinate refinements

The 272 refinements contribute 3,686,493 pairs from 261 distinct public starting files. Eleven additional witnesses follow a deletion and fresh optimization. Seed credits by resulting size: 264 to Joseph Ryan Crawford, seven to Henry Cohn, one to Antoine Jay.

At (32,179) the new ceiling after refinement is 0.120306720837. Removing one point and reoptimizing lowers the 178-point ceiling by 1,310,150,505 ticks relative to the public 179-point file. Removing another point and optimizing again beats the explicit (32,177) entry by 765,235,820 ticks.

## Exact rational proof

The builder treats each archived decimal direction as an exact fraction, clears denominators within each row, and applies a rationalizing projection that preserves the unit-norm condition exactly. The certificates store rows `[q, x1, ..., xd]` representing `x/q` with integer arithmetic throughout.

The verifier imports no study module, uses integer and Fraction arithmetic, and never reconstructs the builder's projection. It checks every positive denominator and exact norm, and uses modular pivots modulo 1,000,000,007 to prove full rank.

For each pair it forms signed integer dot products compared by cross multiplication. It maximizes the cosine by cross multiplication, recording the first maximizing pair and its multiplicity.

The 18 adversarial tests include adding one to a numerator, rotating a copy of a unit vector by a small rational rotation, repeating a point, altering the denominator, losing a column or point, changing the dimension, forging a bound or contact, malformed JSON, and threshold edge cases. Every mutation was rejected for its intended reason in each interpreter mode.

## Verification receipts

CPU-only runs used `CUDA_VISIBLE_DEVICES=""` and single-threaded numerical libraries. The R4 receipt records CPython 3.14.8, start and exit times in UTC, and SHA-256 digests.

| Interpreter mode | Exit | Status |
|---|---|---|
| `python3 -I -B` | 0 | PASS |
| `python3 -I -O -B` | 0 | PASS |
| `python3 -I -B -W error` | 0 | PASS |

The three verifier transcripts are byte-identical (SHA-256 `d4605930238c7f37dc36c115aa6370124bddc908901e6f1242010a1c2154f1d6`). Eighteen deliberate corruptions were rejected. The supplemental audit confirmed all 280 slacks exceed 24 / 2^53.

## Scope and novelty

The lattice shells, code families, stereographic identity, local optimization, and point deletion are established techniques. The concrete contribution is the set of 280 rational witnesses with strict displayed improvements at the pinned date. No new general optimality theorem, universal construction guarantee, or LP/SDP upper bound on cardinality is claimed.

The full comparison ledger is in [comparisons.csv](comparisons.csv). Individual certificates are in [codes/](codes/).
