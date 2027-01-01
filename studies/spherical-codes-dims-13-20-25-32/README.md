# Exact rational spherical codes in dimensions 13 to 20 and 25 to 32

This study ships 280 spherical code configurations whose maximum inner product falls below the twelve-place rounded bound in Henry Cohn's table at spherical-codes.org, pinned on 29 December 2026. Every configuration uses exact rational coordinates on the unit sphere. An independent Python verifier checks all 3,714,523 inner-product pairs across 280 certificate files using integer arithmetic only.

## Results

| Dimension | Improved sizes | Exact pairs |
|---:|---:|---:|
| 13 | 11 | 139,257 |
| 14 | 6 | 81,034 |
| 15 | 3 | 43,892 |
| 16 | 15 | 254,846 |
| 17 | 18 | 220,404 |
| 18 | 12 | 167,894 |
| 19 | 8 | 51,091 |
| 20 | 7 | 121,751 |
| 25 | 20 | 219,685 |
| 26 | 31 | 386,333 |
| 27 | 31 | 410,460 |
| 28 | 16 | 234,353 |
| 29 | 27 | 377,452 |
| 30 | 24 | 271,583 |
| 31 | 20 | 302,388 |
| 32 | 31 | 432,100 |
| **All** | **280** | **3,714,523** |

The largest decrease is at 178 points in dimension 32. The old ceiling of 0.120307105730, inherited from 179 points, drops to 0.118996955225. A further deletion and optimization produces a 177-point code with ceiling 0.118758823604.

Eight improvements use algebraic constructions (Reed-Muller lifts in dimension 19, a Butson matrix in dimension 26, an affine plane in dimension 27). The other 272 refine publicly posted coordinate files from spherical-codes.org. Seed credits: 264 to Joseph Ryan Crawford, seven to Henry Cohn, one to Antoine Jay.

## Verification

Three interpreter modes pass with byte-identical stdout:

```bash
export CUDA_VISIBLE_DEVICES=""
python3 -I -B verify_spherical_codes.py
python3 -I -O -B verify_spherical_codes.py
python3 -I -B -W error verify_spherical_codes.py
```

The verifier rejects all 18 deliberate corruptions, checks full rank via modular pivots modulo 1,000,000,007, and pins the SHA-256 of every input file. No bare assertions, no floating-point arithmetic. The receipt in `receipts/R4.txt` records the run.

```bash
sha256sum --check --quiet SHA256SUMS
(cd codes && sha256sum --check --quiet SHA256SUMS)
python3 -I -B audit_release.py
bash run_r4.sh
bash replay.sh
```

## Data format

Each JSON file in `codes/` stores the dimension `d`, point count `N`, method, source size `source_N`, the old ceiling `cohn`, the exact maximum cosine as a reduced fraction `maximum`, the first maximizing `pair` (one-based), its `multiplicity`, and the `vectors`.

Each vector row is `[q, x1, ..., xd]` representing the unit vector `(x1, ..., xd) / q` with `q > 0` and `sum(xi^2) = q^2`. Read the integer tokens at arbitrary precision.

`comparisons.csv` indexes every certificate against its public source row. It includes the old and new ceilings, the tick decrease, a 24-place interval enclosing the exact maximum, seed provenance, and construction notes.

## Scope

These are constructive upper bounds on the minimum possible maximum inner product, relative to the archived public ceilings on spherical-codes.org as of 29 December 2026. No submission was made to the site. Worldwide priority, optimality, and table acceptance remain open. Dimensions 21 to 24 are excluded from this study.

See [REPORT.md](REPORT.md) for the full technical report.
