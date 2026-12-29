# Exact rational spherical codes in dimensions 21 to 24

This study ships 80 spherical code configurations whose maximum inner product falls below the twelve-place rounded bound in Henry Cohn's live table at spherical-codes.org, pinned on 29 December 2026. Every configuration uses exact rational coordinates on the unit sphere. An independent Python verifier checks all 2,824,408 inner-product pairs across 97 certificate files using integer arithmetic only.

## Results

| Dimension | Improved sizes | Notable examples |
|---:|---:|---|
| 21 | 1 | 355 points, refined from a public seed |
| 22 | 11 | 79-point Witt design lift: 0.083333333334 to 0.083333333327 |
| 23 | 62 | 100-point Higman-Sims lift; 188-point refinement: 0.161890033775 to 0.161886833776 |
| 24 | 6 | Refined from public seeds |

The 79-point configuration in dimension 22 lifts the Witt design S(3,6,22). Its maximum cosine lies in [0.083333333326233481446387996194, 0.083333333326233481446387996195], against the previous ceiling of exactly 1/12.

The 100-point configuration in dimension 23 lifts the Higman-Sims graph. The 188-point refinement starts from publicly posted coordinates and achieves the largest absolute decrease in the study.

Ten improvements use design lifts (Witt and Higman-Sims constructions). The other 70 refine publicly posted coordinate files. Each comparison identifies its seed source.

## Verification methodology

Each certificate file in `codes/` stores integer row vectors, a column weight vector, and squared row norms. The unit vector for row r has components r_j * sqrt(w_j) / sqrt(norm2). In every improvement the weights are all 1 and each squared norm is a perfect square, so every coordinate is exactly rational.

The verifier `verify_spherical_codes.py` runs with Python 3.10 or later, standard library only, no network access. For each unordered pair it computes the signed integer dot product and compares squared cosines by cross multiplication. It checks:

- Every dimension, point count, norm, and column weight
- Full rank via a pivot set modulo 1,000,000,007
- The exact maximum cosine as a reduced fraction
- A 30-place rigorous interval bracketing the maximum
- The twelve-place upward-rounded ceiling against the pinned public bound
- That 20 deliberate corruptions are all rejected

The verifier imports no generator or optimizer. It pins the SHA-256 of every input file, including the public table snapshots and coordinate sources.

## Prior art and attribution

The pinned comparison table comes from spherical-codes.org (HTML and plain-text snapshots, 29 December 2026). Coordinate seeds come from the public coordinate files on the same site. The pinned table credits 64 refined seeds to Joseph Ryan Crawford, five to Henry Cohn, and one to Antoine Jay.

The Witt and Higman-Sims constructions build on the binary Golay code and the S(3,6,22) design, both standard in the literature.

The offline literature screen covered 4,191 metadata rows from archived tables and found zero recorded values a full 10^-12 or more below the pin. This is a metadata screen, not an exact re-evaluation of every historical file.

## Scope

These are candidate improvements as of 29 December 2026. Public priority, acceptance by the table maintainers, and global optimality remain unestablished. No new upper-bound method or optimality theorem is claimed. The Delsarte LP bounds included as controls do not improve on published SDP bounds.

## Reproduction

```bash
export CUDA_VISIBLE_DEVICES=""
python3 -I -B verify_spherical_codes.py
python3 -I -O -B verify_spherical_codes.py
python3 -I -B -W error verify_spherical_codes.py
(cd codes && sha256sum -c SHA256SUMS)
sha256sum -c SHA256SUMS
```

All three interpreter modes must exit zero with byte-identical stdout. The receipt in `receipts/R4.txt` records the run. The file `SHA256SUMS` covers every file in this directory. The manifest `codes/SHA256SUMS` covers the certificate files.

`families.py` contains the analytic generators for the Witt, Higman-Sims, and Leech-derived constructions. `build_codes.py` rebuilds the certificates from saved search directions using exact integer arithmetic.

The optional numerical searches that produced the refined seeds are not included. The saved decimal strings in `prior_art/seeds/` are the inputs, and the verifier checks them directly against the certificates.

## Data format

Each JSON file in `codes/` contains the following fields.

- `rows`: integer row vectors, one per point
- `weights`: positive integer column weights
- `norm2`: squared norm of each row under the weighted metric
- `t2`: reduced numerator and denominator of the maximum squared cosine
- `pair`: first maximizing pair, one-based indices

- `multiplicity`: count of all maximizing pairs
- `interval`: 30-place lower and upper decimal endpoints
- `ceiling`: maximum rounded upward to twelve places
- `ticks`: change from the public bound in units of 10^-12, positive for an improvement
- `below_decimal`: whether the exact maximum falls below the public decimal

Read the integer tokens at arbitrary precision. JavaScript's default number parser loses precision here.
