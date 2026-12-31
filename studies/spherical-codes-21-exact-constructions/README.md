# Exact Spherical Codes in Dimensions 22 and 23

This study adds 21 spherical code constructions that improve published bounds in the [Table of Spherical Codes](https://spherical-codes.org/) maintained by Henry Cohn. A spherical code is a set of points on the unit sphere, and its score is the largest inner product between two distinct points, so smaller scores are better.

Every construction here uses points with exact rational coordinates, and every check runs in exact integer and rational arithmetic, so no floating-point error enters the verification at any point.

## Results

Each row gives a dimension, a cardinality, the previously published bound, and the new certified bound. All decimals are rounded upward to twelve decimal places, matching the table's acceptance rule, and every new value is strictly smaller than the published value it replaces.

| d | N | Published bound | New certified bound |
|---:|---:|---:|---:|
| 22 | 75 | 0.083333321211 | 0.083333320701 |
| 22 | 76 | 0.083333330851 | 0.083333330767 |
| 22 | 77 | 0.083333333330 | 0.083333332263 |
| 22 | 78 | 0.083333333333 | 0.083333333136 |
| 22 | 79 | 0.083333333334 | 0.083333333136 |
| 23 | 87 | 0.090831494318 | 0.090812346978 |
| 23 | 88 | 0.090895083541 | 0.090862910761 |
| 23 | 89 | 0.090905600462 | 0.090905416822 |
| 23 | 90 | 0.090908501782 | 0.090905416822 |
| 23 | 91 | 0.090908933437 | 0.090908268032 |
| 23 | 92 | 0.090909075073 | 0.090908268032 |
| 23 | 93 | 0.090909084227 | 0.090909019067 |
| 23 | 94 | 0.090909090908 | 0.090909019067 |
| 23 | 95 | 0.090909090909 | 0.090909075091 |
| 23 | 96 | 0.090909090910 | 0.090909075091 |
| 23 | 97 | 0.090909090910 | 0.090909089501 |
| 23 | 98 | 0.090909090910 | 0.090909089501 |
| 23 | 99 | 0.090909090910 | 0.090909090602 |
| 23 | 100 | 0.090909090910 | 0.090909090602 |
| 23 | 101 | 0.090909090910 | 0.090909090901 |
| 23 | 102 | 0.090909090910 | 0.090909090901 |

The largest improvement sits at dimension 23 with 88 points, where the bound drops from 0.090895083541 to 0.090862910761. Because the squared chordal distance between unit vectors is 2 minus twice the inner product, a smaller score also means a larger minimum separation, which is what a nearest-neighbor decoder relies on.

## How the constructions work

Both families start from finite geometry and then perturb it. The dimension 22 family builds the Witt design, a set of 77 six-element blocks obtained by testing divisibility by a degree 11 polynomial over the binary field, and turns each block into an integer vector.

The dimension 23 family starts from the Higman-Sims configuration, 100 points built from the same 77 blocks plus 23 extra points. These are classical objects, and the improvement comes from what is done to them.

Selected pairs of points are displaced along carefully chosen directions with exact rational parameters, which lowers the inner products that were previously tight, while the remaining points receive a common displacement.

A second realization then replaces every coordinate with an exact rational point on the unit sphere, using the identity (r^2 - b)^2 + 4 r^2 b = (r^2 + b)^2, so unit norm holds exactly rather than approximately.

The verifier reconstructs every coordinate from the source and checks all pairwise inequalities in exact integer arithmetic. It requires an exact count of tight pairs, 1,005 in dimension 22 and 1,650 in dimension 23. It also runs ten corruption tests, covering removed points, duplicated points, zeroed coordinates, sign flips, and falsified cosine claims, and rejects every one.

## Verification

```bash
bash check.sh
```

The script runs the verifier under three isolated Python modes and compares the SHA-256 of each stdout against a pinned value. All three must print PASS with hash 9cde147e49a4fb600687770b083d668369befd4ebf8dfd8ef21c48b8e7a4dea5.

Across all 21 constructions the verifier checks 85,491 pairs per realization and prints a canonical data hash of 2287a5b1b6a64fca4c3c33e0b7e88b0a8a95d8b133f9f19c84a290fe349ddb5b. Python 3.10 or newer is required, standard library only, with no downloads.

## Codebook exporter

The exporter writes any supported construction as JSON with exact integer coordinates over a common denominator:

```bash
python3 -B export_codebook.py 23 88 > codebook_23_88.json
```

Supported ranges are dimension 22 with cardinalities 75 to 79 and dimension 23 with cardinalities 87 to 102. Each record also carries the exact maximum cosine, the exact minimum squared distance, and the exact decoding radius as reduced fractions. Converting to a floating-point format changes the geometry, so separation should be re-checked after any rounding.

## Files

| File | Purpose |
|---|---|
| `verify_spherical_codes.py` | Standalone exact verifier, standard library only |
| `export_codebook.py` | JSON codebook exporter built on the verifier |
| `check.sh` | Three-mode isolated replay against the pinned stdout hash |
| `SHA256SUMS` | SHA-256 of every file in this directory |

## What is not claimed

These are explicit construction records relative to the published table as inspected on 2026-12-29. The table changes over time, so the verifier embeds the baseline values it compared against and the replay stays offline.

No global optimality, no improved kissing number, and no improved sphere-packing density is claimed, and nothing was submitted to the external table. Two of the improved entries, 22/79 and 23/102, replace published configurations that were already marked suboptimal, and the dimension 23 entries from 96 to 101 inherit their baselines by deletion from the 102-point configuration.
