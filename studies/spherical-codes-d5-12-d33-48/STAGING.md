# Staging and verification

Start with the [report](REPORT.md) and [comparison ledger](comparisons.csv). The [source inventory](prior_art/sources.csv) pins seven table snapshots. The [literature review](prior_art/literature/README.md) lists evidence and limitations.

## Verify offline

Run from this directory. The original run used CPython 3.14.8. The proof needs only standard Python. Generation uses Python 3.12 or later for integer dot products. The verifier includes a fallback for Python 3.10 and 3.11.

```bash
export CUDA_VISIBLE_DEVICES=""
sha256sum --check --quiet SHA256SUMS
python3 -I -B verify_spherical.py --tests-only
python3 -I -B verify_spherical.py --expect
./run_r4.sh
```

The optional argument to `--expect` is an alternate reference file. With the flag alone the program compares its complete ASCII output against [R4.txt](R4.txt). Without the flag it performs the same mathematical tests and prints the output.

Each replay in [run_r4.sh](run_r4.sh) runs the verifier and both independent historical screens, compares stdout across interpreter modes and checks the saved screen receipts. [Parity log](receipts/parity.txt)

## Rebuild from saved inputs

```bash
export CUDA_VISIBLE_DEVICES=""
./replay.sh
```

This builds in a new temporary directory with standard Python and a C11 compiler. The [rebuild receipt](receipts/rebuild.txt) records the result.

The rebuild reproduces the three lift files, every explicit code, the two comparison ledgers, public credit list, LP polynomials, all-degree measures and energy coefficients. It compares them byte for byte.

The optional numerical search has [separate instructions](search/README.md). Network retrieval is unnecessary for checking or rebuilding. Saved HTML and prior-source files are evidence and should remain unmodified.

## Review and scope

* [export_review.py](export_review.py) rebuilds the integer review directions for the 279 low-dimensional improvements and compares them to every corresponding certificate. The positive denominator in each certificate is removed because unit normalization cancels it. The numerator arrays preserve small gains that may disappear on rounding.

* [codes](codes/) contains 358 explicit arrays. [lifts](lifts/) contains 39 further constructions specified by integer masks and blocks. The low-dimensional ceilings and the high-dimensional embedding benchmarks are separate. [Source credits](prior_art/credits.csv) identify the original public seeds.

* [LP data](certificates/bounds.csv) use exact rational caps. The square and exchange columns give integer floors. A bracket flag of 1 means a separate rational measure confirms the all-degree two-point floor. A matched control has a concrete matching example or a signed coordinate basis. [Method](lp/README.md)

* [Energy bounds](certificates/energy.csv) apply to unordered pairs. The weight multiplies the potential at the antipodal endpoint. In [comparisons.csv](comparisons.csv) divide each integer tick count by one trillion to recover the associated quantity.

* This is a local research package. Public priority, table acceptance and licensing of third-party archives require separate consideration before publishing. No external submission was made.

The hash list covers the study files except itself. The verified materials contain no local build binaries.
