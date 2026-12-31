# Reproduction guide

Run from the directory containing this file. The [report](REPORT.md) summarizes the findings, [results.csv](results.csv) lists every requested parameter tuple, and the [source ledger](prior_art/README.md) explains the comparison limits. All deliverables are local. No submission or publication has been made.

## Check the package offline

```bash
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
export MKL_NUM_THREADS=1 NUMEXPR_NUM_THREADS=1 RAYON_NUM_THREADS=1
sha256sum -c SHA256SUMS
bash search/replay.sh
```

The replay uses Bash, `cmp`, `sha256sum` and Python's standard library. It was tested with CPython 3.14.8. It compares stdout byte for byte across all three runs, checks it against [R4.txt](R4.txt) and checks the three digests in [R4_modes.sha256](R4_modes.sha256). The names `plain`, `optimized` and `warnings` refer to temporary files in the script. The commands in order are

```bash
python3 -I -B verify_subspace_covering_exact.py
python3 -I -O -B verify_subspace_covering_exact.py
python3 -I -B -W error verify_subspace_covering_exact.py
```

Every run checks the two certificate inventories, 65 explicit witnesses, 33 in-memory mutations, both pinned comparison grids and the exact results table. The verifier imports no project code. The C programs check stacked ranks and ball bitmaps. Python checks RREF with projective point intersections and performs multi-source breadth-first searches in Hamming graphs. The Grassmann verifier uses the spectral recurrence and hyperplane descent. The covering verifier uses exact Krawtchouk transforms and checks all rational cancellations. Solver status is irrelevant to acceptance.

`python3 -I -B verify_subspace_covering_exact.py --csv` emits a regenerated results table on stdout. `bash search/replay.sh --record` deliberately replaces `results.csv` and both R4 files. The default replay leaves the staged files intact.

## Rebuild the searches

```bash
bash search/rebuild.sh --with-lp
```

The script compiles all three C11 programs with warnings treated as errors, reproduces the witnesses from deterministic searches and algebraic constructions and regenerates the exact certificates. It works in a temporary directory and compares outputs with `cmp`. The tested toolchain was GCC 16.2.1. Regenerating the comparison tables additionally requires Poppler `pdftotext` and the third-party source documents, which are not staged; download them from the public URLs in the [source ledger](prior_art/README.md) into `prior_art/` first. The extracted values are then checked against the transcriptions.

The optional `--with-lp` step uses `uv` with CPython 3.13.18, NumPy 2.6.0 and SciPy 1.18.1 for discovery. It may download packages on an uncached machine. Without the flag, only regeneration of `cover_lower.json` is skipped. The offline replay always verifies that certificate. Different numerical solver builds can choose different supports. The independent rational identity is the acceptance criterion.

[Subspace construction notes](search/subspace.md), [covering construction notes](search/covering.md), [subspace proofs](search/subspace_proofs.md) and [covering proofs](search/lower.md) document the methods, restrictions and sample unsuccessful searches. Search and verification are CPU-only. The constructors are single-threaded, the LP solver is configured for one thread and the replay modes are sequential. Neither GPU nor Lean tooling is needed or used.

## Inventory and provenance

The manifest lists every staged file under `prior_art/`, `search/`, `witnesses/` and `certificates/`, together with the verifier, report, results, replay evidence and this guide. It excludes itself. Third-party source documents are not staged; the [source ledger](prior_art/README.md) cites their public URLs. The mathematical verifier uses the normalized CSV files for grading. It has no network dependency and cannot establish worldwide novelty. The live Bayreuth service was unavailable during this run.

