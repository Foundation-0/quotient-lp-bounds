# Subspace and covering code bounds

Exact bounds for Grassmannian constant-dimension subspace codes \(A_q(n,d;k)\) and covering codes \(K_q(n,R)\), verified by an independent checker that uses only integer and rational arithmetic and imports no project code.

Four strict improvements over the strongest located comparators:

| Parameter | Located bound | Certified here | Gain |
|---|---:|---:|---:|
| \(A_3(10,6;4)\) | ≤ 558,739 | **≤ 558,731** | 8 |
| \(A_4(10,6;4)\) | ≤ 17,110,273 | **≤ 17,110,259** | 14 |
| \(A_5(10,6;4)\) | ≤ 246,503,751 | **≤ 246,503,728** | 23 |
| \(K_2(27,2)\) | ≥ 380,496 | **≥ 380,673** | +177 |

The certified grid covers 128 Grassmannian cells (\(q = 2,3,4,5\); \(6 \le n \le 13\); \(d = 4,6\); \(k = 3,4\)) and 159 covering-code cells, with 66,118,955 unordered projective pairs checked in exact arithmetic.

**Audit scope.** Each improvement is strictly better than every comparator located for that endpoint. The Bayreuth subspace-code database API timed out over HTTP and HTTPS during this run, so live database equality and the absence of other prior art remain unverified. See [REPORT.md](REPORT.md) for the full results and proof sketches and [prior_art/README.md](prior_art/README.md) for the dated source ledger.

## Verify

```bash
cd studies/subspace-and-covering-bounds
export CUDA_VISIBLE_DEVICES=""
bash search/replay.sh
sha256sum -c SHA256SUMS
```

The replay runs `verify_subspace_covering_exact.py` under three interpreter modes (`-I -B`, `-I -O -B`, `-I -B -W error`), requires byte-identical stdout and checks it against `R4.txt` and `R4_modes.sha256`. See [STAGING.md](STAGING.md) for the full reproduction guide.

## Contents

- `REPORT.md`: headline results, proof sketches, audit scope
- `verify_subspace_covering_exact.py`: independent verifier, Python standard library only
- `results.csv`: all 287 parameter cells with located and proved bounds
- `certificates/`: Grassmannian upper-bound and covering lower-bound dual certificates
- `witnesses/`: 65 explicit code witnesses
- `search/`: construction programs, proof notes and replay scripts
- `prior_art/`: dated comparison tables and source ledger
- `R4.txt`, `R4_modes.sha256`, `SHA256SUMS`, `STAGING.md`: replay evidence and reproduction guide
