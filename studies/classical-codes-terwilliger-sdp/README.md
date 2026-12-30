# Classical codes: exact-rational Terwilliger SDP certificates

This study proves upper bounds on code sizes for 71 classical parameter sets with 101 exact certificates. Each certificate is a rational dual feasible solution for a three-point semidefinite program built on the Terwilliger algebra, checked with integer and fraction arithmetic only. Two independent verifiers, a mutation suite and a parity driver use the Python standard library alone.

## Results

| Family | Parameter sets | Certificates | Sharp witnesses |
|---|---:|---:|---:|
| Binary Hamming | 26 | 38 | 8 |
| Constant weight (Johnson) | 20 | 27 | 7 |
| Ternary | 15 | 20 | 4 |
| Quaternary | 10 | 16 | 1 |
| Total | 71 | 101 | 20 |

Further totals: 53 parameter sets gain an integer over the Delsarte LP, 4,828 dual PSD blocks, 10,464 free orbits, 17,990 positive pivots and 13,747 witness codewords checked. Every certificate carries the tag N0: no certified floor beats the best published upper bound listed in the source review.

## Reproduce

Run these commands in this directory:

```sh
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C
python3 -I -B verify_classical_terwilliger.py
python3 -I -B independent_recheck.py
python3 -I -B mutate_classical_terwilliger.py
python3 -I -B run_r4.py
sha256sum -c SHA256SUMS
```

Expected results: 101 certificates verified with 4,828 dual blocks, 10,464 free orbits and 20 sharp witnesses. The mutation suite kills 608 of 608 attempts. The parity driver passes 9 of 9 runs. On read-only media, pass `-` as the single argument to either verifier to skip writing its report file.

## Files

- `certificates/`: the 101 certificate JSON files, bound by `manifest.json`.
- `verify_classical_terwilliger.py`: primary exact checker.
- `independent_recheck.py`: second checker, written with zero shared code.
- `mutate_classical_terwilliger.py`: mutation suite.
- `run_r4.py`: three-mode parity driver.
- `CLASSICAL_TERWILLIGER_REPORT.md`: full mathematical report and certificate register.

- `PRIOR_ART_CLASSICAL_CODES.md`: sources and novelty review.
- `generate_classical_terwilliger.py`: the search generator, which needs NumPy, SciPy and Clarabel. It sits outside the proof; verification never runs it.

## Scope

The checkers authenticate this fixed release through the manifest pin embedded in their source. They do not authenticate a wholesale replacement of release plus checker. The generator uses floating-point solvers to search for dual matrices, and only the final exact audit decides acceptance. The certificates prove exact feasible dual bounds and exact LP optima; general SDP optimality is not claimed.
