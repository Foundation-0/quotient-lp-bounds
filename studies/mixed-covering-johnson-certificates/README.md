# Mixed-Covering and Johnson Certificates

Exact certificates for upper bounds on constant-weight codes and for quaternary quantum code constructions, plus a Lean 4 framework file. Everything here re-verifies in seconds with the Python standard library only: no floats, no external packages, no network.

## What is included

| Path | Contents |
| --- | --- |
| `johnson/A*.json` | 18 dual certificates proving upper bounds on `A(n,d,w)`, the maximum size of a binary constant-weight code of length `n`, weight `w`, minimum distance `d` |
| `check_johnson.py` | Independent exact-integer checker for those 18 certificates |
| `linear/quantum.jsonl` | 10 generator matrices over GF(16) for `[[n, n-10, 5]]_4` quantum stabilizer codes, `n = 20..29` |
| `check_linear.py` | Exact GF(16) checker: Hermitian self-orthogonality, rank, column independence, and an explicit weight-5 logical operator per code |
| `CodingTheoryCert.lean` | Lean 4.37.1 framework file (`import Init` only): a Brouwer-Zimmermann residual bound, stabilizer commutation for Hermitian-orthogonal Pauli operators, and coefficientwise LP/SDP weak duality with a rounding lemma |
| `sources/Andw.html` | Snapshot of the Brouwer constant-weight code table the certificates are compared against, pinned by SHA-256 inside `check_johnson.py` |

## Results

Each Johnson certificate proves `A(n,d,w) <= M-1` where `M` is at most the upper bound in the pinned Brouwer table snapshot (fetched 2026-12-29). All 18 are strict improvements over that table:

| A(n,d,w) | Table range | Certified |
| --- | --- | --- |
| A(22,6,9) | 1829-3736 | 3734 |
| A(23,6,9) | 2331-5819 | 5802 |
| A(24,8,10) | -1551 | 1546 |
| A(25,12,10) | 28-36 | 35 |
| A(25,8,10) | -2333 | 2332 |
| A(26,8,10) | -3496 | 3495 |
| A(27,10,12) | -1190 | 1188 |
| A(28,10,11) | 308-1351 | 1344 |
| A(28,10,12) | -1977 | 1976 |
| A(29,14,12) | 31-47 | 45 |
| A(31,10,7) | 62-109 | 102 |
| A(31,14,13) | -129 | 128 |
| A(31,14,14) | -167 | 166 |
| A(32,10,7) | -124 | 122 |
| A(32,14,12) | -118 | 117 |
| A(33,10,7) | -146 | 136 |
| A(33,10,8) | 166-511 | 503 |
| A(34,10,8) | 187-620 | 580 |

The 10 quantum codes all verify as `[[n, n-10, 5]]_4`. Against the codetables.de QECC tables (fetched 2026-12-29), eight raise the best known lower bound on `d` from 4 to 5 (`[[20,10]]_4`, and `[[23,13]]_4` through `[[29,19]]_4`, the latter seven reaching the table upper bound of 5), and two (`[[21,11]]_4`, `[[22,12]]_4`) reproduce already-known optimal codes.

## How to reproduce

```sh
cd studies/mixed-covering-johnson-certificates
PYTHONDONTWRITEBYTECODE=1 python3 -I -B check_johnson.py
PYTHONDONTWRITEBYTECODE=1 python3 -I -B check_linear.py
lean -DwarningAsError=true CodingTheoryCert.lean
sha256sum -c SHA256SUMS
```

`check_johnson.py` prints one row `[n, d, w, table_upper, certified_bound]` per certificate and rejects 10 deliberate mutations of a certificate (flipped PSD pivot, zeroed split cap, negated multiplier, wrong margin, wrong table value). Both checkers give byte-identical output under `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`.

## Honest limits

- The improvement claims are made against the pinned table snapshots named above, current as of 2026-12-29. They are provisional with respect to publication priority: an unindexed recent result cannot be excluded.

- The Johnson certificates use a semidefinite strengthening of the Delsarte linear program for the Johnson scheme, with extra valid inequalities from recursive coordinate-split packing bounds. The certificate arithmetic is checked exactly and independently of the floating-point solver that found it, and the split caps are recomputed by a second implementation.

- The underlying harmonic analysis is a single-author derivation and has not had an independent mathematical review. Treat the 18 bounds as verified certificates whose mathematical model deserves review before upstream submission.

- `CodingTheoryCert.lean` proves general lemmas only. It instantiates no concrete bound from the tables above; the concrete certificates are the Python-checked JSON files.

- A claimed new lower bound for the mixed ternary/binary covering number `K(7,7,2)` is deliberately not included: no certificate for it exists yet.
