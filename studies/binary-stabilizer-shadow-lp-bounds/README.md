# Exact binary stabilizer code bounds through length 256

This study pins exact minimum distances for binary additive quantum stabilizer codes with length up to 256. It contributes 1,430 strict upper-bound reductions, 132 strict constructive lower-bound increases, and 137 parameter cells where upper and lower proofs now meet at one exact distance. An independent checker replayed every proof offline using only the Python standard library and integer arithmetic.

## Contents

- `REPORT.md` gives the results, proof methods, limitations and replay instructions.

- `verify_quantum_codes.py` is the independent checker; it imports no producer code, solver or network client.

- `certificates/` holds the upper-bound proofs, LP separation witnesses, and the ledgers of changes and open cells.

- `construction/` and `fixtures/` hold explicit code matrices, witnesses and small-code tests.

- `data/` and `prior_art/` hold the pinned comparison table, receipts and the prior-art audit with upstream licenses.

- `search/` holds optional discovery scripts; they are not needed for verification.

- `STAGING.md` records the file manifest, provenance and third-party notices.

## Scorecard

Comparison is against the complete public qubit code table retrieved 2026-12-29, pinned by SHA-256 in `data/receipt.json`.

| Outcome | Total | N0 | N1 candidates |
|---|---:|---:|---:|
| Strict upper reductions | 1,430 | 1,363 | 67 |
| Strict constructive increases | 132 | 132 | 0 |
| Distinct exact closures | 137 | 91 | 46 |

The 46 new exact-distance candidates include $d_Q(39,30)=3$, $d_Q(58,44)=4$, $d_Q(118,100)=5$, $d_Q(168,151)=4$, $d_Q(69..81, n-10)=3$ and $d_Q(139..167, n-11)=3$. N0 covers published results and their immediate consequences; N1 marks a candidate change beyond every matching result located in the audit. The N1 classification is provisional and independent of the proofs, which stand on their own.

## Verify

Run from this directory with Python 3; no third-party packages, network or compiler are needed.

```sh
sha256sum -c SHA256SUMS
python3 -I -B verify_quantum_codes.py
sh verification/replay.sh
sha256sum -c SHA256SUMS
```

The replay script runs the checker three ways (default, optimized, and warnings as errors), requires byte-identical stdout across all three, and refreshes the recorded outputs in `verification/`. The checker also runs 23 adversarial mutation tests, each of which must fail closed. See `REPORT.md` for what each proof certificate means and `STAGING.md` for optional discovery replay.
