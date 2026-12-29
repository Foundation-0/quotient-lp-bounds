# Staging manifest

The distribution is self-contained. Stage exactly the relative files in [SHA256SUMS](SHA256SUMS) plus that checksum file. The ZIP archive contains that exact set under a single directory named `shadow-lp-bounds`. Rebuild it with `python -I -B verification/package.py`. Preserve the directory structure and attribution.

Do not stage live run logs, caches, solver environments, temporary downloads or generated archive files.

| Suggested destination | Contents |
|---|---|
| `Foundation-0/quotient-lp-bounds` | The full directory, including the independent standard-library verifier, numeric certificates, discovery scripts, data and source audit. |
| `Foundation-0/math0` | The same checked bundle in a separate research directory, with the report as entry point. This is an executable arithmetic proof package. No Lean formalization of the new results is claimed. |

## Files

| Paths | Purpose |
|---|---|
| `REPORT.md`, `STAGING.md` | Results, proofs, limitations and replay instructions |
| `verify_quantum_codes.py`, `verification/` | Independent checker, three recorded stdout files and comparison script |
| `data/` | Quoted numerical parameters from Markus Grassl, CSV and UTC/SHA-256 receipts |
| `certificates/claims.csv`, `certificates/open.csv` | Strict changes, original open triangle and screen status. Flags equal to zero indicate no result from that test. |
| `certificates/frontier.json`, `gap.json`, `matches.json`, `meeting.json` | General upper proofs, feasible LP points, recertified ceilings and attaining matrices |
| `certificates/kocupyr.json.gz`, `certificates/propagation.json` | Published numerical rays and new references to verified roots |
| `fixtures/` | Small-code preflight and constructive distance-three comparisons |
| `construction/` | C11 searches, witnesses, provenance and rights notices |
| `prior_art/` | Parameter extracts, audit code, findings, receipts, upstream license |
| `search/` | Optional producer scripts |

The identifiers in the changes ledger are zero-based indices. An `archive-i` points to published ray i. A `frontier-i` is the ith new proof record. A `construction-i` is the ith matrix in the construction ledger. The state's separate proof is in the verifier. See [the report](REPORT.md) for the mathematical meaning of each row.

## Trusted replay

```sh
sha256sum -c SHA256SUMS
python -I -B verify_quantum_codes.py
sh verification/replay.sh
sha256sum -c SHA256SUMS
```

The three-mode script reruns the checker with `-I -B`, `-I -O -B` and `-I -B -W error`. It compares stdout and refreshes the three result files. Use a writable copy for that script. No internet, compiler or third-party Python dependencies are needed for verification.

## Optional discovery replay

Use a disposable copy. Some producers overwrite their output JSON or CSV. Python 3.13, NumPy 2.6.0 and SciPy 1.18.1 were used for proposals. The discovery scripts set single-threaded numerical libraries. Run serially from the copy’s root. The LP search uses open-cell thresholds, with the first pass concentrating on redundancies 9 through 11 and the final lengths at selected distance and redundancy pairs.

The second pass varies scaling, tries pure shortening and extends through threshold 22. Negative discovery outcomes are inconclusive.

```sh
work=$(mktemp -d)
python -I -B fixtures/preflight.py
python -I -B fixtures/attainment.py
python -B search/hunt.py "$work/first.json"
python -B search/expand.py "$work/all.json" "$work/first.json"
python -B search/finish.py "$work/all.json"
python -B search/gap.py
python -B search/scope.py
python -I -B prior_art/compare.py
python -I -B search/assemble.py
python -I -B verify_quantum_codes.py
```

Search is optional and machine-dependent. New solver versions can change the order and representation of valid rays. The stored proof data and the independent replay are the reproducibility target. The untrusted front end checks the calculated coefficients against integer columns. The verifier checks signs, hypotheses and branch coverage anew. The broad screen is recomputed in the verifier.

See [construction replay](construction/README.md) for data inputs and the C11 compiler. Optional online commands are `python -B search/fetch.py "$work/fresh"` for a new table and `python -B search/meeting.py` to regenerate the additional matrices and the 118-site receipt. A new timestamp will change a receipt.

## Provenance

* Cite [Markus Grassl’s code tables](https://www.codetables.de/) with access date 2026-12-29. The complete numerical triangle and a Pauli conversion of the stored 118-site matrix accompany the proofs. No HTML is distributed.

* Copyright 2026 Romain Kocupyr. [Release](https://doi.org/10.5281/zenodo.25249416) under [Apache 2.0](prior_art/KOCUPYR-LICENSE). The numeric file `deliverable/dual_v2.json` is gzip-compressed without changing the decompressed bytes. The propagation ledger and checker here were written separately.

* See [construction credits](construction/README.md) and [audit sources](prior_art/FINDINGS.md) for the data providers, transformations and CC BY 4.0 credits. The two additional distance-four examples in `certificates/meeting.json` add commuting Z rows to Johnson’s 58- and 168-site data. Preserve the [Omar MIT license](construction/LICENSE-Omar).

No push, pull request, publication or external communication is part of this staging manifest.
