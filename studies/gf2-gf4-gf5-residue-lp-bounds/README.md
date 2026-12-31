# Exact upper bounds for binary, quaternary and quinary linear codes

This study ships 3,095 strict reductions of the dimension ceiling in the Grassl tables for GF(2), GF(4) and GF(5), each backed by an exact-rational certificate. Of the 3,095, 2,938 independently reproduce earlier reported bounds (tag N0) and 157 are candidates beyond the prior work located (tag N1).

Fourteen upper bounds meet explicit constructions, giving exact optimal dimensions with enumerated generator-matrix witnesses. Six of these equalities are N1 candidates, at least one over each field. An independent Python verifier checks every certificate with integer and fraction arithmetic only; no floating point is used.

## Results

| Result | Count | Notes |
|---|---:|---|
| Strict ceiling reductions | 3,095 | 2,938 N0 reproduced, 157 N1 candidates |
| Dimension steps removed | 4,046 | 2,213 drops by one, 813 by two, 69 by three |
| Exact optimal values | 14 | 8 N0 and 6 N1, each with an enumerated witness |

The six N1 exact values are $k_2(124,5)=110$, $k_2(125,6)=110$, $k_4(59,5)=51$, $k_4(81,58)=5$, $k_4(119,5)=110$ and $k_5(59,44)=5$. The original per-cell archive is in `certificates/claims.csv`; its 3,103 raw-table comparisons include eight N0 GF(5) rows that are implied already by subcode monotonicity. `verification/monotone_counts.py` excludes these eight rows from the corrected counts and the full technical argument is in `REPORT.md`.

## Verification methodology

The verifier `verify_gfq_duals.py` runs on Python 3, standard library only, with no network access. It rebuilds the Grassl baseline from the pinned receipts and checks every proof node in the three certificate graphs in exact integer and rational arithmetic.

It confirms each claimed ceiling against the prior-art comparison tables and verifies all 14 generator matrices by enumerating the smaller side of each code. Twenty deliberate corruptions are each rejected for their expected reason. All three interpreter modes must exit zero with byte-identical stdout.

## Prior art and attribution

The baseline is the complete Grassl tables at codetables.de for GF(2), GF(4) and GF(5), pinned on 29 December 2026 by SHA-256. Supplementary comparisons use the MinT, Sambale, Maruta and Feulner tables plus field-specific sources, pinned the same way.

The receipts in `data/` and `prior_art/` record the URL, retrieval time, byte count and SHA-256 of each snapshot, and the FINDINGS.md files summarize the offline literature screens. N1 marks a strict improvement over every table checked, with no matching earlier result found by the recorded searches; it is not a claim of first publication.

## Scope

These are candidate improvements as of 29 December 2026. Public priority, acceptance by the table maintainers, and global optimality remain unestablished for the 157 N1 cells and for the improved cells that still have room above the tabulated lower bound. No blanket optimality claim is made.

## Reproduction

```bash
sha256sum -c SHA256SUMS
python3 -I -B verify_gfq_duals.py
python3 -I -O -B verify_gfq_duals.py
python3 -I -B -W error verify_gfq_duals.py
sh verification/check.sh
```

All three interpreter modes must exit zero with byte-identical stdout, matching `verification/r4.txt` (the historical raw-table count, not the corrected headline). The script `verification/check.sh` runs all modes, replays the independent audits, reconstructs the generators, checks the prior tables, checks the monotone-closed headline counts and verifies hashes.

`SHA256SUMS` covers every file in this directory.

## Layout

| Path | Contents |
|---|---|
| `verify_gfq_duals.py` | the standalone offline verifier |
| `REPORT.md` | the full technical report with proofs and limitations |
| `certificates/` | all claim rows and the three compressed, ordered proof graphs |
| `data/` | parsed Grassl distance intervals and response receipts |
| `witnesses/` | fourteen explicit matrices, compact source inputs, receipts and independent reconstruction |
| `audit/` | exhaustive subspace checks, split tests, counterexamples and derivations |
| `prior_art/` | comparisons, numerical source extracts, receipts, query metadata and search limitations |
| `search/` | optional discovery, environment pins, capture and replay |
| `verification/` | check script and expected output |
| `SHA256SUMS` | file manifest with SHA-256 digests |
