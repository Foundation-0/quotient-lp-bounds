# Exact upper bounds for ternary linear codes

This study ships 485 strict reductions of the dimension ceiling in the Grassl GF(3) table, each backed by an exact-rational LP dual certificate. Of the 485, 385 independently reproduce earlier reported bounds (tag N0) and 100 are candidates beyond the prior work located (tag N1). Five upper bounds meet explicit constructions, giving exact optimal dimensions with enumerated generator-matrix witnesses. An independent Python verifier checks every certificate with integer and fraction arithmetic only; no floating point is used.

## Results

| Result | Count | Notes |
|---|---:|---|
| Strict ceiling reductions | 485 | 385 N0 reproduced, 100 N1 candidates |
| Exact optimal values | 5 | 4 N1 and 1 N0, each with an enumerated witness |
| Open cells with an exact LP optimum | 3,588 | matching rational primal and dual witnesses |

The five exact values are $[57,6,36]$, $[79,5,52]$, $[99,7,62]$, $[108,7,69]$ and $[111,7,71]$. Each is proved optimal by a short cubic certificate together with an enumerated construction. Per-cell results are in `certificates/claims.csv` and the full technical argument is in `REPORT.md`.

## Verification methodology

The verifier `verify_ternary_duals.py` runs on Python 3.10 or later, standard library only, with no network access. It recomputes every Krawtchouk value from the binomial expansion, checks each primal and dual witness column by column in exact integer arithmetic, and confirms the ordinary LP optimum equals the stored rational value for all 3,588 open cells. It also verifies the finite cap lemma in PG(4,3), the projective-line certificate for the length-79 gap, the four cubic equality proofs, and the five generator matrices by enumerating all $3^k$ codewords. Seven deliberate corruptions are each rejected.

## Prior art and attribution

The baseline is the complete Grassl GF(3) table at codetables.de, pinned on 29 December 2026 by SHA-256. Supplementary comparisons use the MinT, Sambale and Maruta tables, pinned the same way. The receipts in `prior_art/` record the URL, retrieval time, byte count and SHA-256 of each snapshot, and `prior_art/literature/FINDINGS.md` summarizes the offline literature screen. N1 marks a strict improvement over every table checked, with no matching earlier result found by the recorded searches; it is not a claim of first publication.

## Scope

These are candidate improvements as of 29 December 2026. Public priority, acceptance by the table maintainers, and global optimality remain unestablished for the 100 N1 cells and for the 480 improved cells that still have room above the tabulated lower bound. No blanket optimality claim is made.

## Reproduction

```bash
export CUDA_VISIBLE_DEVICES=""
sha256sum -c SHA256SUMS
python3 -I -B verify_ternary_duals.py
python3 -I -O -B verify_ternary_duals.py
python3 -I -B -W error verify_ternary_duals.py
python3 -I -B verification/run_checks.py
```

All three interpreter modes must exit zero with byte-identical stdout. The replayed logs in `verification/` record the runs, and `SHA256SUMS` covers every file in this directory.

## Layout

- `verify_ternary_duals.py`: the standalone offline verifier.
- `certificates/`: LP witnesses, dependencies, residual and primal branches, generator matrices, and results indexes.
- `proofs/`: the finite cap lemma and the projective-line certificate.
- `prior_art/`: pinned source snapshots, receipts, and the literature screen.
- `verification/`: replayed audit logs and the mechanism index.
- `audit/`, `search/`: independent cross-checks and the optional discovery producer.
- `REPORT.md`: the full technical report.
