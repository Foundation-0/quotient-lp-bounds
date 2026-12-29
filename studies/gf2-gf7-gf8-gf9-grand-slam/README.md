# Exact upper bounds for GF(2) lengths 129 to 256, GF(7), GF(8) and GF(9) linear codes

This study ships 10,637 strict reductions of the dimension ceiling in the Grassl tables at codetables.de for GF(2) lengths 129 through 256, GF(7) lengths 1 through 100, and GF(8) and GF(9) lengths 1 through 130, each backed by an exact-rational certificate. Of the 10,637, 7,376 independently reproduce earlier reported bounds (tag N0) and 3,261 are candidates beyond the prior work located (tag N1).

Ninety-seven upper bounds meet explicit constructions, giving exact optimal dimensions with enumerated generator-matrix witnesses. Ten of these equalities are N1 candidates. The two headline binary equalities are $k_2(178,5)=k_2(179,6)=163$, which imply that a Sidon set in $\mathbb{F}_2^{14}$ has at most 178 elements.

An independent Python verifier checks every certificate with integer and fraction arithmetic only; no floating point is used.

## Results

| Result | Count | Notes |
|---|---:|---|
| Strict ceiling reductions | 10,637 | 7,376 N0 reproduced, 3,261 N1 candidates |
| Dimension steps removed | 28,045 | sum of old endpoint minus proved endpoint over all rows |
| Exact optimal values | 97 | 87 N0 and 10 N1, each with an enumerated witness |
| Adversarial rejection tests | 27 | every deliberate corruption rejected for its expected reason |

The ten N1 exact values are $k_2(178,5)=163$, $k_2(179,6)=163$, $k_7(66,54)=4$, $k_7(73,60)=4$, $k_7(80,66)=4$, $k_8(74,62)=4$, $k_8(82,69)=4$, $k_8(122,104)=4$, $k_8(130,111)=4$ and $k_9(91,78)=4$. Per-cell results are in `certificates/claims.csv` and the full technical argument is in `REPORT.md`.

Combined with the earlier studies in PR #33 (GF(3)) and PR #35 (GF(2) lengths 1 through 128, GF(4), GF(5)), all seven classical fields of codetables.de now carry 14,225 strict reductions removing 32,638 dimension steps, with 3,518 provisional N1 candidates and 116 verified exact optimal dimensions (20 N1).

## Verification methodology

The verifier `verify_grand_slam_duals.py` runs on Python 3.11 or newer, standard library only, with no network access. It rebuilds the Grassl baseline from the pinned receipts and checks every proof node in the four certificate graphs in exact integer and rational arithmetic.

It confirms each claimed ceiling against the prior-art comparison tables and verifies all 97 generator matrices by enumerating the smaller side of each code. Twenty-seven deliberate corruptions are each rejected for their expected reason. All three interpreter modes must exit zero with byte-identical stdout.

## Prior art and attribution

The baseline is the complete Grassl tables at codetables.de for GF(2), GF(7), GF(8) and GF(9), pinned on 29 December 2026 by SHA-256. Supplementary comparisons use the MinT, Sambale, Maruta, Feulner, Ball, VerifyHash and other tables plus field-specific sources, pinned the same way.

The receipts in `data/` and `prior_art/` record the URL, retrieval time, byte count and SHA-256 of each snapshot, and the FINDINGS.md files summarize the offline literature screens. N1 marks a strict improvement over every table checked, with no matching earlier result found by the recorded searches; it is not a claim of first publication.

## Scope

These are candidate improvements as of 29 December 2026. Public priority, acceptance by the table maintainers, and global optimality remain unestablished for the 3,261 N1 cells and for the improved cells that still have room above the tabulated lower bound. No blanket optimality claim is made.

## Reproduction

```bash
sha256sum -c SHA256SUMS
python3 -I -B verify_grand_slam_duals.py
python3 -I -O -B verify_grand_slam_duals.py
python3 -I -B -W error verify_grand_slam_duals.py
sh verification/check.sh
```

All three interpreter modes must exit zero with byte-identical stdout, matching `verification/r4.txt`. The script `verification/check.sh` runs all modes, replays the independent audits, reconstructs the generators, checks the prior tables and verifies hashes.

`SHA256SUMS` covers every file in this directory.

## Layout

| Path | Contents |
|---|---|
| `verify_grand_slam_duals.py` | the standalone offline verifier |
| `REPORT.md` | the full technical report with proofs and limitations |
| `certificates/` | all claim rows and the four compressed, ordered proof graphs |
| `data/` | parsed Grassl distance intervals and response receipts |
| `witnesses/` | ninety-seven explicit matrices, compact source inputs, receipts and independent reconstruction |
| `audit/` | exhaustive subspace checks, split tests, counterexamples and derivations |
| `prior_art/` | comparisons, numerical source extracts, receipts, query metadata and search limitations |
| `search/` | optional discovery, environment pins, capture and replay |
| `verification/` | check script and expected output |
| `SHA256SUMS` | file manifest with SHA-256 digests |
