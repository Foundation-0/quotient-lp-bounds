# GF(4) Hermitian-rank-split bounds: 125 new strict improvements over the live code tables

This study lowers the proven upper bound on the minimum distance of quaternary
linear codes in 125 parameter cells not previously reported, re-verifies one
cell already known to prior art, and independently cross-checks one bound
first shipped in a companion study.

The method splits the Delsarte LP on the
Hermitian rank of the code and closes every rank case with an exact integer
Farkas certificate. Every bound is checked two independent ways: a zero-float
Python verifier and a pure-Init Lean 4.37.1 kernel proof.

## Contents

- `verify_f4_hsplit_sweep.py`: independent exact verifier. Python stdlib
  only, zero floats, no bare asserts. It re-derives every Krawtchouk entry
  two ways and re-checks all 143 exclusion certificates column by column.
  It also re-checks the live table snapshot against the raw HTML pages by
  SHA-256.

- `sweep_data/hsplit_sweep_results.jsonl`: all 3,490 swept cells with their
  exclusion certificates.

- `sweep_data/live_codetables_all.json` and `live_codetables_raw/`: live
  codetables.de snapshot (135 pages) with a SHA-256 per page.

- `sweep_data/hsplit_197_7_144.json`: standalone run for the [197,7] cell.

- `prior_art_check.json`: every improved cell tagged against compiled prior art
  (MinT, Sambale, Maruta, Feulner, Grassl tables).

- `pinned_gf4_grassl.csv`: the pinned Grassl table the sweep started from.

- `lean/`: pure-Init Lean 4.37.1 package. `lake build` kernel-checks 136
  exclusion theorems (`cellOK ... = true` by `decide +kernel`) plus their
  semantic corollaries. Zero Mathlib, zero `sorry`, zero `axiom`, zero
  `native_decide`.

## Results

127 of the 3,490 swept cells strictly beat the live codetables.de upper bound.
One of them is not new: the [98,16] cell was already shipped in a companion
study (see the deduplicated cross-check section below) and is not counted
among the new improvements here. The remaining 126 cells break down as:

| Tag | Count | Meaning |
|-----|-------|---------|
| new, unconditional | 118 | every rank case closed by a self-contained certificate |
| new, table-dependent | 7 | one rank case closed via the extension lemma at n+1, which rests on a pinned table cell |
| already known | 1 | [116,7] d=83 was already excluded in Sambale's tables |

The headline count of genuinely new improvements is 125 (118 unconditional
plus 7 table-dependent); the already-known cell still beats the live table.

Sub-200 cells (25 of the 126):

| Cell | Live d_UB | New d_UB | Tag |
|------|-----------|----------|-----|
| [116,7] | 83 | 82 | already known (Sambale) |
| [143,13] | 97 | 96 | new, unconditional |
| [148,7] | 107 | 106 | new, unconditional |
| [149,18] | 96 | 95 | new, unconditional |
| [152,7] | 110 | 109 | new, unconditional |
| [153,7] | 111 | 110 | new, unconditional |
| [160,11] | 111 | 110 | new, table-dependent |
| [161,17] | 106 | 105 | new, unconditional |
| [163,15] | 109 | 108 | new, unconditional |
| [164,10] | 116 | 115 | new, unconditional |
| [165,20] | 106 | 105 | new, unconditional |
| [172,10] | 122 | 121 | new, unconditional |
| [178,8] | 128 | 127 | new, unconditional |
| [179,9] | 128 | 127 | new, unconditional |
| [187,10] | 133 | 132 | new, table-dependent |
| [191,10] | 136 | 135 | new, unconditional |
| [191,11] | 134 | 133 | new, unconditional |
| [192,7] | 140 | 139 | new, unconditional |
| [193,7] | 141 | 140 | new, unconditional |
| [193,19] | 127 | 126 | new, unconditional |
| [194,7] | 142 | 141 | new, unconditional |
| [195,7] | 143 | 142 | new, unconditional |
| [195,10] | 139 | 138 | new, unconditional |
| [196,7] | 143 | 142 | new, table-dependent |
| [199,10] | 142 | 141 | new, unconditional |

### Deduplicated cross-check: [98,16] over GF(4)

The [98,16] cell (live upper bound 61, certified 60) is an independent
cross-check of the bound first shipped in Foundation-0/math0#494. The
rank-split certificates here were generated and verified independently of
that study. This cell is a confirmation, not a new record, and it is excluded
from every count above.

The full 127-cell table is in `prior_art_check.json`. Cells above n=200 are
included because the sweep covered them; the sub-200 cells are the focus.

Changes against the earlier Hermitian study (PR #50 in this repo): [98,16] and
[143,13] are now closed unconditionally (previously table-dependent), and 15
further cells were added.

The [197,7] cell is not an improvement: the live table already gives d_UB = 143.
The standalone run in `sweep_data/hsplit_197_7_144.json` independently confirms
that bound (exclusion of d = 144), and the Lean package certifies it as
`noCode_197_7_d144`.

## Verification receipts

- Python verifier, three run modes (`-I -B`, `-I -O -B`, `-I -B -W error`):
  all exit 0, byte-identical stdout, SHA-256
  `9431174cd71129338fcd3fa6d15affbd47de7c95adfed10571be894d9cd0bc36`.
  Output ends with `ALL CHECKS PASSED` and reports `floats_used: false`.

- Lean: `lake build` exit 0; `leanchecker --fresh Main` exit 0.

- `#print axioms` on the landmark theorems reports only `propext`,
  `Classical.choice`, `Quot.sound`.

- `sha256sum -c SHA256SUMS` passes for every file in this folder.

## Honest limitations

- The Lean theorems prove that no weight distribution satisfying the
  Hermitian-rank-h Delsarte system exists, for every rank h in range.

- The step from "a linear [n,k,d] code exists" to "its weight distribution
  satisfies one of these systems" is the standard Hermitian-rank argument.
  It is carried by the Python verifier and the proofs here, not by a separate
  Lean theorem.

- The 7 table-dependent cells rest on pinned table cells at n+1 through the
  extension lemma. They are sound under that dependency, not unconditional.

- "New" means new against the sources searched: the compiled
  MinT/Sambale/Maruta/Feulner/Grassl tables and the live codetables.de
  snapshot of 2026-12-29. It is not a claim of first publication anywhere.

- The LP certificates prove infeasibility of the relaxed system, which implies
  code nonexistence. They do not construct codes.
