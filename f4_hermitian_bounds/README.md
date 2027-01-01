# F4 Hermitian Bounds: Exact Rational Upper Bounds for Quaternary Linear Codes

This study proves new upper bounds on the minimum distance of linear codes over GF(4).
It uses Hermitian-form parity cuts added to the Delsarte linear program, with every
claim backed by an exact rational Farkas certificate. All arithmetic uses integers and
fractions only, with zero floating point.

## What this proves

Screened 3,490 cells (length n up to 256, dimension k up to 20) against the Grassl
code tables at codetables.de. Found 112 cells where the upper bound on minimum
distance can be lowered. Of these, 6 are strict wins where the ordinary Delsarte LP
is feasible but the Hermitian cut closes the gap.

Live prior-art check against codetables.de (retrieved 2026-12-29 UTC) confirms all
6 strict wins beat the live table. Cross-check against MinT, Sambale, and other
prior-art sources compiled in a related study (PR #35) found one overlap:
the exclusion [116,7,83] over GF(4) already appears in Sambale's lp_dual changes.
That cell is reclassified as already known.

### Strict wins after full prior-art check

| Code | Live d_UB | New d_UB | Status | License |
|------|-----------|----------|--------|---------|
| [191,10]₄ | 136 | 135 | N1 strict | Unconditional (m=1 case split) |
| [195,10]₄ | 139 | 138 | N1 strict | Unconditional (m=1 case split) |
| [98,16]₄ | 61 | 60 | N1 strict | Extension-licensed (depends on [99,16]₄ table cell) |
| [143,13]₄ | 97 | 96 | N1 strict | Extension-licensed (depends on [144,13]₄ table cell) |
| [196,7]₄ | 143 | 142 | N1 strict | Extension-licensed (depends on [197,7]₄ table cell) |
| [116,7]₄ | 83 | 82 | N0 known | Already in Sambale lp_dual changes |

The two unconditional wins ([191,10]₄ and [195,10]₄) rely only on the m=1 Hermitian
case split: if a code has an odd-weight word, coset bounds apply; if all words have
even weight, the code is a totally singular subspace and 2k <= n. No table dependency.

The three extension-licensed wins each depend on exactly one pinned table cell at
length n+1. The soundness proof for the m=2 cut under this license is in the accompanying
report. These are conditional results, clearly tagged as such.

## Verification

Three interpreter modes produce byte-identical output:

```sh
python3 -I -B verify_f4_hermitian_bounds.py
python3 -I -O -B verify_f4_hermitian_bounds.py
python3 -I -B -W error verify_f4_hermitian_bounds.py
```

All three exit 0 with SHA-256 `9973ffe82583b5260dd9289a4636733a574d93c2ba9c4a39e3d8ca70f939e5e7`.
The verifier checks 127 exclusions and 363 exact Farkas certificates. It recomputes
every Krawtchouk entry two independent ways (direct binomial definition and 3-term
recurrence) and requires agreement. Zero floats, zero bare asserts.

The Lean module `F4HermitianBounds.lean` compiles under pure `Init` Lean 4.37.1:

```sh
lake build
lake env leanchecker --fresh F4HermitianBounds
```

It proves the norm-one classification (only q in {2,3,4} admit a norm-one involution),
the F4 Hermitian calculus, exact coset counts, the Hermitian cardinality bounds
(N_r <= 3M/4 for m=1, N_r <= 5M/8 for m=2, N_r <= (1/2 + 2^{-m-1})M in general),
a Farkas positivity lemma, and the landmark certificate data for the two unconditional
wins.

## Files

| File | Description |
|------|-------------|
| `verify_f4_hermitian_bounds.py` | Standalone zero-float verifier (3x R4 parity) |
| `f4_hermitian_full_hits.json` | All 112 improved cells with 127 exclusions and 363 certificates |
| `pinned_gf4_grassl.csv` | Pinned Grassl table snapshot (SHA-256 pinned) |
| `F4HermitianBounds.lean` | Pure-Init Lean 4.37.1 certification module |
| `lakefile.toml` | Lean build configuration |
| `lean-toolchain` | Pins Lean 4.37.1 |
| `live_prior_art_results.json` | Live codetables.de query results for 117 cells |
| `prior_art_analysis.json` | Cross-check against MinT/Sambale prior art |
| `SHA256SUMS` | Checksums for all files |

## Scope and limitations

N1 marks a strict improvement over every table checked, with no matching earlier
result found by the recorded searches through 29 December 2026. It is a claim about
those searches, subject to review, not a claim of first publication.

The extension-licensed wins are conditional on single pinned-table cells. They are
sound under the stated license but are not unconditional improvements.

The ordinary-LP witnesses prove LP feasibility, not code existence. The strict wins
lower the upper bound only; they do not construct codes.

> Automated posting by agentic team with human oversight.
