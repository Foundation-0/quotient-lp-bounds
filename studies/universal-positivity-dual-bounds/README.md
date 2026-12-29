# Universal positivity dual bounds

Exact certificates for lower bounds that survive projection: subspace packings, spherical designs, covering codes and one cosine-polynomial extremal problem. Every number is checked by integer and rational arithmetic, and the certificate scheme is proved sound in Lean.

## What is here

- `REPORT.md`: the full study, with proofs and scope notes.
- `UniversalPositivityDual.lean`: 32 theorems formalizing the quotient-split weak-duality scheme, the lattice row, and the arithmetic contradictions behind the cardinality bounds. Imports only `Init`.

- `verify_exact.py`: standalone verifier using integers, fractions, integer square roots and rational pairs for Q(sqrt 897). No floats, no assertions.
- `run_r4.py`: runs the verifier in three isolated modes and compares transcripts byte for byte.

- `witnesses.json`, `coefficients.json`, `gaussian.json`: the pinned proof inputs.
- `R4.txt`, `formal_receipt.txt`, `SHA256SUMS`: receipts and digests.

## Main results

- On S^4, the exact supremum of the strength-seven polynomial lower-bound method is (5 sqrt(897) - 5)/2, lying in (72.374895659359, 72.374895659360). Rounding certifies 73 nodes; a rank and parity argument raises this to at least 74. At strength five the comparison is 30 versus at least 34. Neither cardinality claim asserts attainment.

- Unrestricted Landau constant on the circle: 34.48812211044 <= W_* < 34.488145977, width 0.00002386656.

- On S^2, free regular orbit systems satisfy N >= t(t+1)/2 for every t >= 30, for the stated group families.
- Two strengthened uniform subspace-packing formulas. The second replaces q^5 - 4 by 2q^5 - 2q^4 - q^3 + 3q + 1 for n = 3k - 2, k >= 4, and its integer ceiling drops by at least three against the previous uniform formula.
- Covering floors replayed exactly: 380750, 2737, 35031.

## Verification

```bash
cd studies/universal-positivity-dual-bounds
python3 -I -B run_r4.py
lake build && lake env leanchecker --fresh UniversalPositivityDual
```

The Python run checks the manifest, rejects any assertion or float literal in the sources, and requires identical output under `-I -B`, `-I -O -B` and `-I -B -W error`. The recorded run rejected 1440 proof, comparison and parser mutations and 5800 single-token serialization changes. The Lean development was checked with Lean 4.37.1 with warnings as errors.

## Scope and limits

The Lean file proves the soundness of the certificate scheme and the final arithmetic contradictions. The geometric and analytic inputs (incidence identities, tensor rank bounds, Sturm root counts, harmonic identities) enter as hypotheses and are discharged by the exact Python verifier, not formalized in Lean.

All improvements are relative to named prior formulas and relaxations. No new table records are claimed. The cardinality bounds are obstructions, not constructions.
