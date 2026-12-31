# Certified Mod-3 Farkas Upper Bounds for Ternary Linear Codes

This study certifies seven strict upper-bound improvements for ternary linear codes. Each bound is an exact integer Farkas certificate over the first three MacWilliams (Krawtchouk) moment inequalities, strengthened by two extra constraints on Hamming weights modulo 3 that hold for every ternary linear code.

A pure-`Init` Lean 4 module kernel-checks the same certificates, and a zero-float Python verifier re-checks everything independently.

Write \(d_3(n,k)\) for the largest minimum distance of a ternary linear code of length \(n\) and dimension \(k\).

The certified improvements, each one below the upper bound currently listed by Grassl's code tables (codetables.de) and by MinT, both retrieved 2026-12-29 UTC:

| Parameters | Previous upper bound | Certified upper bound |
|---|---:|---:|
| \([192,8]_3\) | 124 | **123** |
| \([193,8]_3\) | 125 | **124** |
| \([232,8]_3\) | 151 | **150** |
| \([233,8]_3\) | 152 | **151** |
| \([241,8]_3\) | 157 | **156** |
| \([242,8]_3\) | 158 | **157** |
| \([241,9]_3\) | 155 | **154** |

The N1 designation is provisional with respect to publication priority. No earlier matching result was located in the audited sources, and an unpublished or unindexed recent result remains possible.

None of the seven closes its entire lower-to-upper gap. The auxiliary bound \(d_3(242,9)\le155\) used in one proof already appears in the audited literature and is classified N0.

The full prior-art audit, proofs and certificates are in `REPORT.md`.

## Contents

- `verify_ternary_mod3_farkas.py`: standalone zero-float Python 3 verifier, standard library only. Checks all 646 dual column inequalities, all 1,581 ordinary Delsarte LP inequalities for seven fractional primal witnesses, and rejects 25 deliberate corruptions.

- `lean/TernaryMod3Farkas.lean`: pure-`Init` Lean 4 module proving infeasibility of each weight spectrum from its moment and residue inequalities, plus the finite residue-count kernel checks.

- `lean/VerifyAxioms.lean`: `#print axioms` audit for all nine exported theorems.

- `lean/lakefile.toml` and `lean/lean-toolchain`: standalone Lake project pinned to `leanprover/lean4:v4.37.1`.

- `R4.txt`: byte-identical stdout of the three-mode verifier replay.

- `REPORT.md`: full mathematical report, prior-art audit and verification receipts.

- `SHA256SUMS`: SHA-256 digests over every tracked file in this directory.

## Verification

```bash
cd studies/ternary-linear-code-mod3-farkas-bounds
PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES="" python3 -I -B verify_ternary_mod3_farkas.py
PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES="" python3 -I -O -B verify_ternary_mod3_farkas.py
PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES="" python3 -I -B -W error verify_ternary_mod3_farkas.py
sha256sum -c SHA256SUMS

cd lean
lake build
lake env leanchecker --fresh TernaryMod3Farkas
lake env lean VerifyAxioms.lean
```

All three Python modes exit 0 with empty stderr and byte-identical stdout, saved in `R4.txt`. The Lean module builds on 4.37.1 and passes `leanchecker --fresh`.

The axiom audit reports no axioms for `Ternary.residues` and only the standard axioms `propext`, `Classical.choice` and `Quot.sound` for the eight spectrum exclusions, where `Classical.choice` enters through the `omega` tactic. There are zero `sorry`, zero custom axioms, zero `native_decide` and zero `unsafe` declarations.

## Scope

The Lean module proves that no weight spectrum satisfies the exact moment and residue inequalities for each excluded parameter set. Deriving those spectrum conditions from the definition of a ternary linear code is done mathematically in `REPORT.md` section 3, not inside Lean.

The seven fractional primal witnesses show that ordinary Delsarte LP alone cannot obtain these exclusions at the prescribed code sizes; they carry no claim of code existence.
