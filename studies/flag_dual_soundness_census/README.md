# Flag-Algebra Dual Soundness & Census-Coverage Boundary

Pure-`Init` Lean 4.36.0 formalization (`[propext, Quot.sound]`, zero `Classical.choice`) and independent zero-shared-code exact-$\mathbb{Q}$ (`Fraction`) `RAMSEY_DUAL_V1` dual-gap verifier.

## Scope & External Census Boundary

This study provides:

1. **Lean 4.36.0 Formalization (`lean/FlagDual/`):**
   - `DualSoundness.lean`: SOS dual-bound closure, `RAMSEY_DUAL_V1` Farkas infeasibility (`rhs <= a^T x <= upper` with `upper < rhs` implies `False`), and negative-slack non-soundness obstruction.
   - `CensusBoundary.lean`: Formalizes the exact boundary between an algebraic dual certificate on a finite audited census $F$ and an unconditional Ramsey bound $R(s, t) \le N$, including a constructive countermodel (`ToyGraph.outside`) where `DualCertified F` holds without `CompleteCensus`.

2. **Independent Exact-$\mathbb{Q}$ Dual-Gap Verifier (`verify_flag_dual_census.py`):**
   - Independently verified the `Ergodex-Labs/Ramsey-6-6-result` algebraic Farkas dual gaps (`gap > 0`) on cached `RAMSEY_DUAL_V1` certificates:
     - $R(5, 6) \le 81$ dual-gap: `87` blocks (`87` DD, `0` LDLT), `1722` vars, `308` eq / `185` le rows, `gap > 0`.
     - $R(6, 6) \le 144$ dual-gap: `233` blocks (`232` DD, `1` LDLT), `7194` vars, `280` eq / `624` le rows, `gap > 0`.
   - **Honest Scope Boundary:** Pure-`int` / `Fraction` verification certifies only the algebraic `RAMSEY_DUAL_V1` Farkas gaps (`gap > 0`); unconditional Ramsey bounds ($R(5, 6) \le 81$, $R(6, 6) \le 144$) additionally depend on completeness of the external McKay `.g6` censuses.

## Verification

```bash
cd studies/flag_dual_soundness_census/lean && lake build
python3 -O -B studies/flag_dual_soundness_census/verify_flag_dual_census.py --check
python3 -O -B -m unittest discover -s tests -p 'test_*.py' -v
```
