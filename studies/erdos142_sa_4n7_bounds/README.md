# Erdos #142 Sherali-Adams Level-1 `4N/7` Bounds (`Erdos142SA`)

Pure-`Init` Lean `4.36.0` formalization and exact-`Q` primal/dual verifier for Erdos #142 (`r_3(N)`) Sherali-Adams level-1 `4N/7` upper bounds (`N = 11..18, 21`).

## Contents

- `lean/Erdos142SA/Challenge.lean` & `lean/Erdos142SA/SheraliAdams142.lean`: Pure-`Init` Lean `4.36.0` proofs (`[propext, Quot.sound]` only, zero `Classical.choice`, zero `sorryAx`), including `sa_tree_soundness`, `sa1_bound_N11`, `sa1_bound_N12`, `sa1_bound_N14`, and `sa_strict_improvement_at_11`.
- `lean/VerifyAxioms.lean`: Kernel `#print axioms` check across all exported theorems.
- `sa1_dual_certs.json`: Exact-`Q` SA-1 dual certificates for `N = 10..18, 21`.
- `verify_erdos142_sa.py` & `test_erdos142_sa_4n7.py`: Zero-float exact-`Q` verifier, independent dual column-sum oracle, and must-fail controls.

## Verification

```bash
cd studies/erdos142_sa_4n7_bounds/lean && lake build && lake env lean VerifyAxioms.lean
cd studies/erdos142_sa_4n7_bounds && python3 -I -B verify_erdos142_sa.py
cd studies/erdos142_sa_4n7_bounds && python3 -I -B test_erdos142_sa_4n7.py
```
