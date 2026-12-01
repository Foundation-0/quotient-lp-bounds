# Erdos #142 Sherali-Adams Level-1 `4N/7` Bounds (`Erdos142SA`)

Pure-`Init` Lean `4.36.0` formalization and exact-`Q` primal/dual verifier for Erdos #142 (`r_3(N)`) Sherali-Adams level-1 `4N/7` upper bounds.

## Kernel-Checked vs Oracle-Checked Scope

- **Lean kernel-checked (`[propext, Quot.sound]` only, zero `Classical.choice`, zero `sorryAx`):** the generic certificate-soundness theorem `sa_tree_soundness` and the explicit bounds `sa1_bound_N11`, `sa1_bound_N12`, `sa1_bound_N14` — i.e. `7 * sumTo N x <= 4 * N` from `is3APFree N x` for **N = 11, 12, 14 only**.
- **Python exact-Q oracle-checked:** SA-1 dual certificates for **N = 11..18, 21** (`sa1_dual_certs.json`), verified by `verify_erdos142_sa.py` and an independent zero-shared-code dual column-sum oracle. These N values are **not** proved in Lean. The `N = 10` certificate is included as a below-ceiling weak-duality control (`r_3(10) = 5`), not as a `4N/7` bound.
- **Exhaustive `r_3` + witness verification:** runs for **N <= 18** only. `N = 21` is dual-certificate-only; there is no exhaustive `r_3` or witness check for `N = 21`.

## Contents

- `lean/Erdos142SA/Challenge.lean` & `lean/Erdos142SA/SheraliAdams142.lean`: Pure-`Init` Lean `4.36.0` proofs, including `sa_tree_soundness`, `sa1_bound_N11`, `sa1_bound_N12`, `sa1_bound_N14`, and `sa1_arithmetic_facts_at_11` (pure arithmetic comparisons `44 < 66` and `42 <= 44` only — not an SA-improvement theorem).
- `lean/VerifyAxioms.lean`: Kernel `#print axioms` check across all 7 expected exported theorem names.
- `sa1_dual_certs.json`: Exact-`Q` SA-1 dual certificates for `N = 10..18, 21`.
- `verify_erdos142_sa.py` & `test_erdos142_sa_4n7.py`: Zero-float exact-`Q` verifier, independent dual column-sum oracle, and must-fail controls.

## Lean Axiom Enforcement (Fail-Closed)

`check_lean_axioms()` enforces the strict allowlist `{propext, Quot.sound}` across **all** expected exported theorem names (not a denylist). If `lake` is absent from PATH, the verifier is fail-closed: `overall_pass=false` and a nonzero exit. The explicit `--allow-no-lean` flag opts into Python-only static mode (`lean_checked=false`, `overall_pass` never `true`, exit 0 only for the static checks).

## Verification

```bash
cd studies/erdos142_sa_4n7_bounds/lean && lake build && lake env lean VerifyAxioms.lean
cd studies/erdos142_sa_4n7_bounds && python3 -I -B verify_erdos142_sa.py
cd studies/erdos142_sa_4n7_bounds && python3 -I -B test_erdos142_sa_4n7.py
```
