# Formal proof index

[SphericalDesignsCert.lean](lean/SphericalDesignsCert.lean) compiled without warnings under Lean 4.37.1. It imports only `Init` and contains 58 theorems. The source introduces no axioms, proof placeholders or native decision procedures. Dependency checks on the principal results reported only the standard foundations `propext`, `Classical.choice` and `Quot.sound`.

```sh
cd lean && lake build
```

Names below are relative to the namespace `SphericalDesignsCert`.

| Section | Theorems | Scope |
|---|---|---|
| `Krawczyk` | `norm_triangle`, `op_triangle`, `mv_bound`, `mm_bound` | Maximum coordinate norm, maximum absolute row sum and product inequalities on finite arrays over an ordered field, including the rationals |
| `Krawczyk` | `perturbation`, `strict_factor`, `strict_inclusion` | If the matrix error has norm at most δ, use q = ‖I − RJ‖ + ‖R‖δ. The test ‖R‖‖f‖ + qr < r gives q < 1 for r > 0 and sends every allowed image strictly into the centered box |
| `Krawczyk` | `slope_contraction`, `fixed_unique`, `scaled_step` | A uniform slope enclosure implies the Lipschitz bound. Two fixed points in the box coincide for a factor below one. The integer test clears denominators |
| `Orbits` | `odd_vanish`, `cyclic_odd`, `ih_odd` | Pairwise cancellation of every odd homogeneous observable, including odd spherical harmonics, for any list of representatives and its antipodes |
| `Orbits` | `geometric`, `character_zero`, `cyclic_nonmultiple`, `paired_mixed_zero`, `ih_nonmultiple` | A primitive rotation kills the mixed mode with exponents p and q whenever their residues differ modulo m. The fivefold result uses twelve cosets and their antipodes |
| `Delsarte` | `identity2` to `identity5`, `diagonal`, `bound2` to `bound5` | Given the projected sphere moments of a Gram row containing 1, the bounds are N ≥ d + 1, N ≥ 2d, 2N ≥ d(d + 3) and N ≥ d(d + 1), respectively, in ambient dimension d. The odd cases also require entries ≥ −1 |

The proofs take the slope enclosure, orbit representatives, primitive character and projected moments as hypotheses where they are used. Verification of individual data files, group enumeration, the analytic mean value argument and existence by completeness are outside this module.
