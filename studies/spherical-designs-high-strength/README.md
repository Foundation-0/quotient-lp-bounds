# Exact spherical t-designs and algebraic SIC-POVMs

This study certifies 51 equal-weight spherical designs that use fewer nodes than the smallest published construction at the same strength: 41 on the two-sphere, 7 on the three-sphere and 3 on the four-sphere.

It also certifies 5 exact algebraic SIC-POVMs (symmetric informationally complete measurements) in dimensions 39, 52, 67, 103 and 199. Every result ships with an exact rational certificate, an offline verifier and a Lean 4 module with 58 theorems.

## Results

- [REPORT.md](REPORT.md): full tables, obstruction bounds, verification scope.
- [S2.md](S2.md): two-sphere comparisons and obstruction proofs.
- [HIGHER.md](HIGHER.md): three- and four-sphere tables.
- [SIC.md](SIC.md): field and displacement proofs for the five SIC-POVMs.
- [lean_index.md](lean_index.md): the 58 theorems in [lean/SphericalDesignsCert.lean](lean/SphericalDesignsCert.lean).

## Layout

- `results/` holds the JSON certificates, one per design or SIC-POVM.
- `sources/` holds the comparison tables and the retrieval record with links, UTC times and SHA-256 digests.
- `search/` holds the floating-point search scripts that supplied starting points only.
- `lean/` holds the pure-`Init` Lean 4.37.1 module with its lakefile and toolchain.

## Reproduce

Python verification is offline and needs only the standard library:

```sh
sha256sum -c SHA256SUMS
python3 -I -B run_r4_all.py
cd lean && lake build
```

The runner executes both verifier suites in three isolated modes (`-I -B`, `-I -O -B` and `-I -B -W error`) and requires byte-identical output. All 397 mutations are rejected in each mode. The archived receipt is [R4.txt](R4.txt), and [SHA256SUMS](SHA256SUMS) covers every file in this directory.

## Scope

The comparisons do not establish worldwide priority or global minimality. Each certificate proves existence and local uniqueness on its specified slice, and the center of a box need not be a design. The Lean module covers the finite algebra under explicit hypotheses; the analytic fixed-point step and the individual data checks remain in the proof notes and the executable verifiers.
