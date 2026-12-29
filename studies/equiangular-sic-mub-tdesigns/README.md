# Exact Equiangular Lines, Quantum Frames and Spherical t-Designs

This study certifies exact results about equiangular line sets, tight frames,
symmetric informationally complete measurements, mutually unbiased bases, and
spherical t-designs. Every result is checked by exact integer or rational
arithmetic. No floating point and no numerical solver is used anywhere.

Five spherical designs on the two-sphere use two fewer points each than the
corresponding published configurations. The replay also proves sharp
restrictions on sections of the 344-line Taylor frame and verifies 22
Weyl-Heisenberg fiducials by exact algebra.

## What is here

- `results/` holds the JSON certificates and CSV tables for all five areas:
  equiangular lines and tight frames, SIC fiducials, mutually unbiased bases,
  and spherical designs.

- `verify_equiangular_exact.py` checks real and complex equiangular line sets,
  tight frames, fixed-angle bounds, and Taylor frame sections. It rejects 280
  planted faults.

- `verify_sic_mub_exact.py` checks 22 SIC fiducials across 20 dimensions,
  including field degrees, Galois groups, and Weyl-Heisenberg displacement
  tests. It also runs the MUB verifier. Together they reject 830 planted
  faults.

- `verify_mub_exact.py` checks real and complex mutually unbiased bases,
  including exact maxima in 12 real dimensions and exclusions in complex
  dimension six. It rejects 341 planted faults.

- `verify_spherical_tdesign_exact.py` checks spherical t-designs on S2 through
  S5, including 17 box certificates, 37 shell certificates, and 5 improvements
  over published tables. It rejects 187 planted faults.

- `run_r4_all.py` runs all verifiers under three interpreter modes (isolated,
  optimized, warnings-as-errors) and requires byte-identical output. Total:
  1297 rejections per mode, 3891 across all three modes.

- `EquiangularFrames.lean` is a Lean 4.37.1 module that formalises the Welch
  bound, projector independence, the Gerzon bound, Seidel matrix equivalence,
  Weyl commutation, and the spherical design criterion. It compiles with
  `import Init` only. 39 theorems, 0 sorry, 0 admit, 0 axiom, 0 native_decide,
  0 unsafe. Five concrete certificates are proved by `decide +kernel`.

- `REPORT.md` gives the full results tables and proof strategy.
  `lines_notes.md`, `sic_notes.md`, `mub_notes.md`, and `designs_notes.md`
  cover the proof details for each area.

## Quick verification

```sh
export CUDA_VISIBLE_DEVICES=""
sha256sum -c SHA256SUMS
python3 -I -B run_r4_all.py
```

All three interpreter modes must produce byte-identical output. See `R4.txt`
for the recorded results.

## Lean module

```sh
lake build
lake env leanchecker --fresh EquiangularFrames
```

Both commands exit 0. The module uses only `Init`.

## Scope and limits

The certificates prove the stated bounds and exclusions conditional on the
cited literature inputs. Some results are strict improvements over published
tables (marked N1 in the reports). Others are exact reproductions (marked N0)
or proved obstructions (marked OBSTRUCTION). No result claims worldwide
priority or unrestricted minimality. The unrestricted dimension-42 equiangular
line gap and the complex dimension-six MUB maximum remain open.
