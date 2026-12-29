# Exact Rational Cohn–Elkies Sphere-Packing Bounds (d=2..36)

This study certifies upper bounds on sphere-packing density in dimensions 2
through 36 using the Cohn–Elkies linear programming method. Every bound is
proved by an exact rational certificate: a pair of polynomials with rational
coefficients, together with explicit weighted-sum-of-squares decompositions.

A standalone Python script checks the certificates using only integer and
fraction arithmetic. No floating point, no numerical solver, and no external
dependency is needed to verify the proofs.

The same method gives lower bounds on Gaussian core energy at unit number
density in dimensions 2, 8 and 24 for three potential exponents.

## What is here

- `certificates/` holds 34 JSON witnesses: 16 packing bounds (one per
  dimension), 9 extra packing certificates tracking how the bound improves
  with polynomial degree in dimensions 2, 8 and 24, and 9 Gaussian energy
  certificates.

- `results/` holds three CSV tables: the packing atlas, degree-by-degree
  convergence data, and the energy comparisons.

- `verify_cohn_elkies_exact.py` is the standalone verifier. It checks every
  certificate, every table entry, and rejects 32 planted faults.

- `check_theta.py` independently audits the energy comparison intervals
  using integer interval arithmetic.

- `CohnElkiesSOS.lean` is a Lean 4.37.1 module that formalises the rational
  polynomial arithmetic, the algebraic Fourier involution on Laguerre modes,
  and the sign implications. It compiles with `import Init` only. Three
  cubic test certificates are proved by `decide +kernel`.

- `REPORT.md` gives the full packing atlas, the convergence tables, and the
  proof strategy. `ENERGY.md` covers the Gaussian energy bounds.
  `STAGING.md` has reproduction and verification instructions.

## Quick verification

```sh
export CUDA_VISIBLE_DEVICES="" OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
sha256sum -c SHA256SUMS
python3 -I -B verify_cohn_elkies_exact.py
python3 -I -B check_theta.py
```

For the three-mode replay (isolated, optimized, and warnings-as-errors
interpreters, comparing raw stdout bytes):

```sh
bash check_parity.sh
```

All three modes must produce byte-identical output. See `R4.txt` and
`R4-parity.txt` for the recorded results.

## Lean module

```sh
lake build
lake env leanchecker --fresh CohnElkiesSOS
```

Both commands exit 0. The module uses only `Init` and contains no `sorry`,
`admit`, `axiom`, `unsafe`, `native_decide` or `partial`.

## Scope and limits

The certificates prove the stated bounds conditional on the cited
literature inputs recorded in `references.json`. The packing bounds are
upper bounds on density; the energy results are lower bounds on mean energy
per point.

Neither set of results claims a new packing record or universal optimality.
The Lean module covers the algebraic and sign structure; the analytic
theorems (Poisson summation, the Fourier transform identity for Gaussians)
and the high-degree JSON certificates are outside it.
