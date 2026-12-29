# Mixed Ternary/Binary Covering Code Lower Bounds

This directory certifies lower bounds for covering codes over mixed alphabets
`{0,1,2}^t x {0,1}^b` with covering radius `R`. The space has `3^t * 2^b`
points. A covering code is a set of centres such that every point lies within
distance `R` of some centre. The question is: how small can the code be?

## What is here

- `verify_ternary_covering_exact.py`: standalone exact verifier. Pure Python
  standard library, integer and fraction arithmetic only, no floats.

- `certificates/`: 35 exact JSON certificates for cells with `t + b = 14` and
  `R` in `{1, 2, 3}`, plus 19 small explicit-code certificates.

- `lean/TernaryCoveringMod3.lean`: pure-Init Lean 4.37.1 module proving the
  LP dual soundness theorem (zero axioms, imports only `Init`).

- `results/baseline.csv`: prior art table (Keri, Shao et al., van Lint and
  van Wee, sphere-covering bound).

- `results/r4_verification_full.log`: full verification output.

## Method

The bounds come from linear programming duality over local configuration
features. For each point `x`, integer features `f_r(x)` describe the local
neighbourhood of `x` in the code. A certificate provides integer multipliers
`Y_r` with common denominator `den` such that the pointwise inequality

    y0 + sum_r Y_r * f_r(x) <= 0

holds for every valid local configuration. Summing over all `X` points and
using double-counting identities `sum_x f_r(x) = M * c_r` (where `M` is the
code size) gives `X * y0 + M * sum_r Y_r * c_r <= 0`, hence
`M >= X * y0 / (-sum_r Y_r * c_r)`.

Three models are used. R1LINE handles radius 1 with a line-refined
configuration model with 10 features. RGX handles radius R >= 2 with a
residue/excess model and exact shell enumeration. R1DEL adds Delsarte
inequalities chained to exclude specific code sizes between the R1LINE bound
and the final bound.

## Verification

Run the full verification:

    python3 -I -B verify_ternary_covering_exact.py

Three parity modes were tested with identical output:

    python3 -I -B       verify_ternary_covering_exact.py
    python3 -I -O -B    verify_ternary_covering_exact.py
    python3 -I -B -W error verify_ternary_covering_exact.py

Results: 35 cells verified, 0 failures. 1074 adversarial mutations rejected
(1074/1074), including multiplier perturbations, sign flips, bound inflation,
and non-covering sets. 70/70 constraint ablations confirmed load-bearing.
57 small explicit covering codes checked pointwise.

Verifier SHA-256: `f9593f939d501ffaee05f89c7cb0b83de941fb2a4bc8bd3b91045c529622d78d`
Output SHA-256 (all 3 modes identical): `a2f501a6f64f4a4bd39900aef651fd9a280ceb9fd65d00da7a8a78864e2b3b50`

## Lean certification

The Lean module proves the LP dual soundness theorem: if `X*y0 <= M*S` with
`S > 0`, then `X*y0 < (M+1)*S`, which is the division-free form of
`M >= ceil(X*y0/S)`. The module imports only `Init`, uses no `sorry`,
`admit`, `axiom`, `native_decide`, or `unsafe`, and all theorems are
zero-axiom.

Build and check:

    cd lean
    lake build
    lake env leanchecker --fresh TernaryCoveringMod3

Lean file SHA-256: `5beb4c4a5f5f6c2d73cf6b8e623838609cb39730db268876e797ead78b25ec92`

## Results: 19 strict improvements, 16 matches or weaker

All 35 cells have `t + b = 14`. Prior art sources checked: Keri mixed tables
(Nov 2011), Shao et al. (Zenodo 25434359, covers only `b + t <= 13`), van Lint
and van Wee (1991) Theorem 5, a merged math0 study of mixed-alphabet covering
codes, and all open PRs in Foundation-0/quotient-lp-bounds and
Foundation-0/math0.

N1 means the certified bound strictly exceeds every located prior bound and
the published van Lint and van Wee Theorem 5 bound. N0 means the certificate
matches or falls below the best known bound. In the tables below, "math0"
refers to the merged math0 mixed-alphabet covering code study and "vLvW" 
refers to van Lint and van Wee (1991) Theorem 5.

### N1 strict improvements (19 cells)

| R | t | b | Certified | Prior best | Margin | Prior source |
|---|---|---|-----------|------------|--------|--------------|
| 1 | 1 | 13 | 1555 | 1549 | +6 | vLvW |
| 1 | 3 | 11 | 3138 | 3134 | +4 | vLvW |
| 1 | 4 | 10 | 4502 | 4497 | +5 | vLvW |
| 1 | 5 | 9 | 6399 | 6389 | +10 | vLvW |
| 1 | 7 | 7 | 13143 | 13122 | +21 | vLvW |
| 1 | 9 | 5 | 27171 | 27129 | +42 | vLvW |
| 1 | 11 | 3 | 56499 | 56417 | +82 | vLvW |
| 2 | 1 | 13 | 225 | 223 | +2 | vLvW |
| 2 | 2 | 12 | 296 | 294 | +2 | vLvW |
| 2 | 3 | 11 | 381 | 380 | +1 | math0 |
| 2 | 4 | 10 | 514 | 512 | +2 | vLvW |
| 2 | 5 | 9 | 714 | 711 | +3 | vLvW |
| 2 | 7 | 7 | 1279 | 1277 | +2 | vLvW |
| 2 | 8 | 6 | 1776 | 1772 | +4 | vLvW |
| 2 | 11 | 3 | 4579 | 4575 | +4 | vLvW |
| 3 | 2 | 12 | 60 | 59 | +1 | vLvW |
| 3 | 3 | 11 | 79 | 78 | +1 | math0 |
| 3 | 6 | 8 | 158 | 157 | +1 | vLvW |
| 3 | 7 | 7 | 206 | 205 | +1 | vLvW |

### N0 matches or weaker (16 cells)

| R | t | b | Certified | Best known | Note |
|---|---|---|-----------|------------|------|
| 1 | 2 | 12 | 2269 | 2269 | ties vLvW |
| 1 | 13 | 1 | 118098 | 118098 | reproduces known exact value |
| 2 | 6 | 8 | 959 | 961 | below math0 by 2 |
| 2 | 9 | 5 | 2497 | 2504 | below math0 by 7 |
| 2 | 10 | 4 | 3340 | 3341 | below math0 by 1 |
| 2 | 12 | 2 | 6671 | 6689 | below math0 by 18 |
| 2 | 13 | 1 | 9010 | 9020 | below math0 by 10 |
| 3 | 1 | 13 | 45 | 45 | ties vLvW |
| 3 | 4 | 10 | 99 | 99 | ties vLvW |
| 3 | 5 | 9 | 124 | 125 | below math0 by 1 |
| 3 | 8 | 6 | 277 | 277 | ties math0 |
| 3 | 9 | 5 | 371 | 373 | below math0 by 2 |
| 3 | 10 | 4 | 477 | 479 | below math0 by 2 |
| 3 | 11 | 3 | 616 | 617 | below math0 by 1 |
| 3 | 12 | 2 | 820 | 821 | below math0 by 1 |
| 3 | 13 | 1 | 1182 | 1186 | below math0 by 4 |
