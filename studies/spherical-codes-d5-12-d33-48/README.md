# Exact spherical codes and two-point bounds in dimensions 5 to 12 and 33 to 48

This study certifies 279 strict improvements over the published spherical code table in dimensions 5 through 12, 114 exact constructions in dimensions 33 through 48, and 1,057 exact linear programming duals with 44 exact kissing floors in dimensions 5 through 48. Every check uses exact rational arithmetic in standard Python. No numerical search output is accepted without an exact certificate.

## Contents

* [REPORT.md](REPORT.md) gives the full results, scorecards and method.

* [STAGING.md](STAGING.md) gives the verification and rebuild commands.

* [verify_spherical.py](verify_spherical.py) is the standalone exact verifier. It checks every pair of every explicit code, all dual certificates and 31 adversarial mutations.

* [codes/](codes/) holds 358 explicit code certificates. [lifts/](lifts/) holds 39 structured constructions.

* [certificates/](certificates/) holds the LP duals, all-degree measures and energy bounds.

* [prior_art/](prior_art/) holds the pinned public table snapshots and literature screens used as benchmarks.

* [comparisons.csv](comparisons.csv) is the master ledger of every comparison.

## Verify

```bash
export CUDA_VISIBLE_DEVICES=""
sha256sum --check --quiet SHA256SUMS
python3 -I -B verify_spherical.py --tests-only
python3 -I -B verify_spherical.py --expect
./run_r4.sh
```

All commands run offline with the Python standard library alone.
