# Constant-Weight and Permutation Code Bounds

Exact certificates for constant-weight codes A(n,d,w) and permutation codes M(n,d). The study ships 13 explicit codebooks, 43 three-point duals, 55 character duals, 17 integer action duals, one incidence proof and 29 shortening recursions, all replayed by a standalone integer verifier that uses only the Python standard library.

The strongest results are A(33,10,7) ≤ 134 against a located 136, lower bounds A(21,4,9) ≥ 17,190, A(23,4,9) ≥ 41,445 and A(24,4,9) ≥ 59,981, and M(19,17) ≥ 494 permutations. Thirteen direct permutation upper bounds improve the located records. `REPORT.md` gives the full comparison tables and scope notes.

## Contents

- `verify_exact.py`: standalone verifier, standard library only, imports no discovery code

- `witnesses/`: 13 explicit codebooks (binary, constant-weight, permutation)

- `certificates/`: dual certificates, the incidence proof, recursions and the results ledger

- `search/`: construction and search programs plus the optional rebuild script

- `prior_art/`: dated comparison notes against located public tables

- `REPORT.md`: results, constructions and comparison tables

- `PROOFS.md`: certificate conventions and proof details

- `STAGING.md`: file allowlist and replay instructions

- `R4.txt`: expected verifier stdout

- `SHA256SUMS`: checksums of every file in this directory except itself

## Verification

Run from this directory with Python 3.11 or later:

```sh
sha256sum -c SHA256SUMS
python3 -I -B verify_exact.py | cmp - R4.txt
python3 -I -O -B verify_exact.py | cmp - R4.txt
python3 -I -B -W error verify_exact.py | cmp - R4.txt
```

All three modes must exit 0 with byte-identical stdout, and the verifier rejects 40 deliberate corruptions. `python3 -I -B verify_exact.py --expect REPORT.md` additionally checks that the report pins the results ledger hash.

## Scope

Every comparison is dated against the sources listed in `prior_art/`. The searches cover selected cells, not the full tables, and a newer source can change a priority label without changing any proof. No claim of optimality or table acceptance is made.
