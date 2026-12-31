# Exact rational three-point bounds for spherical codes

This study ships 18 exact-rational Bachoc-Vallentin three-point SDP certificates for spherical code upper bounds, plus 11 infinite-degree Delsarte LP obstructions. Every check runs in pure Python standard library with exact integer and Fraction arithmetic: zero floats, zero divisions in the proof path, zero assertions. No optimizer, external algebra system or tolerance enters acceptance.

## What is proved

The certificates prove upper bounds on A(d, s), the maximum size of a spherical code in dimension d with all pairwise inner products at most s. Highlights: A(4, 1/2) = 24, A(8, 1/2) = 240, A(3, 1/sqrt(5)) = 12.

Eleven new three-point bounds sit below what any degree of the ordinary Delsarte LP can deliver by flooring. Each of those eleven rows also carries an explicit finitely-supported measure that obstructs every degree of the ordinary LP at the stated integer threshold.

Novelty tags: 7 control rows are N0 (known results, reproved exactly), 11 rows are N2_provisional (strict improvement over every located published bound, search-relative and subject to revision), 0 rows are N1. The full row-by-row table, the derivations and the prior-art audit are in [REPORT.md](REPORT.md) and [PRIOR_ART_SPHERICAL_CODES.md](PRIOR_ART_SPHERICAL_CODES.md).

## Contents

- `certificates/*.json`: the 18 exact certificates, bound to `portfolio.json`.

- `seeds/*.json`: the 16 integer search seeds used for deterministic regeneration.

- `lp_obstructions.json`: the 11 all-degree LP obstruction measures.

- `charts.json`: integer stereographic parameters for the comparison codes.

- `verify_spherical_codes.py`: the exact checker (pair and triple SOS identities, fraction-free LDL, floors, LP tails, manifest seal).

- `mutate_spherical_codes.py`: 75 negative mutation families, all killed.

- `check_known_codes.py`: independent point-set evaluation on known codes and sampled triples.

- `generate_spherical_codes.py`: offline numerical search plus deterministic `replay` from seeds.

- `reproduce.py`: reruns the nine acceptance commands and reseals the package.

- `verification.txt`, `mutation_audit.txt`, `point_checks.txt`, `parity.txt`: recorded transcripts.

- `SHA256SUMS`: digests of every shipped file except itself.

## Verify

Run from this directory:

~~~sh
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C
sha256sum -c SHA256SUMS
python3 -I -B verify_spherical_codes.py --seal
python3 -I -B verify_spherical_codes.py
python3 -I -B mutate_spherical_codes.py
python3 -I -B check_known_codes.py
~~~

Expected results: `SHA256SUMS OK` from the seal, `PASS 18 certificates` from the verifier, `PASS 75 families killed. 0 survivors.` from the mutation suite, and `PASS 18 certificates. 64 sampled triples each. Zero violations.` from the point checker. All three scripts also run clean under `-I -O -B` and `-I -B -W error` with byte-identical stdout; see `parity.txt`.

Deterministic regeneration of all 18 certificates from the shipped seeds, no solver needed:

~~~sh
mkdir -p .work
python3 -B generate_spherical_codes.py replay .work/replay
diff -rq certificates .work/replay
~~~

## Limits

The bounds are exact and machine-checked, but the novelty tags are search-relative: unpublished or unindexed numerical three-point computations are not excluded. The LP obstructions concern the ordinary positive-type pair LP only, not strengthened hierarchies. The two-sphere Tammes rows are controls; no new two-sphere optimum is claimed.
