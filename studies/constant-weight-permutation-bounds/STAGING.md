# Clean staging for Foundation-0/quotient-lp-bounds

Copy the files listed below together, retaining their relative paths. The directory is a standalone submission. No remote changes were made. The checksum list covers everything except itself. Research logs, working notes, binaries, solver environments and original response bodies are excluded.

## Offline replay

Run with Python 3.11 or later from this directory. The exact verifier uses only the standard library. R4.txt holds the common stdout. The three files compared in the original run each had SHA-256 `82ab4a6ed63b2989ff9b42bf114cec0f0ba3f8b7734bdf48fa70a391d232a1ab`.

```sh
sha256sum -c SHA256SUMS
python3 -I -B verify_exact.py | cmp - R4.txt
python3 -I -O -B verify_exact.py | cmp - R4.txt
python3 -I -B -W error verify_exact.py | cmp - R4.txt
```

## Optional discovery replay

`bash search/rebuild.sh` compiles all nine programs with `gcc -O3 -std=c11 -march=native -Wall -Wextra -Werror -Wpedantic`, rebuilds all witnesses in a temporary directory and compares their bytes. The 50-word seed is a decimal encoding of the source identified by cw_seed.json. The extensive search sweeps are not needed to reproduce the submitted arrays.

`bash search/rebuild.sh --duals` additionally regenerates the numerical LP and SDP exports. Discovery used Python 3.13.18, NumPy 2.6.0, SciPy 1.18.1, CVXPY 1.10.0 and Clarabel 0.11.1 with one BLAS thread and CUDA disabled. Numerical solvers can return different duals across platforms. The archived proofs are checked by integer replay regardless of solver behavior.

The targets file records the tested exclusion sizes of retained duals. A leading u denotes the unscaled model, and b selects the binary model with code centers only. The incidence proof and short recursions have no numerical discovery dependency.

For provenance only, `python3 search/baselines.py INPUT_DIRECTORY` reads the two successful HTML snapshots with Beautiful Soup and lxml and writes the numerical baseline CSV. Raw snapshots are not included.

## Exact allowlist

The 129 files total 2,707,869 bytes.

```text
REPORT.md
PROOFS.md
R4.txt
README.md
SHA256SUMS
STAGING.md
certificates/actions.json
certificates/characters.json
certificates/incidence.json
certificates/recursions.json
certificates/results.csv
certificates/triple_17_6_0.json
certificates/triple_18_4_0.json
certificates/triple_19_6_9.json
certificates/triple_20_6_9.json
certificates/triple_21_6_0.json
certificates/triple_22_6_10.json
certificates/triple_22_6_9.json
certificates/triple_23_10_0.json
certificates/triple_23_6_10.json
certificates/triple_24_8_10.json
certificates/triple_24_8_11.json
certificates/triple_25_10_10.json
certificates/triple_25_10_9.json
certificates/triple_25_8_10.json
certificates/triple_26_8_10.json
certificates/triple_28_10_12.json
certificates/triple_29_10_11.json
certificates/triple_29_10_12.json
certificates/triple_29_10_14.json
certificates/triple_29_12_11.json
certificates/triple_30_10_11.json
certificates/triple_30_10_12.json
certificates/triple_30_12_10.json
certificates/triple_30_12_11.json
certificates/triple_30_12_12.json
certificates/triple_31_10_11.json
certificates/triple_31_10_12.json
certificates/triple_31_10_13.json
certificates/triple_31_10_7.json
certificates/triple_31_12_10.json
certificates/triple_31_12_11.json
certificates/triple_31_12_12.json
certificates/triple_31_12_13.json
certificates/triple_32_10_12.json
certificates/triple_32_10_13.json
certificates/triple_32_12_10.json
certificates/triple_32_12_11.json
certificates/triple_32_12_13.json
certificates/triple_32_12_14.json
certificates/triple_32_12_15.json
certificates/triple_33_10_7.json
certificates/triple_34_10_8.json
certificates/triple_35_10_8.json
prior_art/AUDIT.md
prior_art/action_checks.json
prior_art/action_comparison.csv
prior_art/additional.csv
prior_art/barta_reader.csv
prior_art/bin_audit.json
prior_art/bin_comparison.csv
prior_art/brouwer.csv
prior_art/brouwer_fetch.csv
prior_art/cw_24_audit.json
prior_art/cw_24_queries.json
prior_art/cw_audit.json
prior_art/cw_inputs.json
prior_art/cw_queries.json
prior_art/cw_seed.json
prior_art/cw_seed.txt
prior_art/github_checks.csv
prior_art/last_web.json
prior_art/late_checks.json
prior_art/paper_trail.csv
prior_art/perm_audit.md
prior_art/perm_bounds.csv
prior_art/perm_fetches.csv
prior_art/perm_queries.json
prior_art/pr395.csv
prior_art/pr411.csv
prior_art/priority_web.json
prior_art/projection_follow.csv
prior_art/projection_papers.csv
prior_art/projection_web.json
prior_art/refresh.csv
prior_art/smith_reader.csv
prior_art/student.csv
prior_art/upper_cells.json
prior_art/upper_comparison.csv
prior_art/upper_crosschecks.csv
prior_art/upper_filelist.csv
prior_art/upper_follow.csv
prior_art/upper_github.json
prior_art/upper_nested.csv
prior_art/upper_portals.csv
prior_art/upper_sources.csv
prior_art/upper_tables.csv
prior_art/upper_web.json
search/baselines.py
search/bin_build.py
search/bin_cosets.c
search/bin_switch.c
search/bin_trade.c
search/character_lp.py
search/cw_colors.c
search/cw_cyclic.c
search/cw_exchange.c
search/cw_products.py
search/cw_sidon.c
search/cw_walk.c
search/integer_actions.py
search/perm_orbits.c
search/rebuild.sh
search/targets.txt
search/triples.py
verify_exact.py
witnesses/bin_17_4.json
witnesses/bin_17_6.json
witnesses/bin_24_10.json
witnesses/bin_25_8.json
witnesses/bin_26_10.json
witnesses/bin_27_12.json
witnesses/cw_21_4_9.json
witnesses/cw_23_4_9.json
witnesses/cw_24_4_9.json
witnesses/cw_25_10_8.json
witnesses/cw_31_12_8.json
witnesses/perm_19_17.json
witnesses/perm_6_4.json
```
