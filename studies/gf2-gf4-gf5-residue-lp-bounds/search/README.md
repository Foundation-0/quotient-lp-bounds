# Discovery and replay

All commands start in the directory containing the report. The [proof checker](../verify_gfq_duals.py) has no third-party dependencies. Discovery was run with CPython 3.13 and the [pinned solver packages](requirements.txt). The generators here derive LP proposals from the pinned distance tables. The mathematical rules are specified in the [report](../REPORT.md).

## Repeat the search

Choose fresh scratch paths outside the staged files. For example, using a shell with Python 3.13 and pip available, run

```sh
scratch=$(mktemp -d)
python3.13 -m venv "$scratch/venv"
"$scratch/venv/bin/python" -m pip install -r search/requirements.txt
"$scratch/venv/bin/python" -B search/replay.py "$scratch/work"
```

The driver starts one solver process per field, at most three at once. Each solver limits BLAS and HiGHS to one thread. The scratch directory holds intermediate JSON Lines files, including unsuccessful cases. The driver reuses a pre-existing `baseQ.jsonl` for that field, so start with an empty work directory after any interrupted first pass. The driver compares the results with the archived files and exits with a diagnostic for any byte differences. Solver versions, platforms or compression libraries can change proposal or archive bytes. Such differences require a fresh mathematical check. The offline checker always uses the files beside it.

1. [lp.py](lp.py) generalizes the basis reconstruction of the ternary study. It scales Krawtchouk entries by square roots of the multiplicities, proposes active sets on either side of the transform and solves the corresponding rational systems with FLINT. Binary even-length and odd-length ambient spaces both use the parity normalization when the distance is even. Each unsuccessful lift leaves a null proposal. Each successful one stores a primal and dual.
2. [layers.py](layers.py) tries strict residual exclusions and rank-dependent separations. It chooses one or more rays until they cover the rank branches or the attempt fails. Signed Johnson capacities are field specific. Auxiliary proofs are collected as the recursion succeeds.
3. [repair.py](repair.py) looks for one-sided certificates, including at thresholds missed by the first lift. A numerical vector is scaled, coefficients are rounded and the constant is recomputed from exact column minima. Mathematically constrained signs are imposed before evaluation.
4. [pencil.py](pencil.py) separates possible weight tuples on the projective lines through a fixed center. [deep.py](deep.py) adds the weight phase at selected ranks and tries higher degrees. These search by adding violating columns to the LP and checking the final integer expression against every generated tuple. [qr.py](../prior_art/five/qr.py) handles the independent quinary residue-set search. It uses sorted residue tuples.
5. [assemble.py](assemble.py) uses the strongest resulting dimension ceiling per open cell, preferring direct proofs on ties, and emits the required dependency graphs and claims. The comparison CSVs guide target selection and novelty labels. They cannot supply a mathematical proof node. The binary parity step and propagation are checked against the original parameter triple.

The compact proofs in the report have their own explicit coefficients in `compact()`. They are alternative hand-sized choices of the coefficients, independent of solver replay. To read the larger selected polynomials, for example, run

```sh
python3 -I -B - <<'PY'
import gzip, json
with gzip.open("certificates/gf2.jsonl.gz") as f:
    print(next(row for row in map(json.loads, f) if row[:3] == [125, 111, 6]))
PY
```

## Capture fresh comparison data separately

```sh
fresh=$(mktemp -d)
python3 -I -B search/fetch.py "$fresh/grassl"
```

This downloads the full three tables with curl, parses both link parameters and cell titles, checks the triangular grids, and records raw and parsed SHA-256 values. Changing the baseline requires recomputing the comparisons and proofs. See the [first](../prior_art/FINDINGS.md) and [second](../prior_art/five/FINDINGS.md) audits for refresh instructions for other sources. Running the verifier needs no refresh.
