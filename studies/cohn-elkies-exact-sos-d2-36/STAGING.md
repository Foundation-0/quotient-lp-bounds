# Reproduction and review

The package is local and CPU-only. The Lean module
[CohnElkiesSOS.lean](CohnElkiesSOS.lean) compiles under Lean 4.37.1 with
`import Init` only. `lake build` exits 0 with zero warnings, and
`leanchecker --fresh CohnElkiesSOS` exits 0. The module contains zero
`sorry`, `admit`, `axiom`, `unsafe`, `native_decide` or `partial`. Its three
`decide +kernel` goals are kernel-verified. No Lean build product is committed.

## Verification without dependencies

Run these commands in the directory containing this file. Use CPython 3.11
or newer. No generator, dataset download, package install or network is
needed to check the proofs.

```sh
export CUDA_VISIBLE_DEVICES="" OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
sha256sum -c SHA256SUMS
python3 -I -B verify_cohn_elkies_exact.py
python3 -I -B check_theta.py
```

[The primary checker](verify_cohn_elkies_exact.py) verifies all 34
witnesses, their inventory and dimensions, the conclusions recorded in the
tables, and the rejection of 32 specific faults. Its mathematical operations
use integers and `Fraction`. It checks packing comparisons conditional on
[the cited inputs](references.json). It does not import the search code.

[The theta checker](check_theta.py) audits the comparison energies and
shortfalls independently of the Arb evaluations in the generator.

For the three-mode replay, run `bash check_parity.sh`. The script runs each
checker under `-I -B`, `-I -O -B`, and `-I -B -W error`. It compares the raw
bytes with `cmp` and writes the common primary stdout to [R4.txt](R4.txt).
[R4-parity.txt](R4-parity.txt) records the interpreter version, the three
stdout digests and both parity results. Check the manifest before replay.

Changing interpreter versions may change the version line of the parity log.

## File format

All coefficients are reduced rational strings `n` or `n/d` with a positive
denominator. All polynomial arrays are in increasing powers of **s**. The
array `c` is indexed by Laguerre mode. A block with lists `plain` and
`shifted` denotes

$$
\sum_{(w,p)\in\mathrm{plain}} w p(s)^2
+(s-h)\sum_{(w,p)\in\mathrm{shifted}} w p(s)^2 .
$$

The checker uses $h=s_0$ for `minus_P_sos` and $h=0$ for `Q_sos` and
`gap_sos`. In particular the coefficients of each square are already
expanded in the original variable. Weights must be strictly positive.
The packing field `density` contains either `exact` or `lo` and `hi`.
The latter enclose the value of the *upper bound*. Only the upper endpoint
can be used directly as a guaranteed upper bound for packings.

The energy fields `alpha`, `taylor_degree` and `lower` use the direct or
dual formula in [ENERGY.md](ENERGY.md).

The atlas and convergence CSV columns ending in `_lo`, `_hi` use a
$10^{-100}$ grid. Their `record_excess` and `named_excess` intervals
enclose ratios minus one, without multiplying by 100. The AJ20 columns
are numerical reference data. Empty comparison fields indicate a missing
reference or a subtraction omitted owing to source precision or matching
truncations. The energy CSV uses a separate $10^{-68}$ grid.

## Optional regeneration

Use a fresh copy when regenerating, since the following overwrites the
artifacts. The only search dependency is python-flint 0.9.0. The recorded
generation environment used CPython 3.13.18 and one FLINT thread per
process. At most four simultaneous generators were used. This serial
recipe uses a single worker.

```sh
export CUDA_VISIBLE_DEVICES="" OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
python3 -m venv /tmp/cohn-elkies-rebuild
/tmp/cohn-elkies-rebuild/bin/python -m pip install -r requirements.txt
/tmp/cohn-elkies-rebuild/bin/python -B generate_packing.py
/tmp/cohn-elkies-rebuild/bin/python -B generate_atlas.py
/tmp/cohn-elkies-rebuild/bin/python -B generate_energy.py
bash check_parity.sh
```

`generate_packing.py --dimensions 2 8 24` regenerates only the selected
dimensions and their degree ladders. The default uses [seeds.json](seeds.json),
so no external solver state is needed. To reconstruct these starting values
from scratch, obtain `dataminusone.txt` from the
[2020 MIT archive](https://dspace.mit.edu/handle/1721.1/125646), check its

SHA-256 against `sources.aj20_file_sha256` in [references.json](references.json),
then run the following in the generation environment.

```sh
python -B generate_packing.py --extract /path/to/dataminusone.txt
```

The seed integers are $4\pi$ times the published scaling dimensions,
rounded after multiplication by $10^{44}$ in dimension 2 and $10^3$
elsewhere. They are solely starting values for the optimization.
Recheck regenerated witnesses even if the platform or numerical library
produces different last digits.

The manifest covers the staged sources, tables, references, certificates,
reports and replay logs. It excludes itself, transient caches and the
pre-existing, continuously updated orchestration log.
