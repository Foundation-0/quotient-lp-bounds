# Search and exact replay

For the claimed theorems use `sh verification/check.sh` from the study root. It needs only standard system utilities and Python. Neither search programs nor network responses are imported by the verifier. Additional discovery tools here support a separate, optional full sweep.

## Reconstruct the entire ordinary LP sweep

The tested search environment was CPython 3.13.18 with the [pinned packages](requirements.txt). From the study root, choose a fresh environment outside the study and activate it.

```sh
python3.13 -m venv ../gfq-grand-slam-env
. ../gfq-grand-slam-env/bin/activate
python3 -m pip install -r search/requirements.txt
sh search/replay.sh frontier
```

The script prints the fresh scratch directory it creates. Retain it to examine about 161 MiB of raw pairs. For each field it uses `frontier.py lift Q WORK` to recover the exact pairs from `certificates/basisQ.jsonl.gz`. Of 28,085 records, 27,532 give two support lists and 553 store the actual integer vectors because the support sizes differ. A basis specifies the positive weights $X$ and positive orders $Y$. With primal mass one at zero and dual constant one, solve
$$
 K_{Y,X} a_X=-K_{Y,0},\qquad K_{Y,X}^{\mathsf{T}} v_Y=-\mathbf1 .
$$
An equivalent complementary system is smaller in some cases. FLINT produces candidate vectors. The [separate sweep check](../audit/sweep.py) reads the reconstructed pairs without importing the solver or FLINT. It uses the standalone verifier's integer and fraction arithmetic to recompute every feasibility constraint, both objectives and the inequalities $q^m\le\mathrm{opt}<q^{m+1}$ for each [listed floor](../certificates/coverage.csv). The transcript must match [sweep.txt](../verification/sweep.txt). This check was run both on the original full sweep and the compact reconstruction.

For each normalized optimum still above the lower dimension, scale the nonzero masses down to attain size $q^{\min(m,U)}$ with $U$ the pinned upper dimension. This preserves ordinary feasibility by convexity with the unit mass at zero. On those trial spectra the checker tests elementary residual zeros and selected additional moment conditions. These include the binary bias and two signed shifts, or nonbinary residue prices, shifted products and, at eight and nine, prime-field support. Failure of a particular spectrum only motivates further search. A valid upper bound requires a proof covering every potential spectrum.

## Search from scratch

To rerun numerical discovery use `sh search/replay.sh discover` in the same environment with GNU C++, GMP with C++ headers, and quadmath. The driver compiles into scratch and runs up to four single-threaded field jobs. This is substantially slower than replaying the saved bases. The original sweep and follow-up searches were run in stages. The convenience driver consolidates those stages. Numerical solver versions, degeneracy and tie choices can affect which certificates are found. The driver compares resulting claims and floors to the sealed files, leaving all discovery output in scratch. The release checks use the actual archived proofs. The full consolidated discovery command has not been repeated end to end.

1. `lp.py` normalizes binary odd thresholds by parity extension and uses even weights for binary even thresholds. Other fields use all weights at or above threshold. HiGHS, scaled Krawtchouk matrices and consecutive-distance simplex runs propose supports. `advance.cpp` uses quadruple precision, `precise.cpp` uses GMP multiprecision, and `tableau.cpp` uses integer tableaux with a common denominator and numerical pricing. `complete.py` tries missing supports in successive passes. The exact solve and sign checks reject invalid proposals. Floating values play no role in deciding validity.
2. `layers.py` recursively attempts residual zeros for eligible weights. On the binary side it also searches rank, residue and signed-moment inequalities on sides of dimension at most 54 for the primal and 53 for the dual. The trials use available first-pass bases and the binary continuation pass. A missing first-pass basis can leave a trial at the original Grassl dimension. The completed LP inventory is used in final selection.
3. `split.py` prices split polynomials by column generation and checks candidates by integer optimization over the deficits. Primary pools comprised 1,083 binary, 260 septenary, 372 octary and 396 nonary triples. There were 157, 12, 18 and 25 successful trials, respectively, before removing overlaps. The screen uses dimensions through 31 in binary and 22 in the other fields and filters by the ratio of the LP optimum to the trial code size. See `run` for the exact filters. `splitdual.py` treats the specific nonary length-128, redundancy-six problem over all 29 possible minima.
4. `residues.py` tests line prices with shrinking sets of allowed residues. It includes nonbinary fiber products on the dual and prime-field support conditions at eight and nine. The closer numerical comparisons select targets, using a side of dimension at most 43. There were 1,205, 2,230 and 1,828 targets over 7, 8 and 9, respectively. All nine successes are separately checked alternatives. The cap and plane rules are applied at the explicit parameters in `assemble.py`.
5. `assemble.py WORK OUTPUT` selects one strongest found implication per open cell and retains its transitive dependencies. Use `frontier.py pack WORK OUTPUT` to compact a completed sweep. The search is exhaustive in first-layer open-cell coverage. It does not exhaust all possible higher-order refinements or all implications between codes.

## Files and mathematical conventions

Each compressed proof stream `gfQ.jsonl.gz` contains one JSON array `[n,k,d,proof]` per line, ordered so all non-elementary prerequisites precede their users. Each means exclusion of dimension $k$ at threshold $d$. A claim gives its own $q,n,d$, the two Grassl dimension endpoints, improved dimension, prior comparison, classification, matching sources, method, action and root triple.

* `lp` contains the excluded weights and `[num,den,a,scale,v]`. The candidate distribution has positive-weight entries `a/scale`. The polynomial has constant `den` and remaining coefficients `v`, with value `num` at zero.
* `rank` contains the excluded weights, the separating polynomials and a reserved extension flag equal to zero. Each polynomial lists the side, constant, phase coefficient, ordinary coefficients, signed shift terms and fixed contribution. The checker covers every admissible hull dimension and sign.
* `split` records exclusions on the two levels and the positive coefficients indexed by the two degrees. `dualsplit` records each permitted center weight and coefficients confined to known zero degrees.
* `cap`, `plane` and `baer` select the limited parameter-specific arguments. The separate `residues.jsonl` records include the field, triple, side and successive residue price certificates.

The [proofs](../audit/PROOFS.md), [split derivation](../audit/SPLIT.md), [Baer subplane argument](../audit/BAER.md) and [plane argument](../witnesses/PLANE.md) justify the inference rules. The main verifier accepts no bound based on a recorded database ceiling alone.

## Refreshing external inputs

Run `python3 -I -B search/fetch.py NEW_DIRECTORY` with curl installed. The program checks the index lengths and compares two parses of each table before writing CSV and digest receipts. The [witness notes](../witnesses/README.md) and [prior-art notes](../prior_art/FINDINGS.md) document their separate capture programs. New server responses may differ. Keep any new capture separate from the pinned inputs.
