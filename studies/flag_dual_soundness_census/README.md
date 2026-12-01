# Flag-Algebra Dual Soundness & Census-Coverage Boundary

**Scope, honestly labeled:** generic `Int` SOS/Farkas lemmas (pure-`Init` Lean 4.36.0) plus generic exact-$\mathbb{Q}$ (`Fraction`) PSD certificate verification of an affine row system over a box (`RAMSEY_DUAL_V2` format, independent zero-shared-code verifier). Despite the study name, nothing here is Ramsey-specific: there is no flag-algebra reduction table, no graph census, and no external certificate file in this repo or in any verifier code path. The Lean axiom profile is machine-enforced to the strict allowlist `{propext, Quot.sound}` (zero `Classical.choice`, zero `sorryAx`) by `check_flag_dual_axioms.py` in CI.

## Scope & External Census Boundary

This study provides:

1. **Lean 4.36.0 Abstract Lemmas (`lean/FlagDual/`) — generic `Int` SOS/Farkas:**
   - `DualSoundness.lean`: integer-arithmetic lemmas modelling the SOS dual-bound closure shape (`obj = C - nonnegative terms` implies `obj <= C`), the Farkas transitivity contradiction (`rhs <= ax <= upper < rhs` implies `False`, proved by `omega` on three integers), and a negative-slack sign obstruction. `nonvacuity_theorem3_dual` instantiates `theorem3_sos_dual_bound` at `nBlocks = nSlack = 2`, `C = 100` with the explicit witnesses `witnessPsd`/`witnessS`/`witnessG` (identity hypothesis `rfl`), and `theorem3_negative_slack_obstruction` at `C = 100`, `s0 = -3`, `g0 = 4`; only side conditions and bare numeric comparisons are `decide`d.
   - `CensusBoundary.lean`: propositional lemmas describing the logical boundary between a dual certificate on an audited census and an unconditional Ramsey bound, including a 3-constructor toy countermodel (`ToyGraph.outside`) where census refutation holds without completeness.
   - **Honest description:** these are basic logic/arithmetic facts about `Int` and `Prop`. They have **no formal link** to the `RAMSEY_DUAL` certificate format, to any concrete Ramsey instance, or to the Python verifier. They do not by themselves prove "dual soundness" of any Ramsey certificate.

2. **Independent Exact-$\mathbb{Q}$ PSD / Dual-Gap Verifier (`verify_flag_dual_census.py`):**
   - Verifies the **self-contained built-in sample fixture** (`make_sample_dual_text`, theorem `SAMPLE_DUAL_GAP`): 2 variables, 1 eq / 1 le row, 2 blocks (1 DD, 1 LDLT), exact gap `3/4`, exact certified SOS slack `9/4`.
   - **Soundness binding (`RAMSEY_DUAL_V2` hardening):** every block carries an explicit monomial basis; the verifier expands $\sum_b m_b(x)^T Z_b m_b(x)$ exactly, requires an affine expansion, and requires its constant and linear coefficients to match the `SDP_SUM` line entry-for-entry (`SDP_BINDING_MISMATCH` otherwise) before building the dual objective from the recomputed values. Trivially PSD blocks paired with a forged objective constant are rejected; R5 tamper tests in `tests/test_flag_dual_soundness_census.py` enforce this.
   - Because each $Z_b$ is PSD, the SOS is nonnegative on all of $\mathbb{R}^n$; an affine function bounded below on $\mathbb{R}^n$ is constant, so valid affine SOS reductions here are constant and the `SDP_SUM` sparse vector is zero.
   - Parser caps (R5 negative-tested): `bits <= 1024`, `dim <= 256`, per-row `nnz <= n_vars`, `n_vars <= 4096`, monomial degree `<= 8`, integer tokens `<= 1024` digits.

### The dual-gap identity: exact rational consistency check, NOT independent evidence

The verifier's last step evaluates, at the explicit box optimizer $x^\*$ (the maximizer of `vec_a`$\cdot x$ over the box), the per-row dual residuals and the per-monomial SOS value, and requires

$$\texttt{gap} = \texttt{eq\_residual}(x^\*) + \texttt{le\_residual}(x^\*) - \texttt{SOS}(x^\*)$$

exactly in $\mathbb{Q}$ (`FARKAS_GAP_BINDING_MISMATCH` otherwise). **This is an exact algebraic identity, not an independent non-algebraic check.** With `rhs0` $= \sum_{eq} y b - \sum_{le} y b$ and $a_0 = \sum_{eq} y v - \sum_{le} y v$ the raw row accumulations, the parser builds `rhs` $=$ `rhs0` $-$ `SOS_const` and `vec_a` $= a_0 +$ `SOS_vec`, while row-wise evaluation gives $\texttt{eq\_residual}(x) + \texttt{le\_residual}(x) = \texttt{rhs0} - a_0 \cdot x$ and the affine SOS gives $\texttt{SOS}(x) = \texttt{SOS\_const} + \texttt{SOS\_vec} \cdot x$. Therefore $\texttt{rhs} - \texttt{vec\_a} \cdot x = \texttt{eq\_residual}(x) + \texttt{le\_residual}(x) - \texttt{SOS}(x)$ for **every** $x$, and the checked equality is the same rational number re-associated in a different order. It holds by construction once the `SDP_SUM` binding check has passed.

What it does establish is **consistency / witness evaluation on the already-verified PSD blocks and dual residuals**: the accumulated objective `(rhs, vec_a)` agrees exactly, in $\mathbb{Q}$, with the row-wise and monomial-wise data at the witness point $x^\*$. It adds no evidence beyond the PSD oracle checks (DD / LDLT), the affine SOS-to-`SDP_SUM` binding, $y \ge 0$ on `LE_ROWS`, and `gap > 0`, and it cannot detect an internally consistent forgery.

The soundness content is carried by those other checks: at any box point satisfying the `EQ_ROWS` and `LE_ROWS`, $\texttt{eq\_residual} = 0$, $\texttt{le\_residual} \le 0$ and $\texttt{SOS} \ge 0$, so $\texttt{rhs} - \texttt{vec\_a} \cdot x \le 0$ and hence $\texttt{gap} = \texttt{rhs} - \max_{box} \texttt{vec\_a} \cdot x \le 0$. A strictly positive gap therefore refutes feasibility of the encoded affine row system on the box — a generic SOS/Farkas infeasibility certificate, not a Ramsey bound.

## What CI Verifies Here (and What It Does Not)

**Verified in this standalone repo's CI:**
- `lake build` of `lean/FlagDual` (Lean 4.36.0 installed from a SHA-256-verified official release tarball).
- `lake env lean VerifyAxioms.lean` + `check_flag_dual_axioms.py`: strict `{propext, Quot.sound}` allowlist across all 8 expected exported theorem names, fail-closed if `lake` is absent.
- 3-mode (`-I -B`, `-I -O -B`, `-I -B -W error`) parity of `verify_flag_dual_census.py --check` on the built-in sample fixture, and the unit/R5 adversarial test suite.

**NOT verified in this repo — external Ramsey-6-6-result scope:**
- This repo contains **no** `Ergodex-Labs/Ramsey-6-6-result` certificate files, hashes, or download step, and the verifier has **no code path that reads external certificate files**. Earlier claims that this verifier checked cached $R(5,6) \le 81$ / $R(6,6) \le 144$ certificates (with specific block/variable/row counts) are **not reproducible from this repo and are not verified by its CI**; they are withdrawn as out of scope here.
- Any verification of those external certificates would have to happen in a repo that actually includes them, with their flag-algebra reduction tables and census data. Even then, pure `Fraction` verification certifies only the algebraic dual gap (`gap > 0`), i.e. infeasibility of the encoded affine row system on its box; unconditional Ramsey bounds additionally depend on completeness of the external McKay `.g6` censuses, which no algebraic checker establishes.

## Verification

```bash
cd studies/flag_dual_soundness_census/lean && lake build
python3 -I -B studies/flag_dual_soundness_census/check_flag_dual_axioms.py
python3 -I -B studies/flag_dual_soundness_census/verify_flag_dual_census.py --check
python3 -I -B -m unittest discover -s tests -p 'test_*.py' -v
```
