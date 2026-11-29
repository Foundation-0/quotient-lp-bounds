# Technical Report: Exact-$\mathbb{Q}$ Reciprocal Scaling, Sparse Farkas Reduction, Coupled Peeling & Spherical Delsarte LP Duals

- **Study Directory:** `studies/reciprocal_scaling_sparse_farkas/`
- **Execution Regime:** Pure Python 3.10+ standard library (`int`, `fractions.Fraction`, `math.gcd`, `argparse`, `ast`, `errno.{EISDIR,ENXIO}`, `hashlib`, `json`, `os`, `pathlib.Path`, `re`, `stat`, `sys`, `typing`), strictly deterministic CPU-only exact arithmetic (`0` floats, `0` `ast.Div`, `0` `ast.FloorDiv`, `0` `ast.Mod`, `0` negative/non-constant `ast.Pow`, `0` bare `assert`s, `0` wall-clock or laptop timing claims).
- **Canonical Self-Bound & Pinned Artifact:**
  - `reciprocal_farkas_certificate.json`
  - `payload_sha256`: `d2930a9d678ea60519aeb6cac919b6ad0128327c1d2315a82b4d3116ecfa3628`
  - `certificate_sha256`: `fbb3a4df2a35278c22264fbcfc10b8cb117dfcf7c5b7c1d68dbcb87ede4a051e`
  - Raw file SHA-256: `fc41caf636f0cc8b89d3a4114f3ce084dec1e17994892d26a5e86d7e460c9899`

---

## 1. Closed-Allowlist Pure-$\mathbb{Z}/\mathbb{Q}$ AST Self-Audit & Strict I/O

Every `--write`, `--check`, and `--json` execution of `verify_reciprocal_farkas.py` reads its own source bytes via `O_NOFOLLOW | O_NONBLOCK` + `fstat(S_ISREG)` (`<= 1 MiB`) and executes `verify_ast_purity`:
- Rejects `ast.Div` (`/`), `ast.FloorDiv` (`//`), `ast.Mod` (`%`), `ast.Assert`, `ast.FormattedValue.format_spec`, `float`/`complex` constants, non-constant or negative `ast.Pow` / `pow(...)`, reflection/dunder attributes, unallowlisted imports/from-imports/relative imports/aliases, string/1-argument/keyword `Fraction(...)` calls, local aliasing of `Fraction`/`pow`/`type`/`math`/`sys`/`json`/`os`, and unguarded `json.loads(...)` calls.
- Enforces non-symlink `O_NOFOLLOW` JSON reading/writing, LF line endings (`b"\r" not in raw_bytes`), duplicate-key rejection, float/NaN/Inf rejection, integer digit cap (`<= 1024`), JSON depth cap (`<= 32`), host-path leak rejection, closed key allowlists, and exact raw-bytes and type-strict certificate parity against fresh exact-$\mathbb{Q}$ recomputation.

---

## 2. Certified Mathematical Results (`reciprocal_farkas_certificate.json`)

### 2.1 Reciprocal Diagonal Scaling ($D_+ D_- = I$) & Rational Bit Compression

For ill-conditioned $d \times d$ bidiagonal linear systems scaled by positive rational row factors $r_i = 2^{6(i+1)} / (3 \text{ or } 5)$ and column factors $c_j = (7 \text{ or } 3) / 2^{4(j+1)}$, applying $D_+^{\text{row}} D_-^{\text{row}} = I$ and $D_+^{\text{col}} D_-^{\text{col}} = I$ preserves primal feasibility ($A x \le b \iff A_{\text{sc}} x_{\text{sc}} \le b_{\text{sc}}$), objective ($c^\top x = c_{\text{sc}}^\top x_{\text{sc}}$), and exact recovered solution ($x_{\text{rec}} = D_-^{\text{col}} x_{\text{sc}} = x_{\text{direct}}$) while strictly reducing maximum rational bit-length (`abs(num).bit_length() + den.bit_length()`):

| Dimension $d$ | Raw Max Rat Bits | Scaled Max Rat Bits | Exact Objective $c^\top x$ | Recovered $x_{\text{rec}} = x_{\text{direct}}$ |
| :---: | :---: | :---: | :---: | :---: |
| `2` | `27` | `5` | `5/2` | `true` |
| `4` | `47` | `6` | `15` | `true` |
| `8` | `87` | `9` | `102` | `true` |
| `12` | `127` | `10` | `325` | `true` |
| `16` | `167` | `10` | `748` | `true` |

### 2.2 Constructive Carathéodory Conic Pivot Reduction ($|\operatorname{supp}(y')| \le \operatorname{rank}(A) + 1$)

On $(d + 4) \times d$ infeasible systems ($A x \le b$ with dense Farkas ray $y_{\text{dense}} \in \mathbb{Q}_{\ge 0}^{d+4}$), exact-$\mathbb{Q}$ RREF nullspace pivoting over $[A_{\text{supp}}^\top; b_{\text{supp}}^\top]$ eliminates positive excess coordinates ($y' = y - \theta z$) in `3` exact pivot steps (`theta = 1, 1, 2`) while preserving $y' \ge 0$, $A^\top y' = 0$, $b^\top y' < 0$, Bareiss-checked matrix rank, and reciprocal diagonal scaling invariance:

| Dimension $d$ | Rows $m$ | $\operatorname{rank}(A)$ | Dense Support | Pruned Support | Pivot Steps | Exact $b^\top y'$ | Scaling Invariant |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `2` | `6` | `2` | `6` | `3` ($\le 3$) | `3` | `-10` | `true` |
| `4` | `8` | `4` | `8` | `5` ($\le 5$) | `3` | `-12` | `true` |
| `8` | `12` | `8` | `12` | `9` ($\le 9$) | `3` | `-16` | `true` |
| `12` | `16` | `12` | `16` | `13` ($\le 13$) | `3` | `-20` | `true` |
| `16` | `20` | `16` | `20` | `17` ($\le 17$) | `3` | `-24` | `true` |

### 2.3 32-State Coupled 2-Resource Peeling & $8 \times 5$ 1-Cochain Farkas Pruning

- **32-State Coupled 2-Resource Peeling (`states = 32`, `edges = 89`):** Ordered 1-cochain gauge peeling across $\pi_x$ (`8` quotient states, `14` quotient edges, $\sum h = 16$), $\pi_y$ (`8` quotient states, `17` quotient edges, $\sum h = 12$), and $\pi_{\text{imbalance}}$ (`4` quotient states, `8` quotient edges, $\sum h = 2$) preserves non-negative reduced costs at every step and attains $\sum_s H(s) = \sum_s d^*(s) = 124$ (`duality_gap = "0"`, `exact_pointwise_match = true`).
- **$8 \times 5$ 1-Cochain Farkas Pruning (`m = 8`, `n = 5`, `rank_a = 3`):** Automated exact-$\mathbb{Q}$ RREF Carathéodory pruning yields support `3 <= 4`, and explicit 2-step conic nullspace reduction along $z_1, z_2$ compresses support `6 -> 5 -> 2 <= 4` (`theta = 1, 1`), yielding $y' = (0, 0, 2, 2, 0, 0, 0, 0)$ with $b^\top y' = -4 < 0$ and verified $D_+ D_- = I$ scaling invariance.

### 2.4 Frank–Tardos Degree-Quarantine Boundary ($D = (d+1)^6$)

| $d$ | $D = (d+1)^6$ | Compression Exponent $M = D + 1$ | Exceeds 64-Bit Word Modulus ($2^M > 2^{64}$) | Status |
| :---: | :---: | :---: | :---: | :---: |
| `1` | `64` | `65` | `true` | `QUARANTINED_PURE_RATIONAL_RAM_ONLY` |
| `2` | `729` | `730` | `true` | `QUARANTINED_PURE_RATIONAL_RAM_ONLY` |
| `3` | `4096` | `4097` | `true` | `QUARANTINED_PURE_RATIONAL_RAM_ONLY` |
| `4` | `15625` | `15626` | `true` | `QUARANTINED_PURE_RATIONAL_RAM_ONLY` |

### 2.5 Spherical Gegenbauer Delsarte LP Dual Certificates

- **Cross-Polytope PSD Optimality (`d in {4, 8}`):** The $2d$ unit coordinate vectors $\{\pm e_i\}$ satisfy $P_1$ sum $= 0$ and cleared $P_2$ sum $\sum_{i,j}(d \langle x_i, x_j\rangle^2 - 1) = 0$ tightly, witnessing $N \le 2d$ (`8` and `16`).
- **$E_8$ Kissing Bound on $S^7$ (`degree = 6`):** Non-negative weights $w = (3/320, 3/40, 15/64, 39/80, 399/640, 9/16, 33/128)$ yield $F(t) = (1+t)(t+1/2)^2 t^2 (t-1/2) \le 0$ for $t \in [-1, 1/2]$ and $F(1)/c_0 = 240$.
- **$S^3$ Angular Cap Exclusion (`degree = 12`, `s = 17/21`):** Non-negative weights (`c_0 = 31/12288`) yield $F(t) = (1+t)(t^2 + t/2 - 1/4)^2 (t+1/2)^2 t^2 (t-1/2)^2 (t - 17/21) \le 0$ on $[-1, 17/21]$, exact golden-ratio cap cover $(1 + \sqrt{5})/4 < 17/21$ via $(4 \cdot 17 - 21)^2 = 2209 > 2205 = 5 \cdot 21^2$, and $F(1)/c_0 = 28800/217$, proving $N \le \lfloor 28800/217 \rfloor = 132 < 720$.

---

## 3. Adversarial Refusal Suite (`tests/test_reciprocal_scaling_sparse_farkas.py`)

`tests/test_reciprocal_scaling_sparse_farkas.py` (`6` comprehensive test methods) runs under `-I -B`, `-I -O -B`, and `-I -B -W error` as well as root `unittest discover -s tests`, verifying:
- Exact CLI `--check --require-pinned` and `--json` certificate parity plus pure-$\mathbb{Z}/\mathbb{Q}$ AST checks on both verifier and test suite;
- Pure-$\mathbb{Z}/\mathbb{Q}$ bounds, strict JSON float/`NaN`/duplicate/digit-limit/depth-limit/path-leak refusal, and `O_NOFOLLOW` symlink/CRLF/FIFO/oversized read-write refusal;
- `26` AST impurity controls against `verify_ast_purity`;
- Reciprocal scaling invariance (`x_orig` and `y_farkas`), Carathéodory support bounds, negative reduced costs, negative cycles, nullspace checks, and Frank–Tardos bounds;
- Spherical Delsarte adversarial controls (negative weights, polynomial coefficient mismatch, overclaimed `E_8 > 240`, overclaimed `S^3 > 132`, violated golden-ratio cap `s = 3/4`, float injection);
- CLI `RC=2` fail-closed behavior on non-canonical JSON formatting, tampered payload with recomputed hashes (`CERT_CONTENT_DRIFT`), extra keys, missing files, symlinks, and CRLF certificates.
