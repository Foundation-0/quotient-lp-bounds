# Exact equiangular lines, quantum frames and spherical designs

**Five certified equal-weight designs on the two-sphere use two fewer points each than the corresponding Womersley configurations.** The other main findings are sharp restrictions on sections of the 344-line Taylor frame and exact algebraic verification of 22 Weyl–Heisenberg fiducials. All proof arithmetic is integral or rational, including rational enclosures and finite-field reductions.

**N1** means a strict construction improvement against the named public table. Neither worldwide priority nor minimality is established. **N0** denotes an exact reproduction, including locally weaker bounds. **OBSTRUCTION** records an exclusion or a proved limitation for the specified setting. Public comparisons were checked on 29 December 2026.

## Spherical designs

| Tag | Strength on S² | [Gräf](https://www-user.tu-chemnitz.de/~potts/workgroup/graef/quadrature/index.php.en) | [Womersley](https://web.maths.unsw.edu.au/~rsw/Sphere/EffSphDes/ss.html) | Certified points | Orbit size | Square system |
|---|---:|---:|---:|---:|---:|---:|
| N1 | 23 | 278 | 278 | **276** | 6 | 137 |
| N1 | 27 | 380 | 380 | **378** | 6 | 188 |
| N1 | 35 | 632 | 632 | **630** | 10 | 188 |
| N1 | 39 | 782 | 782 | **780** | 10 | 233 |
| N1 | 47 | unlisted | 1130 | **1128** | 6 | 563 |

Each size equals $t(t+1)/2$. Cyclic rotations and inversion reduce the equations to powers of height and surviving azimuthal moments. On a fixed coordinate slice, the verifier proves a contraction strictly inside a rational box. Disjoint absolute heights guarantee distinct nodes. The exact generators are the unique root in that box. For example, at strength 47 the radius is $10^{-46}$ and the inclusion ratio is at most $12366353/250000000000000000$. See `verify_spherical_tdesign_exact.py:103`, `:138`, `:165`, `:569`, `results/design_index.csv:12–18` and [the proof and box locations](designs_notes.md).

**N0** includes the other 12 of the 17 box certificates, 37 shell certificates and weighted and equal-weight strength-seven rules in every ambient dimension 3–48. The strength-four sizes on S³, S⁴ and S⁵ are 20, 29 and 27. Only the last is claimed tight here. See [Hardin–Sloane](https://neilsloane.com/doc/spher.pdf), `verify_spherical_tdesign_exact.py:211`, `:294`, `:396`, `:417`.

**OBSTRUCTION** excludes 28 points in four equal parallel layers on S⁴ at strength four. On S² at strength 43, the squared-height moments require at least 65 equal samples, excluding 43 full order-11 rotation and inversion orbits. Both unrestricted cardinality questions remain outside these proofs. See `verify_spherical_tdesign_exact.py:444`, `:606`.

## Real lines and tight frames

| Ambient dimension | Local lower | Local upper | [Reference table](https://mathworld.wolfram.com/EquiangularLines.html) |
|---|---:|---:|---:|
| 7–13 | 28 | 28 | 28 |
| 14 | 28 | 29 | 28 |
| 15 | 36 | 36 | 36 |
| 16 | 40 | 41 | 40 |
| 17 | 48 | 49 | 48 |
| 18 | 57 | 60 | 57 |
| 19 | 72 | 76 | 72 |
| 20 | 90 | 96 | 90 |
| 21 | 126 | 126 | 126 |
| 22 | 176 | 176 | 176 |
| 23–41 | 276 | 276 | 276 |
| 42 | 276 | 288 | 276–288 |
| 43 | 344 | 344 | 344 |

**N0.** The older intervals for dimensions 18–20 have been superseded by [Djaljapayan, Liao and Yu](https://arxiv.org/abs/2611.34855). This replay reaches all listed lower bounds. For the upper bounds it uses Delsarte kernels through degree 12, a restricted three-point SDP with exact rank-one dual blocks and rational LDL, the pillar argument at 1/3 and Neumann’s odd-reciprocal reduction. The four fixed-angle columns and the bound on the tail are at `results/lines_bounds.csv:1` and `verify_equiangular_exact.py:863–940`. No unrestricted improvement is claimed.

**N0.** There are 65 frame and section records, including 19 real and 37 complex harmonic ETF records. Each real Seidel matrix specifies $G=I+S/a$ with stored $a^2$. Complex Grams are encoded by cyclic difference sets. The checks prove the full Gram-square identity for tight frames and exact PSD rank for the other real systems. See `verify_equiangular_exact.py:35–256`, `results/etf_frames.json:1890` and the [Fickus–Mixon tables](https://arxiv.org/abs/1504.00253).

**OBSTRUCTION.** At cosine 1/5 the spectral replay excludes $(d,N)=(14,30),(16,42),(17,50),(18,61)$ by characteristic-polynomial restrictions, interlacing and projector identities. See `verify_equiangular_exact.py:709–860`.

**OBSTRUCTION.** Within the fixed 344-line Taylor frame at cosine 1/7, the exact maxima at ranks at most 39, 40, 41 and 42 are **152, 168, 200 and 248**. All four exhibited sections are saturated in their spans. The proof uses 222,764,965 binary weight tests, generalized support bounds and a separate signed-extension exclusion modulo 101. These results restrict one family. The unrestricted dimension-42 gap persists. See `verify_equiangular_exact.py:308`, `:445`, `:623`, `:672`, `results/lines_taylor.json:1195` and [the proof](lines_notes.md).

## SIC algebra and reconstruction

**N0.** The 22 rays in 20 dimensions pass all 7,133 nonidentity displacement tests and have certified order-three projective symmetries. The data for 12b and 48g have type $F_a$. The [fiducial archive](https://www.gerhardzauner.at/sicfiducials.html) and [field tables](https://arxiv.org/abs/1209.1813) supplied the main representatives above dimension three. The [larger catalogue](https://www.physics.usyd.edu.au/~sflammia/SIC/) lists exact solutions for 17 and 18, but its data archive timed out. Those dimensions are absent from this replay.

Let $K=\mathbb Q(\sqrt{(d+1)(d-3)})$ and $L=K(\langle\psi|D_p|\psi\rangle:p)$. The table gives the absolute degree of the working field $E$ and the relative degree and Galois group of the overlap field. Each factor $m$ denotes the cyclic group of order $m$. The first two bases are $\mathbb Q(\sqrt{-3})$ and $\mathbb Q$. All rows are N0.

| Representative | $[E:\mathbb Q]$ | $[L:K]$ | $\mathrm{Gal}(L/K)$ |
|---|---:|---:|---|
| 2 | 4 | 2 | 2 |
| 3 | 2 | 1 | 1 |
| 4a | 16 | 4 | 2 × 2 |
| 5a | 32 | 8 | 8 |
| 6a | 48 | 24 | 2 × 2 × 2 × 3 |
| 7a | 48 | 12 | 2 × 2 × 3 |
| 7-flat | 48 | 6 | 2 × 3 |
| 8a | 128 | 32 | 2 × 4 × 4 |
| 9a | 144 | 72 | 2 × 4 × 3 × 3 |
| 10a | 192 | 48 | 2 × 8 × 3 |
| 11c | 160 | 40 | 8 × 5 |
| 12b | 64 | 32 | 2 × 2 × 2 × 2 × 2 |
| 13a | 384 | 96 | 4 × 8 × 3 |
| 14a | 576 | 144 | 2 × 2 × 4 × 3 × 3 |
| 15d | 96 | 24 | 8 × 3 |
| 16a | 1024 | 256 | 2 × 8 × 16 |
| 19e | 72 | 18 | 2 × 9 |
| 19-flat | 72 | 18 | 2 × 9 |
| 24c | 384 | 192 | 2 × 2 × 4 × 4 × 3 |
| 28c | 576 | 144 | 2 × 2 × 2 × 2 × 3 × 3 |
| 35j | 288 | 72 | 2 × 4 × 3 × 3 |
| 48g | 512 | 128 | 2 × 8 × 8 |

The verifier proves irreducibility in a tower, a primitive minimal polynomial over the integers and all conjugate identities by split-prime lifting with explicit norm bounds. For each ray the JSON stores an exact reduced triple product. [The field and phase conventions](sic_notes.md) give a formula for every ordered triple. See `results/sic_catalogue.csv:1`, `verify_sic_mub_exact.py:89`, `:178`, `:194`, `:270`, `:333`, `:387`.

In dimensions 7 and 19 the additional almost-flat vectors were recovered by Newton refinement and integer relations. The replay uses 250-place rational iterates, exact LLL and direct polynomial quotient arithmetic. The respective coordinate generators have minimal polynomials $T^4+2T^2-7$ and $T^4+2T^2-19$. The reciprocal phase-unit polynomials give a concrete [Stark-unit connection](https://arxiv.org/abs/2112.05552). There is no reliance on a numerical tolerance or general existence proof. See `verify_sic_mub_exact.py:408–524` and `results/sic_flat_19.json:1`.

## Mutually unbiased bases

| Tag | Domain | Certified result |
|---|---|---|
| N0 and OBSTRUCTION | Real, $d=4,16,36$ | Exact maxima 3, 9, 3 |
| N0 and OBSTRUCTION | Real, $d=8,12,20,24,28,32,40,44,48$ | Exact maximum 2 in each dimension |
| OBSTRUCTION | Complex dimension six, ordinary Fourier pair | 48 common unbiased lines, 16 third bases, no vector unbiased to any resulting triple |
| OBSTRUCTION | Complex dimension six, unrestricted | The degree-four Laurent relaxation is feasible, with rank 685. A separate integer SOS excludes seven bases. Completion excludes six. |

The local proofs give **$3\le M(6)\le 5$** for unrestricted complex bases. The [2026 classification preprint](https://arxiv.org/abs/2611.06917) reports maximum three. Its global interval covering was not replayed. The two-parameter Fourier family passes the symbolic Hadamard identity. The local resultant calculation for quartet exclusion specializes to the ordinary Fourier pair. See [MUB derivations](mub_notes.md), `results/mub_real.csv:1`, `verify_mub_exact.py:151`, `:243`, `:279`, `:338`, `:518` and `:658`. The [character-moment approach](https://arxiv.org/abs/2611.19809) yields 271 positive pivots and a strict upper bound $-94869411976147/270$ on a nonnegative expression in `results/mub_bounds.json:1`.

## Replay and formalization

Run the following in the package directory. Replay is offline and CPU-only. Python uses its standard library. A local C++17 compiler accelerates the binary weight enumeration when available.

```sh
export CUDA_VISIBLE_DEVICES=""
python3 -I -B run_r4_all.py
sha256sum -c SHA256SUMS
```

| Negative checks | Rejected per mode | Suite |
|---|---:|---|
| Real lines and ETFs | 280 | `verify_equiangular_exact.py:971` |
| SICs and field table | 489 | `verify_sic_mub_exact.py:584` |
| MUBs | 341 | `verify_mub_exact.py:702` |
| Spherical designs | 187 | `verify_spherical_tdesign_exact.py:502` |
| **Total** | **1,297** | **3,891 rejections in three modes** |

The suites combine changed certificate bytes, altered mathematical witnesses and direct invalid-input tests. Digest checks protect supplied inputs, with separate arithmetic replay. The runner compares stdout under `-I -B`, `-I -O -B` and `-I -B -W error`, requires unchanged inputs and empty stderr, and scans all five scripts for bare assertions and inexact literals. See `run_r4_all.py:20–72` and `R4.txt:1–49`.

**Lean status: compiled and kernel-checked with Lean 4.37.1.** The pure-Init module uses integer representatives with common squared norm. It states a rational Welch inequality, proves projector independence and the dimension inequality in that representation, and treats the design criterion using finite harmonic expansions. The file contains no additional imports, proof placeholders or declared assumptions outside theorem hypotheses. `lake build` succeeds and `lake env leanchecker --fresh EquiangularFrames` returns RC=0. The module has 39 theorems with 0 `sorry`, 0 `admit`, 0 `axiom`, 0 `native_decide`, and 0 `unsafe`.

| Topic | Source |
|---|---|
| Trace Cauchy inequality and Welch | `EquiangularFrames.lean:136`, `:229`, `:277` |
| Projectors and Gerzon | `EquiangularFrames.lean:295`, `:377`, `:420` |
| Seidel equivalence and Weyl commutation | `EquiangularFrames.lean:451`, `:487` |
| Harmonic moments and finite examples | `EquiangularFrames.lean:516`, `:555–614` |
