# Certified Upper Bounds for Ternary Linear Codes via Mod-3 Farkas Certificates

Seven candidate improvements to upper bounds for ternary linear codes survived mathematical verification and a prior-art audit. All seven use explicit integer Farkas certificates strengthened by constraints on Hamming weights modulo three.

| Requirement | Result |
|---|---|
| Candidate improvements | 7 |
| Previously known auxiliary bound | 1 |
| Exact dual inequalities verified | 646 |
| Ordinary Delsarte LP inequalities independently verified | 1,581 |
| R4 execution (3 interpreter modes) | 3/3 PASS, byte-identical stdout |
| Negative corruption tests | 25/25 rejected |
| Lean compilation | PASS on Lean 4.37.1 (`lake build`) |
| Independent kernel re-check | PASS on Lean 4.37.1 (`leanchecker --fresh`) |
| `sorry` / custom axioms / `native_decide` / `unsafe` | 0 / 0 / 0 / 0 |

## 1. Candidate records

Write \(d_3(n,k)\) for the largest minimum distance of a ternary linear code of length \(n\) and dimension \(k\).

### N1 candidates (provisional)

| Parameters | Grassl | MinT | Certified upper bound | Improvement |
|---|---:|---:|---:|---:|
| \([192,8]_3\) | [120-124](https://www.codetables.de/BKLC/BKLC.php?q=3&n=192&k=8) | [120-124](http://mint.sbg.ac.at/query.php?i=c&de=1&b=3&s=192&n=8&d=&t=) | **123** | -1 |
| \([193,8]_3\) | [120-125](https://www.codetables.de/BKLC/BKLC.php?q=3&n=193&k=8) | [120-125](http://mint.sbg.ac.at/query.php?i=c&de=1&b=3&s=193&n=8&d=&t=) | **124** | -1 |
| \([232,8]_3\) | [147-151](https://www.codetables.de/BKLC/BKLC.php?q=3&n=232&k=8) | [147-151](http://mint.sbg.ac.at/query.php?i=c&de=1&b=3&s=232&n=8&d=&t=) | **150** | -1 |
| \([233,8]_3\) | [147-152](https://www.codetables.de/BKLC/BKLC.php?q=3&n=233&k=8) | [147-152](http://mint.sbg.ac.at/query.php?i=c&de=1&b=3&s=233&n=8&d=&t=) | **151** | -1 |
| \([241,8]_3\) | [154-157](https://www.codetables.de/BKLC/BKLC.php?q=3&n=241&k=8) | [153-157](http://mint.sbg.ac.at/query.php?i=c&de=1&b=3&s=241&n=8&d=&t=) | **156** | -1 |
| \([242,8]_3\) | [155-158](https://www.codetables.de/BKLC/BKLC.php?q=3&n=242&k=8) | [153-158](http://mint.sbg.ac.at/query.php?i=c&de=1&b=3&s=242&n=8&d=&t=) | **157** | -1 |
| \([241,9]_3\) | [153-155](https://www.codetables.de/BKLC/BKLC.php?q=3&n=241&k=9) | [153-156](http://mint.sbg.ac.at/query.php?i=c&de=1&b=3&s=241&n=9&d=&t=) | **154** | -1 |

These are genuine mathematical upper-bound deductions. The N1 designation is provisional with respect to publication priority: no earlier matching result was located in the audited sources, which include Grassl's code tables (codetables.de) and MinT, all retrieved 2026-12-29 UTC.

An unpublished result or an unindexed recent publication remains possible. None of the seven closes its entire lower-to-upper gap.

### N0 auxiliary result

The bound \(d_3(242,9)\le155\) is already present in VerifyHash's December 2026 release (release 449, root certificate 223, DOI 10.5281/zenodo.25441638). It is reproduced independently here because the proof for \(d_3(241,9)\) uses it.

## 2. Prior-art audit

The audit covered the sources available on 2026-12-29 UTC.

### Coding-theory sources

| Source | Audit finding |
|---|---|
| [Grassl's code tables](https://www.codetables.de/) | All seven target entries retain the upper bounds shown above. |
| [MinT](http://mint.sbg.ac.at/) | All seven proposed upper bounds improve its corresponding entries. |
| [Feulner's ternary tables](https://www.algorithm.uni-bayreuth.de/en/research/Coding_Theory/Bounds/q3.html) | Coverage ends at length 133. |
| [Maruta's Griesmer tables](https://mars39.lomo.jp/opu/griesmer.htm) | No matching exclusion located. |
| [VerifyHash release 447](https://doi.org/10.5281/zenodo.25441085) | No relevant ternary root of dimension at most nine. |
| [VerifyHash release 449](https://doi.org/10.5281/zenodo.25441638) | Ten relevant ternary roots of dimension at most nine, including the acknowledged auxiliary result. |
| [VerifyHash release 452](https://doi.org/10.5281/zenodo.25442280) | No relevant ternary root of dimension at most nine. |
| [VerifyHash MinT release 454](https://doi.org/10.5281/zenodo.25442377) | No relevant ternary root of dimension at most nine. |
| [RoaminS's 10,770 updates](https://github.com/RoaminS/bklc-grassl-bounds-lean4/blob/main/deliverable/bklc_updates_v1.csv) | No ternary entry of dimension at most nine. |

The exact relevant VerifyHash roots from release 449 were checked directly in its [machine-readable certificate database](https://raw.githubusercontent.com/verifyhash/coding-theory-records/main/releases/449-codetables-bklc-delsarte-lp-gf2-gf3-gf4-20261220-r367/roots.json).

Relevant earlier mathematical work includes:

- Yuri Yoshida and Tatsuya Maruta, [Ternary Linear Codes and Quadrics](https://doi.org/10.37236/98), Electronic Journal of Combinatorics 16, R9, 2009. This establishes precedent for analyzing ternary weight residue classes through quadratic geometry.

- T. Aaron Gulliver and Patric R. J. Östergård, [Improved Bounds for Ternary Linear Codes of Dimension 8 Using Tabu Search](https://doi.org/10.1023/A:1026513628412).

- Hao Chen and Conghui Xie, [A New Upper Bound for Linear Codes and Vanishing Partial Weight Distributions](https://doi.org/10.1109/TIT.2024.3449899), 2024.

- Liren Lin et al., [New Bounds for Linear Codes with Applications](https://arxiv.org/abs/2509.03337), 2025.

The audit also covered arXiv, Crossref, DataCite and public GitHub repositories. Direct Zenodo access was restricted for some queries, which is one reason to retain the candidate designation.

### Discarded novelty claims

Several initially promising results were independently derived and subsequently found in prior work.

| Candidate | Finding | Classification |
|---|---|---|
| \(A(25,10,7)\le31\) | [Krenzke's upper-bound database](https://github.com/ekrenzke/constant-weight-codes/blob/main/upper-bounds.tsv) | N0 |
| \(A(26,10,8)\le100\) | Same source | N0 |
| \(d_5(123,7)=93\) | [MinT LP certificate](http://mint.sbg.ac.at/i.php?i=c&id=60887) | N0 |
| \(d_4(254,7)=186\) | VerifyHash release 449, root 337 | N0 |
| \(d_4(255,7)=187\) | Same root by puncturing | N0 |
| \(z(20,31;2,2)=123\) | [Genesis Rhyoni](https://doi.org/10.5281/zenodo.25736295) | N0 |
| \(z(20,30;2,2)=121\) | Likely included in the [updated 1,139-entry coverage](https://doi.org/10.5281/zenodo.25739109) | Priority withheld |

The surviving research effort therefore concentrates on the ternary linear-code bounds.

## 3. Mathematical proof

### 3.1. The first three MacWilliams inequalities

Let \(C\) be a ternary linear code with parameters \([n,k,\ge d]_3\), and let

\[
M=3^k,\qquad
A_x=\#\{c\in C:\operatorname{wt}(c)=x\}.
\]

Then \(A_0=1\), \(A_x=0\) for \(0<x<d\), and

\[
\sum_{x=d}^n A_x=M-1.
\]

Define the ternary Krawtchouk polynomials by

\[
K_j(x)=
\sum_{i=0}^j(-1)^i2^{j-i}
\binom{x}{i}\binom{n-x}{j-i}.
\]

The MacWilliams identities imply

\[
\sum_{x=0}^n A_xK_j(x)\ge0.
\]

For an elementary justification, the character sum over \(C\) of a linear character is either zero or \(M\). Summing over all characters indexed by vectors of weight \(j\) gives precisely the left-hand side.

Use the integer-scaled basis

\[
\begin{aligned}
T(x)&=2n-3x=K_1(x),\\
H(x)&=T(x)(T(x)-1)-2n=2K_2(x),\\
J(x)&=(T(x)-2)H(x)-4(n-1)T(x)=6K_3(x).
\end{aligned}
\]

All three corresponding moments are nonnegative. The Python verifier independently checks each polynomial identity against the binomial definition.

### 3.2. The additional ternary constraints

Define

\[
Q(c)=c\cdot c=\sum_i c_i^2\pmod3.
\]

Over \(\mathbb F_3\), each nonzero element squares to one. Consequently,

\[
Q(c)\equiv\operatorname{wt}(c)\pmod3.
\]

For \(r=d\bmod3\), let

\[
N_r=\sum_{\substack{x\ge d\\x\equiv r\pmod3}}A_x,
\qquad
N_*=\sum_{\substack{x\ge d\\x\not\equiv0\pmod3}}A_x.
\]

#### Lemma 1. The line bound

If \(r\ne0\), then

\[
\boxed{N_r\le\frac{2M}{3}}.
\]

Proof. If no codeword has norm \(r\), the statement is immediate. Otherwise choose \(v\in C\) with \(Q(v)=r\) and partition \(C\) into cosets of \(\langle v\rangle\). On every coset,

\[
Q(x+tv)=Q(x)+2t(x\cdot v)+rt^2.
\]

The equation \(Q(x+tv)=r\) is a nonconstant quadratic equation in \(t\in\mathbb F_3\), with at most two solutions. There are \(M/3\) cosets, which proves the bound.

This lemma supplies the extra inequality used to exclude the three parameter sets

\[
[193,8,125]_3,\quad
[233,8,152]_3,\quad
[242,8,158]_3.
\]

#### Lemma 2. The three-dimensional bound

Suppose \(r\ne0\) and there is no ternary linear code with parameters

\[
[n+1,k,\ge d+1]_3.
\]

Then any hypothetical \([n,k,\ge d]_3\) code satisfies

\[
\boxed{N_r\le\frac{4M}{9}},
\qquad
\boxed{N_*\le\frac{7M}{9}}.
\]

Proof. Appending any linear functional \(\ell:C\to\mathbb F_3\) gives a length-\(n+1\) code of dimension \(k\). The assumed nonexistence forces every such functional to vanish on some weight-\(d\) codeword, since otherwise the extended code would have distance at least \(d+1\).

Choose a weight-\(d\) word \(v\). Applying the preceding observation to \(\ell(x)=x\cdot v\) produces a weight-\(d\) word \(w\) with

\[
v\cdot w=0,\qquad Q(v)=Q(w)=r.
\]

Because \(r\ne0\), these are independent. Next apply the observation to \(\ell(x)=x\cdot(v+w)\), obtaining a weight-\(d\) word \(u\) such that

\[
u\cdot v=\alpha,\qquad u\cdot w=-\alpha.
\]

Set

\[
z=u-r\alpha(v-w).
\]

Since \(r^{-1}=r\) in \(\mathbb F_3^\times\),

\[
z\cdot v=z\cdot w=0,
\qquad
Q(z)=r-2r\alpha^2.
\]

This last expression is either \(r\) or \(-r\), hence nonzero. Thus \(v,w,z\) form an orthogonal basis of a nondegenerate three-dimensional subspace \(U\).

Every coset of \(U\) admits a representative perpendicular to \(U\). The norms of its 27 elements consequently have the form

\[
s+r(i^2+j^2)+bh^2,\qquad i,j,h\in\mathbb F_3,
\]

where \(b\in\{r,-r\}\). The three residue counts are a permutation of

\[
(6,9,12).
\]

Direct enumeration gives these counts for both possible signs of \(b\) and every translation \(s\). Therefore at most 12 of the 27 elements have residue \(r\), and at most 21 have nonzero residue. Summing over \(M/27\) cosets proves the two inequalities.

The Python verifier additionally checks the unorthogonalized quadratic forms, including every possible linear term.

### 3.3. Dependency order

The stronger lemma uses the following independently certified exclusions.

| Target exclusion | Required longer-code exclusion |
|---|---|
| \([192,8,124]_3\) | \([193,8,125]_3\) |
| \([232,8,151]_3\) | \([233,8,152]_3\) |
| \([241,8,157]_3\) | \([242,8,158]_3\) |
| \([241,9,155]_3\) | \([242,9,156]_3\) |

There is no circular dependency.

## 4. Explicit Farkas certificates

Represent the hypothetical weight distribution by nonnegative variables \(A_d,\ldots,A_n\). Let \(B,D\) be the established upper bounds on \(N_r,N_*\), respectively. The system \(AX\le c\) has columns

\[
A_x=
\begin{pmatrix}
-1\\
-T(x)\\
-H(x)\\
-J(x)\\
\mathbf1_{x\equiv d\pmod3}\\
\mathbf1_{x\not\equiv0\pmod3}
\end{pmatrix},
\]

and right-hand side

\[
c=
\begin{pmatrix}
1-M\\
T(0)\\
H(0)\\
J(0)\\
B\\
D
\end{pmatrix}.
\]

The first inequality follows from the exact code size. The next three are the MacWilliams inequalities. The final two are residue restrictions. For each exclusion, the following vector

\[
y=(a,b,c_2,e,p,q)
\]

satisfies

\[
y\ge0,\qquad A^\top y\ge0,\qquad c^\top y<0.
\]

### Complete dual vectors

| \(n,k,d\) | \(B\) | \(D\) | \(y=(a,b,c_2,e,p,q)\) | \(c^\top y\) |
|---|---:|---:|---|---:|
| 193,8,125 | 4374 | 6561 | (13956,1746,60,1,5670,0) | **-561816** |
| 233,8,152 | 4374 | 6561 | (25134,2910,87,1,9234,0) | **-4426488** |
| 242,8,158 | 4374 | 6561 | (27594,3210,93,1,10260,0) | **-911736** |
| 242,9,156 | 19683 | 19683 | (7416,1446,48,1,0,0) | **-22085784** |
| 192,8,124 | 2916 | 5103 | (94920,12516,444,7,45792,5616) | **-361584** |
| 232,8,151 | 2916 | 5103 | (29640,2988,87,1,10152,8208) | **-4304016** |
| 241,8,157 | 2916 | 5103 | (31170,3042,87,1,10152,8208) | **-801900** |
| 241,9,155 | 8748 | 15309 | (9480,1440,42,1,5670,0) | **-15982920** |

For any putative feasible distribution \(X\),

\[
0\le X^\top A^\top y=y^\top AX\le y^\top c<0,
\]

a contradiction.

### Worked example, \([193,8,125]_3\)

The polynomial is

\[
f(x)=13956+1746T(x)+60H(x)+J(x).
\]

Equivalently,

\[
f(x)=27(126-x)(139-x)(140-x).
\]

In particular,

\[
f(0)=66202920,\qquad f(125)=5670,
\]

and \(f(x)\le0\) for every integer \(126\le x\le193\). The line bound gives at most 4374 codewords of weight congruent to 125 modulo three. Consequently,

\[
\begin{aligned}
13956\cdot6561
&\le\sum_{c\in C}f(\operatorname{wt}(c))\\
&\le66202920+5670\cdot4374\\
&=91003500.
\end{aligned}
\]

But \(13956\cdot6561=91565316\), giving the exact contradiction margin

\[
91565316-91003500=\boxed{561816}.
\]

## 5. Why the additional inequalities matter

I also constructed exact feasible solutions of the ordinary Delsarte LP for every one of the seven candidate exclusions. For each row in the following table, put \(A_0=1\), and assign the remaining mass \(M-1\) to weights \(d,w,w+1\) in the displayed ratio. All other entries are zero.

| \(n,k,d\) | \(w\) | Exact ratio at \(d,w,w+1\) |
|---|---:|---|
| 193,8,125 | 139 | 31831 : 3750 : 6950 |
| 233,8,152 | 169 | 76895 : 5130 : 12844 |
| 242,8,158 | 176 | 532180 : 88559 : 31284 |
| 192,8,124 | 138 | 418807 : 146506 : 19964 |
| 232,8,151 | 167 | 1090677 : 53907 : 252170 |
| 241,8,157 | 174 | 1791475 : 329700 : 154802 |
| 241,9,155 | 169 | 540124 : 39525 : 293384 |

Explicitly, if the ratio is \((u,v,z)\),

\[
(A_d,A_w,A_{w+1})
=\frac{M-1}{u+v+z}(u,v,z).
\]

Every one of the \(n+1\) Krawtchouk transform inequalities was checked for each witness using integer cross-multiplication. These feasible rational distributions establish that unrestricted Delsarte LP alone cannot obtain the seven exclusions at the prescribed code sizes. They are fractional LP witnesses and carry no claim of code existence.

## 6. Standalone Python verifier and R4 execution

The complete verifier is `verify_ternary_mod3_farkas.py` in this directory. It uses only the Python 3 standard library, with zero floating-point arithmetic, zero bare `assert` statements and no third-party dependencies.

It checks all 646 dual column inequalities and all 1,581 ordinary Delsarte LP inequalities, and it rejects 25 deliberate corruptions: negative dual multipliers, destruction of the strict right-hand-side contradiction, violation of a dual column inequality, and removal of a required longer-code exclusion.

The verifier was executed under three interpreter configurations:

```bash
PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES="" python3 -I -B verify_ternary_mod3_farkas.py
PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES="" python3 -I -O -B verify_ternary_mod3_farkas.py
PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES="" python3 -I -B -W error verify_ternary_mod3_farkas.py
```

All three returned exit code zero with empty stderr and byte-identical stdout of 222 bytes, with SHA-256 digest `44768cb038c57a18ed0a3a7ac6e04089c4acfdf727d247921fe9930752043acb`. The stdout is saved in `R4.txt`:

```text
193 8 125 69 -561816
233 8 152 82 -4426488
242 8 158 85 -911736
242 9 156 87 -22085784
192 8 124 69 -361584
232 8 151 82 -4304016
241 8 157 85 -801900
241 9 155 87 -15982920
8 duals, 7 ordinary LP witnesses, 25 rejections
```

## 7. Pure-`Init` Lean certificate module

Formalization scope: the module `lean/TernaryMod3Farkas.lean` proves infeasibility of each specified weight spectrum from its exact moment and residue inequalities, and kernel-checks the finite quadratic residue counts. The derivation of those spectrum conditions from abstract ternary linear codes is the mathematical proof in section 3. The module imports `Init` only, with no Mathlib dependency.

Compilation and kernel check on Lean 4.37.1: the module compiled with `lake build` under the standalone `leanprover/lean4:v4.37.1` toolchain and passed an independent fresh kernel re-check with `lake env leanchecker --fresh TernaryMod3Farkas`. Both commands ran under the host resource guard (lean pool, minimum 10 GiB available memory, 900 s timeout) and exited zero.

An earlier in-memory kernel run on Lean 4.33.0 also passed; the 4.37.1 executable build is the receipt recorded here. No source changes were needed between the two versions.

Axiom audit on Lean 4.37.1, produced by `lean/VerifyAxioms.lean` with `#print axioms`:

| Theorem | Axiom dependencies |
|---|---|
| `Ternary.residues` | none |
| `Ternary.n193k8` | `propext`, `Classical.choice`, `Quot.sound` |
| `Ternary.n233k8` | `propext`, `Classical.choice`, `Quot.sound` |
| `Ternary.n242k8` | `propext`, `Classical.choice`, `Quot.sound` |
| `Ternary.n242k9` | `propext`, `Classical.choice`, `Quot.sound` |
| `Ternary.n192k8` | `propext`, `Classical.choice`, `Quot.sound` |
| `Ternary.n232k8` | `propext`, `Classical.choice`, `Quot.sound` |
| `Ternary.n241k8` | `propext`, `Classical.choice`, `Quot.sound` |
| `Ternary.n241k9` | `propext`, `Classical.choice`, `Quot.sound` |

All dependencies are standard Lean axioms. `Classical.choice` enters through the `omega` tactic used in the two generic lemmas, `bound` and `exclude`; the finite computations decided by `decide +kernel` add no axioms. There are zero `sorry`, zero custom axioms, zero `native_decide` and zero `unsafe` declarations.

| Formal verification requirement | Result |
|---|---|
| Imports | `Init` only |
| Mathlib | None |
| `sorry` | 0 |
| Custom axioms | 0 |
| `native_decide` | 0 |
| `unsafe` | 0 |
| Compiler | Lean 4.37.1 |
| `lake build` | PASS |
| `leanchecker --fresh` | PASS |

## 8. Final assessment

The strongest outcome of this study is the following collection of seven candidate record upper bounds.

\[
\boxed{\begin{aligned}
d_3(192,8)&\le123,\\
d_3(193,8)&\le124,\\
d_3(232,8)&\le150,\\
d_3(233,8)&\le151,\\
d_3(241,8)&\le156,\\
d_3(242,8)&\le157,\\
d_3(241,9)&\le154.
\end{aligned}}
\]

Mathematical verification: all eight required dual certificates pass exhaustive integer verification, and the fractional primal witnesses independently demonstrate the need for restrictions beyond ordinary Delsarte LP.

Novelty: seven N1 candidates relative to the audited tables and publications, retrieved 2026-12-29 UTC. Absolute priority remains unconfirmed.

Formal verification: the pure-`Init` spectrum certificate module compiled on Lean 4.37.1 and passed `leanchecker --fresh`. A complete formal derivation from the definition of a ternary linear code remains outstanding.

No previously identified record has been counted among the seven candidate improvements.
