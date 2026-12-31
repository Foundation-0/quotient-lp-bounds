# Exact MUB audit

All code references below refer to `verify_mub_exact.py`. Rows of each stored real basis, columns of each stored Hadamard family member and individual stored complex candidates are divided by $\sqrt d$. Adjoin the identity basis. MUB means mutually unbiased orthonormal bases.

| Status | Certified statement | Evidence |
|---|---|---|
| N0 and OBSTRUCTION | Exact real maxima for every multiple of four through 48. The maxima at 4, 16 and 36 are 3, 9 and 3, respectively. Every other row has maximum 2. | `verify_mub_exact.py:74`, `verify_mub_exact.py:151`, `results/mub_real.csv:1` |
| N0 and OBSTRUCTION | For the standard and Fourier pair in dimension six, 48 common unbiased lines give 16 choices of third basis. None admits one more unbiased vector. | `verify_mub_exact.py:243`, `verify_mub_exact.py:293`, `results/mub_fourier.json:1` |
| OBSTRUCTION | The degree-four Laurent relaxation of four arbitrary complex bases in dimension six is feasible. Its moment matrix has size 23,545 and rank 685. | `verify_mub_exact.py:338`, `results/mub_relaxation.json:1` |
| OBSTRUCTION | The unrestricted complex maximum in dimension six is at most five by an integer SOS excluding seven, followed by completion. | `verify_mub_exact.py:518`, `verify_mub_exact.py:658`, `results/mub_sos.json:1`, `results/mub_bounds.json:1` |

The [November 2026 interval classification](https://arxiv.org/abs/2611.06917) reports the stronger unrestricted maximum of three. Its global covering argument has **not** been replayed here. [Jaming et al.](https://arxiv.org/abs/0902.0882) cover the full two-phase Fourier family. Our exact quartet exclusion specializes to the ordinary Fourier pair. These distinctions matter when interpreting the local bounds. No N1 claim is made.

## Real polynomial system and sharpness

Fix one basis to the identity. Each other basis is represented by a square matrix $H$ with $h_{ij}^2=1$ and $HH^T=dI$. For each pair of different matrices require $(HK^T)_{ij}^2=d$. This exact system is necessary and sufficient. Two such matrices require a square dimension. Three require sign vectors $x,y,z$ with all three pairwise dots equal to $\pm\sqrt d$. Then $(x+y)\cdot(x+z)$ is divisible by four, impossible when $\sqrt d\equiv2\pmod4$. Finally each basis gives centered projectors $vv^T-I/d$ with Gram $I-J/d$, of rank $d-1$. Different bases give orthogonal spaces, so $m(d-1)\le d(d+1)/2-1$. See [Boykin et al.](https://arxiv.org/abs/quant-ph/0502024).

The lower bounds use Paley and Walsh signs, a clique of quadratic forms with pairwise bent differences, and a realification of [Best and Kharaghani, Table 2 and Theorem 14](https://arxiv.org/pdf/1209.4315) in dimension 36. The final dot products are all checked as integers. The proof needs no classification of Hadamard matrices.

## Complex quartet and a relaxation barrier

Use three phase matrices after fixing the identity. A negative index in `results/mub_relaxation.json` denotes conjugation. Every entry satisfies $z\bar z=1$. The 45 orthogonality sums and their conjugates, plus 108 cross sums $|\langle u,v\rangle|^2-6$ after cancelling diagonal terms, give the full system. Laurent coordinates are equivalent to real and imaginary parts with $x^2+y^2=1$. In the degree-four relaxation take moments through degree four, require positivity on squared moduli through test degree two and impose equality constraints multiplied by monomials up to the remaining degree.

For a feasible functional, draw three independent random diagonal phase matrices times the ordinary Fourier matrix. Each column-orthogonality equation vanishes pointwise. The quartics need only vanish in expectation, which follows because each off-diagonal term contains an uncancelled independent row phase. Each monomial becomes a twelfth root times a character in 18 independent phases. Distinct characters are orthogonal. Equal characters give rank-one positive Gram blocks, enumerated exactly in `verify_mub_exact.py:338`. This relaxation cannot decide the quartet question. Compare [the vector-coordinate SOS barrier](https://arxiv.org/abs/2606.13903).

## Fourier specialization and completeness of the enumeration

Write $w=\exp(2\pi i/12)$ and $\omega=w^4$. The two-parameter family has entries $(-1)^{rs}\omega^{kl}p_l^r$ for $(r,k),(s,l)\in\mathbb Z_2\times\mathbb Z_3$, with $p=(1,a,b)$ unimodular. The verifier checks its Gram coefficientwise in $a,b$ at `verify_mub_exact.py:279`. Set $a=b=1$ below. The Fourier counts have a [known algebraic baseline](https://doi.org/10.22331/q-2026-04-01-2051).

Write a common unbiased vector in two rows $A,B$ of three phases each. Set $c=(A+B)/2$ and $e=(A-B)/2$. Each Fourier transform of length three has constant squared modulus $3/2$ in unnormalized coordinates, so each row $v=c,e$ satisfies
$$\sum |v_j|^2=3/2,\qquad\sum \bar v_jv_{j+1}=0.$$
All indices are cyclic. Each $|c_j|^2+|e_j|^2=1$ and $\Re(\bar c_j e_j)=0$. If any entry of either row vanished, the autocorrelation would force another zero, contradicting the squared norm. Thus $e_j=i t_j c_j$ with real nonzero $t_j$.

* Constant $t$ implies $t=\pm1$ by equality of norms. Then $B=\pm i A$. The successive phase ratios of $A$ sum to zero and have product one, so are the three cube roots of unity in some order. Up to phase this gives $A_j=\omega^{u j+v j^2}$ with $u\in\mathbb Z_3$ and $v=1,2$.
* Otherwise the two real coefficient rows $(1,1,1)$ and $(t_jt_{j+1})_j$ are independent. The three values $\bar c_jc_{j+1}$ therefore lie on one line through the complex origin, since their real and imaginary parts lie in the same one-dimensional real kernel. Their product is positive, making the common argument a multiple of $\pi/3$ modulo $\pi$. Remove a common cube-root modulation $\omega^{u j}$ and an overall phase. Now $c$ is real and $e=iE$ for real $E$. Hence $B=\bar A$. The norm and autocorrelation equations give $(\sum c_j)^2=(\sum E_j)^2=3/2$. Put $U=\sum A_j=\sqrt3\rho$ with $\rho^2=\pm i$. Also $\Re\sum A_j^2=0$. Since $\sum A_j^2=U^2-2(\prod A_j)\bar U$, it follows that $(\prod A_j)\bar\rho=\pm i$. Consequently $P=\prod(A_j/\rho)=\pm1$.

In the second case the roots $A_j/\rho$ have sum $h=\sqrt3$, elementary symmetric sum $Ph$ and product $P$. The resultant in $P$ of $P^2-1$ and $X^3-hX^2+P(hX-1)$ equals
$$(X^3-hX^2)^2-(hX-1)^2=\prod_{p=\pm1}(X-p)(X^2-(h-p)X+1).$$
The $p=-1$ cubic needs a unit root with $X+1/X=h+1>2$, impossible. Thus the triple is a permutation of $1,z,z^{-1}$ with $z+z^{-1}=h-1$. After dividing both rows by $\rho$ the second row is $\pm i$ times the conjugate of the first, before restoring the common modulation. This gives 36 cases besides the 12 constant cases.

Arithmetic uses $w^4-w^2+1=0$ and $z^2-(w+w^{-1}-1)z+1=0$. The latter discriminant is $-2\sqrt3$. A square in $\mathbb Q(\sqrt3,i)$ lying in its real subfield is a square or negative square there, whereas the discriminant changes sign between real embeddings. The resulting field has degree eight. Exact Gram enumeration checks all 1,128 pairs. There are 144 unbiased edges. No orthogonal six-clique has a common unbiased neighbor.

## Integer SOS for seven bases

This proof uses the character-moment approach of [Yang et al., §§2–5](https://arxiv.org/abs/2611.19809). The distributed integer matrices were found by a separate numerical search for dual forms, then rounded and tested exactly. Only their integer entries enter verification. The eight auxiliary equations here have total order at most six. This order refers **only to the auxiliary shifts**. Gram products and single-matrix reductions can involve higher orders. We use neither a Fourier-vanishing assumption nor formal seven-row equations.

1. Fix a uniformly random reference among seven hypothetical MUBs. Randomly order its rows and label the remaining six transition matrices $H_s$, scaled to phase entries. Write $g_s(a)$ for the average of $u^a=\prod u_j^{a_j}$ over columns $u$ of $H_s$. All charges sum to zero. Order is the sum of positive exponents. The moments $M$ are real parts of expected products of these averages with specified label equalities. All are bounded in modulus by one. Orthogonal rows kill order one. For order two, $\sum_s g_s(a)=0$. Indeed, the seven centered projector subspaces of dimension five fill the 35-dimensional traceless Hermitian space. Thus the seven diagonal projections sum to $X\mapsto X+\operatorname{Tr}(X)I$. Evaluate on matrix units with disjoint positive and negative index multisets to obtain the vanishing. This implies the unused-label substitution at `verify_mub_exact.py:494`.
2. For one label, separate coincidences of independently sampled columns. Three columns have weights $20/36$ for all distinct, $5/36$ per specified pair only, $1/36$ for all equal. For distinct indices the exponent matrix may be transposed by exchanging reference and other basis and conjugating. A degree-one row summed over all six indices gives zero by orthogonality. Subtract occupied indices and divide by the number of remaining choices. Columns work the same way. This justifies `verify_mub_exact.py:421` through `verify_mub_exact.py:477`.
3. For the first five equations at `verify_mub_exact.py:518`, multiply the column monomial by $\sum_j u_i\bar v_i\bar u_jv_j=6\mathbf1_{u=v}$ for independent columns in the same matrix, where equality means the same index. Averaging identifies the two columns and merges their charges on the right. For the last three, different matrices give $\sum_{i\ne j}u_i\bar v_i\bar u_jv_j=0$. Rational elimination supplies eight pivots.
4. For a random column $z$ of $H_0$, use tests $g_0(a)z^{-a}$ and $(\sum_{s=1}^5g_s(a)/5)z^{-a}$. Five times the real expected Gram entry has weights 1 and 4 for equal and different nonzero labels when both factors use the second type, and weight 5 otherwise. The code takes signed permutations and charge reversals of these tests. For each block the integer lower triangle defines a positive definite matrix $Z$, verified by fraction-free elimination of all 271 pivots. Row-permutation invariance allows grouping equal orbits in the left factor because the right factor is symmetrized over the same rows.
5. Expanding the 18 forms $5\Re\mathbb E(Y^*ZY)$ and applying the substitutions yields constant $-10553936998963/30$ and 2,291 residual coefficients of total absolute value $11602101452/27$. Therefore the sum of nonnegative forms is at most $-94869411976147/270$, a contradiction.

**Completion from six to seven.** For $d$ complex MUBs let $K$ be the orthogonal complement of their traceless diagonal spaces in the Hermitian matrices. It has dimension $d$ and contains $I$. For a Hilbert–Schmidt orthonormal basis $A_i$ of $K$, $\sum_i A_i X A_i$ equals the projection onto $K$. To see this, the full Hermitian orthonormal sum is $\operatorname{Tr}(X)I$ by matrix units, and each traceless diagonal basis contributes $D_s(X)-X/d$ for diagonal projection $D_s$. Subtraction gives the stated projection. At $X=I$ this gives $\sum A_i^2=I$. For $X\in K$,
$$\sum_i\|[A_i,X]\|_{HS}^2=2\operatorname{Tr}(X^2)-2\operatorname{Tr}(X\sum A_i X A_i)=0.$$
Simultaneous diagonalization identifies $K$ with the whole diagonal algebra in another basis, unbiased to the original $d$. Thus excluding seven also excludes six.

## Replay and tampering

`python3 -I -B verify_mub_exact.py --mutations` replays all checks. The 341 rejected tests at `verify_mub_exact.py:702` comprise 12 sign flips, three duplicated bases, 48 altered phase vectors, 271 negative diagonal entries, one empty SOS, one altered input file and five altered output files. `--generate` rewrites the derived tables from the distributed integer SOS witness. The witness is pinned separately from its mathematical checks.
