# Proofs of the Grassmann certificates

Write \([i]=(q^i-1)/(q-1)\) and \({i\brack j}_q\) for a Gaussian coefficient. A point and a line have vector dimensions 1 and 2. Put \(h=\min(k,n-k)\), \(e=d/2\). Orthogonal complementation preserves distance, so we work with \(h\)-spaces. If \(h<e\) only a singleton is possible. Otherwise set \(t=h-e+1\).

## Delsarte dual and anticode

The distance index is \(i=h-\dim(U\cap V)\). In the Grassmann graph use
\[
 b_i=q^{2i+1}[h-i][n-h-i],\qquad c_i=[i]^2,\qquad
 \theta_j=q^{j+1}[h-j][n-h-j]-[j].
\]
The normalized zonal polynomials have \(Z_j(0)=1\) and
\[
 b_i Z_j(i+1)=(\theta_j-b_0+b_i+c_i)Z_j(i)-c_i Z_j(i-1).
\]
Here the last equation has zero left side. These are the Grassmann scheme parameters. One obtains the recurrence by applying adjacency to the distance shells of a fixed space. Equivalently the kernels \(Z_j\) are the orthogonal spectral projectors scaled to diagonal 1. Indeed the recurrence gives an eigenmatrix for each distinct eigenvalue. As distance matrices are polynomials in adjacency by the same shell recurrence, each such matrix acts by a scalar on its eigenspace, and its positive trace makes the scalar positive.

The verifier checks the recurrence including its endpoint and evaluates \(F=\sum_j w_j Z_j\) from the rational strings in each row. Nonnegative weights, \(w_0=1\), and \(F(i)\le0\) for \(i\ge e\) imply \(M^2\le\sum_{U,V\in C}F(i(U,V))\le M F(0)\). The computed value is exactly \({n\brack t}_q/{h\brack t}_q\). The same ratio follows by packing the \(t\)-spaces once each. The generator constructs coefficients by orthogonalizing \({h-i\brack j}_q\) with the valencies as weights. The verifier uses only the graph recurrence. See [Kurz, §4.2](https://arxiv.org/pdf/2112.11766v4) for the LP and anticode comparison.

## Sections and divisible length

To prove an upper bound \(U\), exclude exactly \(M=U+1\). Any larger code can be trimmed. Each point is in at most \(A\) words, where \(A=1\) if \(e=h\). Otherwise quotient by that point and use the previously certified row \((q,n-1,d,h-1)\). Define
\[
 r_x=A-\#\{W\in C:x\subset W\},\quad D=\sum_x r_x=A[n]-M[h].
\]
A negative \(D\) is impossible. For every hyperplane the deficit mass \(H\) inside it satisfies \(H\equiv D\pmod {q^{h-1}}\). The full geometry loses \(q^{n-1}\) points and each word loses zero or \(q^{h-1}\).

The length certificates give the signed coefficients of \(D=\sum_{i=0}^{h-1}a_i q^i[h-i]\), with \(0\le a_i<q\) except for the last, negative coefficient. This is the [Kiermaier–Kurz test, Theorems 1 and 5](https://arxiv.org/pdf/1707.00650v4). The verifier also proves every such exclusion by recursion. For a positive \(q^j\)-divisible mass \(D\), some hyperplane has \(H<D/q\), by averaging. The restriction is \(q^{j-1}\)-divisible for \(j\ge1\). For a codimension-two space of mass \(I\), the \(q+1\) hyperplanes through it have total mass \(D+qI\), so \(I\equiv D\equiv H\pmod {q^{j-1}}\). Recursion checks every nonnegative \(H<D/q\) congruent to \(D\) modulo \(q^j\). Reaching mass zero or exponent zero is inconclusive. Only an empty tree of possibilities proves exclusion.

## Conditional variance

This argument builds on [KΛRMA Research's binary point-deficit method](https://raw.githubusercontent.com/karma012382/binary-subspace-codes-lean4-v1/v1.0.2/MANUSCRIPT.pdf). Use a random linear form over the actual field, including when \(q=4\). Fix a representative of a point \(x\) of positive deficit \(r\) and condition the form to take value 1 there. For any other point the probability of zero is \(1/q\). Two distinct other points have independent zero events if they are not collinear with \(x\), since their representatives together with that of \(x\) are linearly independent. On a line through \(x\) their zero events are mutually exclusive.

Let \(H\) count the deficit mass in the kernel. Put \(T=q^h\). Then \(Z=qH-D+r\) has mean zero and lies in \((q-1)D+r+T\mathbb Z\). For any representative \(u\) of this residue the product \((Z-u)(Z-u+T)\) is nonnegative. Thus
\[
 \operatorname{Var}(Z)\ge u(T-u).
\]
For partial spreads the deficits are indicators of uncovered points. If \(D>0\) take \(r=1\). The upper bound on the variance is \((q-1)(D-1)\), by dropping nonpositive covariances. This is the test recorded as `holes`.

For the `lines` rows we have \(e=h-1\) and \(A([h]-1)=[n]-1\). Put \(L=[h-1]\), \(V=[h]\). Each line is in at most one word. Through \(x\) there are exactly \(Lr\) uncovered lines since a word through it covers \(L\) lines. All points on uncovered lines have positive deficit. Choose \(x\) of maximum deficit \(m\). Remove its full mass and one copy of each other point on each of its uncovered lines. The remaining mass is \(R=D-mV\), so \(1\le m\le\lfloor D/V\rfloor\). Exactly one removed point on each such line lies in the kernel. Thus the new kernel mass \(H'=H-mL\) satisfies \(qH'-R=Z\). Its variance after scaling by \(q\) is at most \((q-1)mR\), since residual multiplicities are at most \(m\) and all off-diagonal covariances are nonpositive. A positive difference
\[
 u(T-u)-(q-1)mR,\qquad u=((q-1)D+m)\bmod T
\]
excludes that maximum.

## Cubic inequality on uncovered lines

Let \(Q=\sum_x r_x^2\), \(a=((q-1)D)\bmod T\), \(b=T-2a\), and \(c=a(T-a)\). Condition in turn on every point \(x\) of positive deficit. With \(r=r_x\), take \(u=a+r\) in the lattice inequality. This is legitimate even if \(u\ge T\). The covariance calculation gives
\[
 c+br-r^2 \le (q-1)(Q-r^2)-
 \sum_{y,z} r_y r_z ,
\]
where the sum is over ordered pairs of distinct points other than \(x\) collinear with it. Multiply by \(r_x\) and sum. Retain only uncovered lines in the nonnegative triple sum, and use \(\sum r_x^3\ge Q\). Writing \(B=(q-1)D-b-(q-2)\), we get
\[
 \sum_{\ell\ \mathrm{uncovered}} P_\ell\le BQ-cD,
 \qquad P_\ell=\sum_{x,y,z\ \mathrm{distinct\ on}\ \ell} r_xr_yr_z
\]
with ordered triples. There are \(LD/(q+1)\) uncovered lines. Their line sums \(S_\ell=\sum_{x\in\ell}r_x\) add to \(LQ\), since \(x\) is on \(Lr_x\) of them. Consequently
\[
 \sum_{\ell\ \mathrm{uncovered}}\big(LP_\ell-BS_\ell+(q+1)c\big)\le0.
\]
There is at least one such line when \(D>0\). On each line the expression in parentheses is affine in each of its \(q+1\) arguments separately on \([1,m]^{q+1}\). Its minimum occurs at a corner, as one can move each coordinate to a minimizing endpoint in turn. A strictly positive minimum refutes \(m\). The generator counts triples by the number of entries equal to \(m\). The verifier tries all labelled corners, using \(P=S^3-3S\sum r_x^2+2\sum r_x^3\).

For the new cases \(n=10,d=6,h=4\) the following table lists every possible maximum. Gaps are minima within each indicated test. A gap in either column must be strictly positive.

| q | excluded M | A | D | variance cases | min gap | cubic cases | min gap |
|---:|---:|---:|---:|:---|---:|:---|---:|
| 3 | 558732 | 757 | 388 | 1–2, 8–9 | 336 | 3–7 | 228 |
| 4 | 17110260 | 4161 | 1425 | 1–4, 14–16 | 339 | 5–13 | 4872 |
| 5 | 246503729 | 15751 | 4182 | 1–5, 23–26 | 546 | 6–22 | 3864 |

## Restricted LMRD column

Assume \(n\ge2k\) and the code contains all \(q^{s t}\) graphs in a maximum lift with \(s=n-k\), over a fixed complement to the vertical \(s\)-space. They cover every \(t\)-space disjoint from the vertical space exactly once. Each projects onto a \(t\)-space in the base with one of \(q^{s t}\) possible maps, and distinct graphs cannot agree on a \(t\)-space. Every additional word therefore meets the vertical space in dimension at least \(e\). See also Kurz, Theorem 4.24 and Corollary 4.25.

* If \(e=k\), extras form a partial spread inside the vertical space. Count points.
* If \(e=k-1\), choose one vertical \((k-1)\)-space in each extra. These must intersect pairwise in dimension at most one. For \(k=3\) count all lines. For \(k=4\) bound their number by the verified upper bound on \(A_q(s,4;3)\), applying duality for \(s=5\) and using 1 for \(s=4\).
* For \(e=2,k=4\), count 3-spaces meeting the vertical space in a line. Each choice of that line gives \([n-2]-[s-2]\) choices of the 3-space. Each extra word with vertical dimension two consumes \(q+1\) such 3-spaces containing that line. With vertical dimension three it consumes \([4]-1\ge q+1\). No 3-space is reused. The extras wholly vertical number at most \({s\brack 3}_q/{4\brack 3}_q\), again by packing 3-spaces.

In particular the restricted value 4797 at \((q,n,d,k)=(2,8,4,4)\) is consistent with the unrestricted 5021-word witness, which expurgates part of the lift.
