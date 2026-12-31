# Exact rational three-point bounds for spherical codes

30 December 2026, CPU only, 18 rational certificates

## Results

**Every witness passed the exact checker.** In particular \(A(4,1/2)=24\), \(A(8,1/2)=240\), and \(A(3,1/\sqrt5)=12\). Eleven new three-point witnesses have integer bounds below what **any degree** of the ordinary Delsarte LP could deliver by flooring. For example, the checker proves \(A(7,12/25)\le118\) and proves that the LP objective there is always at least 123.

The [primary-source audit](PRIOR_ART_SPHERICAL_CODES.md) gives dates, table entries and scope. **N2 is relative to the search**, so these eleven rows are tagged `N2_provisional`: a strict improvement over every located published bound, with every ordinary-LP-type prior excluded mathematically by the verified all-degree obstructions.

The tag does not cover unpublished or unindexed numerical three-point computations, and some LP-era sources (e.g. Boyvalenkov-Danev-Bumova 1996) were not re-read. The seven fixed-angle and four fixed-cardinality three-sphere improvements beat every applicable upper bound located, including numerical estimates.

The most direct comparisons are the seven printed LP benchmarks. The four three-sphere comparisons use published methods evaluated at the specified arguments and the independent LP obstructions. I found no numerical-only priority case warranting N1.

The two-sphere targets had stronger reported geometric results, including a same-day Lean repository for 28 points. I claim no new two-sphere optimum.

In the table \(D\) is the harmonic truncation and \(L\) the pair degree. The triple degree is at most \(2D\). The block column counts \(B,F_0,\ldots,F_D\), the two interval matrices and every explicit trivariate Gram matrix, including zero blocks.

The number after + counts scalar Gram weights in compressed corrections before permutation averaging. All \(L\) nonconstant pair coefficients are separately checked. An N entry means we exclude N points at this s. A dash indicates a cardinality test.

|ID|d|s|N|Exact U|Floor|D,L|Blocks + weights|Previous bound or comparison|Tag|
|---|--:|---:|--:|---:|--:|---|---:|---|---|
|ico|3|223607/500000|-|96480889700313638/8040066011156819|12|0,4|4+0|12 at the exact threshold and by kissing|N0|
|cell24|4|1/2|-|61857/2500|24|7,14|26+577|24 exact, BV 24.5797|N0|
|e8|8|1/2|-|240|240|0,6|4+0|240 exact LP|N0|
|t15|3|573/1000|15|29951/2000|14|10,24|29+1428|53.657850…°, BV 55.03°|N0|
|t16|3|299/500|16|159939/10000|15|10,24|29+1416|52.244395…°, BV 53.27°|N0|
|t17|3|619/1000|17|169551/10000|16|10,24|29+1428|51.090328…°, BV 51.69°|N0|
|t28|3|757/1000|28|139843/5000|27|12,28|31+2296|39.355143…° reported|N0|
|s13|4|27/100|13|64717/5000|12|8,20|27+812|classical LP 13|N2_provisional|
|s16|4|9/25|16|159841/10000|15|9,22|28+1092|classical LP 17|N2_provisional|
|s19|4|81/200|19|11639/625|18|9,22|28+1092|classical LP 19|N2_provisional|
|s21|4|89/200|21|104143/5000|20|9,22|28+1088|classical LP 22|N2_provisional|
|b4|4|12/25|-|22917/1000|22|8,20|27+812|23 by D₄ optimality, LP 24.15|N2_provisional|
|b5|5|9/20|-|179447/5000|35|9,22|28+1092|LP 38.0423|N2_provisional|
|b52|5|12/25|-|3259/80|40|9,22|28+1092|LP 42.447|N2_provisional|
|b6|6|9/20|-|598469/10000|59|9,22|28+1092|LP 62.004|N2_provisional|
|b62|6|12/25|-|708551/10000|70|9,22|28+1092|LP 72.6399|N2_provisional|
|b7|7|9/20|-|978041/10000|97|9,22|28+1092|LP 99.4735|N2_provisional|
|b72|7|12/25|-|1189847/10000|118|9,22|28+1088|LP 124.0729|N2_provisional|

The prior-method column lists floors for the s rows and printed decimals for the b rows. The audit includes exact comparison polynomials, the independent obstruction values, and the different levels of numerical verification in the older literature. Monotonicity gives \(A(4,2/5)\le18\) from s19.

The nearest exact prior for s13 sits at the smaller cosine 1/4: Boyvalenkov-Kazakov (1995, Example 2b) prove \(A(4,1/4)\le12\), and Cohn-de Laat-Leijenhorst v2, Table 1, list (4,12,1/4) as optimal via four-point bounds. Neither transfers upward to 27/100.

For s21 the nearest located printed value is the second-level LP bound \(A(4,0.44767)\le22\) of Boyvalenkov-Dragnev-Hardin-Saff-Stoyanova (Math. Comp. 2021, arXiv 1906.03062). It is LP-type and therefore covered by the s21 obstruction.

## Tammes brackets and constructions

Write \(s_N\) for the minimum over N-tuples of their largest off-diagonal inner product. A minimum exists by compactness. If our floor is \(N-1\), then **\(s_N>s\)**. Equivalently the angle satisfies \(\theta_N<\arccos s\). The direction matters because acos decreases.

The following are exact rational brackets from this package alone, with a closed upper end rounded outwards. The angular gap is at most \(\arccos(s)-\arccos(b)\), where \(b\) is column four. Stronger external results are separate.

|d|N|Strict lower s|Witness upper b|Width b-s|
|--:|--:|--:|--:|--:|
|3|15|0.573|0.592605902926|0.019605902926|
|3|16|0.598|0.612294616483|0.014294616483|
|3|17|0.619|0.628094415071|0.009094415071|
|3|28|0.757|0.773230262338|0.016230262338|
|4|13|0.270|0.307295653982|0.037295653982|
|4|16|0.360|0.387628177123|0.027628177123|
|4|19|0.405|0.434258545911|0.029258545911|
|4|21|0.445|0.471380858508|0.026380858508|

The integer coordinates in `charts.json` are stereographic parameters derived from the linked [Cohn spherical code data](https://dspace.mit.edu/handle/1721.1/153543). For example the [28-point input](https://spherical-codes.org/coordinates/3/28) is based on Kottwitz. The stored parameters themselves suffice.

For scale \(R=10^{14}\), sign \(\epsilon\) and integer vector p use

\[
 (2Rp,\epsilon(R^2-p\cdot p))/(R^2+p\cdot p).
\]

Squaring proves unit norm. The point checker also verifies this and all pair products directly. To obtain the parameters from a source vector, normalize it, take the sign of its last coordinate, then round R times the remaining coordinates divided by one plus the absolute last coordinate. Rounding affects quality only.

The checker computes the exact maximum m and outputs \(\lceil10^{12}m\rceil/10^{12}\), and likewise for \(m-s\). For the seven b rows the resulting certified cardinality intervals in table order are [21,22], [32,35], [35,40], [50,59], [57,70], [78,97], [92,118].

The s13 and s21 floors are attained at the tested thresholds by 12 and 20 points.

## Exact bound and normalization

An abbreviated dual omits repeated-point contributions. We use [Bachoc-Vallentin, Theorem 4.2](https://arxiv.org/pdf/math/0608426) in a rational basis. Let \(P_0^{(n)}=1,\ P_1^{(n)}=x\) and

\[
 (j+n-3)P_j^{(n)}=(2j+n-4)xP_{j-1}^{(n)}-(j-1)P_{j-2}^{(n)},\quad j\ge2.
\]

This includes the circle case \(n=2\). Denote the first-kind Chebyshev polynomials by \(T_i=P_i^{(2)}\).

**Positive kernels.** Restrict homogeneous harmonic polynomials of degree j to the sphere, equip their finite-dimensional space with the rotation-invariant surface inner product, and take an orthonormal basis \(h_i\). The sum \(\sum_i h_i(x)h_i(y)\) is a Gram kernel.

It is invariant under simultaneous orthogonal changes of coordinates since a change of orthonormal basis preserves the sum. Its diagonal is a positive constant by transitivity and nontriviality, witnessed for example by the real part of \((x_1+\mathrm i x_2)^j\). Divide by that constant.

With y the first axis, invariance in the transverse coordinates leaves only \(z=x\cdot y\) on the sphere, since invariant polynomials there depend on the squared transverse radius \(1-z^2\). Applying the Euclidean Laplacian to \(\|x\|^j p(x_1/\|x\|)\) gives, after removing the radial factor,

\[
 (1-z^2)p''-(n-1)zp'+j(j+n-2)p=0.
\]

In powers of z the relation is \((r+2)(r+1)c_{r+2}=(r-j)(r+j+n-2)c_r\). This determines a polynomial up to scale, since only degree j can lead. Substitution of the displayed recurrence gives this coefficient relation inductively and value 1 at 1. Thus the normalized kernel is \(P_j^{(n)}\). In particular its sum over all ordered pairs is nonnegative.

For three unit vectors with a common anchor x let \(u=x\cdot y,\ v=x\cdot z,\ t=y\cdot z\). Put \(X=t-uv,\ Y=(1-u^2)(1-v^2)\). Build \(Q_k\) by the recurrence in dimension \(d-1\) with first terms \(1,X\), multiplier X on the previous term and multiplier Y on the term two steps back. This polynomial equals

\[
 Y^{k/2} P_k^{(d-1)}(X/\sqrt Y)
\]

when \(Y>0\). Define \((Y_k)_{ij}=T_i(u)T_j(v)Q_k\) for \(0\le i,j\le D-k\), and \(S_k\) as its average over the six permutations of the edge variables. Permutation of the vertices realizes every edge permutation. These radial coordinates differ from other common normalizations by an invertible triangular basis change.

For fixed x project y and z to \(x^\perp\) and normalize. The Gram kernel above evaluated on these directions has inner product parameter \(X/\sqrt Y\). Multiply its feature vector for y by \((1-u^2)^{k/2}\) and similarly for z.

If the projection vanishes, use the zero feature for \(k>0\) and the constant feature for \(k=0\). This agrees with the polynomial even at a pole because both X and Y vanish there. For each i sum the scaled features weighted by \(T_i(u)\) over y. The Gram matrix of these sums is \(\sum_{y,z}Y_k\). Summing over anchors and averaging therefore gives \(\sum_{x,y,z}S_k\succeq0\).

**Dual.** With \(a_j\ge0\), \(F_k\succeq0\), and \(B=(b_{ij})_{i,j=1}^2\succeq0\), set \(H=\sum_k\langle F_k,S_k\rangle\). The two tested expressions are

\[
 f_2(x)=1+\sum_{j=1}^L a_j P_j^{(d)}(x)+2b_{12}+b_{22}+3H(x,x,1),
 \qquad f_3=b_{22}+H(u,v,t).
\]

For a nonempty code of size M, add the following nonnegative quantities: the weighted Gegenbauer sums divided by M, the sum of H over all ordered triples divided by M, and \((1,M-1)B(1,M-1)^t\). Writing \(t_{ij}\) for a pair product, their sum is exactly

\[
 U-M+\frac1M\sum_{i\ne j}f_2(t_{ij})+
 \frac1M\sum_{i,j,k\ {\rm distinct}} f_3(t_{ij},t_{ik},t_{jk}),
 \qquad U=1+\sum_j a_j+b_{11}+\mathbf1^t F_0\mathbf1.
\]

Indeed each ordered unequal pair occurs in three repeated-vertex positions. The b₂₂ terms use \((M-1)+(M-1)(M-2)=(M-1)^2\). Only \(k=0\) contributes to \(H(1,1,1)\).

For \(3H(x,x,1)\) the zeroth block contributes \(T_i(x)T_j(x)+T_i(x)+T_j(x)\) per entry, and every positive k contributes \((1-x^2)^kT_i(x)T_j(x)\). Dropping the latter would invalidate this calculation.

Each distinct triple has Gram determinant \(g=1+2uvt-u^2-v^2-t^2\ge0\). Its three edges lie in \([-1,s]\). Both sums containing f are therefore nonpositive once the identities below are established. Consequently \(M\le U\) and \(M\le\lfloor U\rfloor\). The empty case is immediate.

## Polynomial certificates and checker

All integers in coefficient strings are decimal. A rational string is the canonical Python Fraction form with positive denominator, reduced, omitting a denominator of one. Matrices store their lower triangles row by row.

The checker reconstructs the other half, so an asymmetric input cannot be silently averaged. `portfolio.json` binds the ID, dimension, domain, N, degrees, style, objective and floor. The certificate includes no externally supplied kernel polynomial.

**Basis and exactness.** The implementation works in the tensor basis \(T_i(u)T_j(v)T_k(t)\) and its one-variable counterpart. It multiplies using \(2T_iT_j=T_{i+j}+T_{|i-j|}\). Denote the average over permutations by \(\mathcal R\). A sorted index represents the average of that basis term.

Collecting its orbit's coefficients by **summing** is exactly application of \(\mathcal R\), including orbits with stabilizers. Different orbit averages have disjoint supports.

Since each \(T_i\) has degree i and nonzero leading coefficient, conversion to ordinary monomials is invertible triangular over the rationals. Vanishing of every checked coefficient thus proves an identity in \(\mathbb Q[u,v,t]\). The proof uses no sampling or interpolation error bound.

**Pair identity.** Let \(z_r=(T_0,\ldots,T_r)^t,\ h(x)=(s-x)(1+x)\) and \(r=\max(D,L/2)\). The two matrices `P` give

\[
 -f_2=z_r^t P[0] z_r+h\, z_{r-1}^t P[1] z_{r-1}.
\]

This is the even degree Markov-Lukács form. It includes a possible zero first matrix.

**Triangle identity.** Write \(h_i=h(x_i)\) for the three variables. The localizers indexed 0 through 4 are

\[
 1,\quad \sum_i h_i,\quad \sum_{i<j}h_i h_j,\quad h_1h_2h_3,\quad g.
\]

They are nonnegative on the stated domain. The corresponding basis degree limits are D, D-1, D-2, D-3, D-2. Each key `Gℓm` contributes the localizer times \(\mathcal R(z^tG_{\ell m}z)\).

The sum of these expressions plus the following correction equals \(-f_3\). The optional extra localizers in the code multiply the sum and pair sum by g. None of the final rows needs them.

The basis rules are precise. Enumerate sorted triples \(a\le b\le c\) of total degree up to the block limit in lexicographic order.

Use their three cyclic tensor terms \(p_0,p_1,p_2\), and let \(d_i\) be \(p_i\) minus the term with the first two variables exchanged.

* Mode 0 uses the sum of the distinct orbit terms. For the contact style and localizers 0 and 4, omit the constant and subtract each remaining element's value at \((s,s,s)\).

* For three distinct indices, mode 1 uses \(d_0+d_1+d_2\) and mode 2 uses \(d_0-d_1,d_0-d_2\).

* For exactly two distinct indices, mode 2 takes the difference of the terms indexed by \((a,c,b)\) and \((c,a,b)\). No other entries are used.

This symmetry reduction is used only to find and encode squares. Soundness needs no assertion that the basis is optimal or complete.

**Exact repair terms.** For nonzero index \((i,j,k)\), let \(A=T_i(u),B'=T_j(v),C=T_k(t)\). A signed entry w in `patch` represents a nonnegative polynomial by the identity

\[
 |w|+wAB'C=\frac{|w|}{4}
 \sum_{\epsilon,\eta=\pm1}(1+\epsilon A)(1+\eta B')
 (1+\epsilon\eta\,\operatorname{sgn}(w)C).
\]

A zero index instead denotes the single nonnegative constant w. The entire term is averaged by \(\mathcal R\), with an additional factor \(s-u\) **inside** that average in contact style.

To see each product as a Schmüdgen certificate let \(V_m\) be the second-kind Chebyshev polynomial, \(V_{-1}=0,V_0=1,V_{m+1}=2xV_m-V_{m-1}\). The checker expands the identities

\[
 1+T_{2m}=2T_m^2,\qquad 1-T_{2m}=2(1-x^2)V_{m-1}^2,\qquad
 1\pm T_{2m+1}=(1\pm x)(V_m\mp V_{m-1})^2.
\]

Use \(1-x=(s-x)+(1-s)\), \(1-x^2=(1+x)(1-x)\). Products of squares are squares and repeated generator factors of even order can be absorbed into them. The generators \((1+x),(s-x),g\) define the required domain exactly.

All scalar weights are checked by one-dimensional LDL, or are fixed nonnegative factors such as \(1-s\), 2 and the averaging factor. This explains how to expand the compressed data without guessing any squares.

**Matrix proof.** Clear denominators and remove common positive integer content. On the trailing matrix A take the leading pivot p. A negative p fails. A zero p with a nonzero remaining row fails by a two-dimensional principal minor. A wholly zero row and column can be discarded. For positive p update

\[
 A'_{ij}=(pA_{ij}-A_{ki}A_{kj})/p_{\rm previous}
\]

with initial previous pivot 1, retaining the last positive pivot across zero rows. This is a positive rescaling of the Schur complement, equivalent to a rational \(LDL^t\) step. Every integer division has its remainder checked.

Thus singular matrices and exact zeros are admissible. Positive rational diagonal weights give weighted rational squares. If literal unweighted rational squares are desired, a coefficient \(m/n>0\) is the sum of \(mn\) copies of \((1/n)^2\).

## Why the eleven bounds go beyond pair LP

For each such row `lp_obstructions.json` contains a proposed integer M and finitely many atoms \((x_i,w_i)\) with \(x_i\in[-1,s]\), \(w_i>0\), \(\sum w_i=M-1\). The verifier proves simultaneously for **all** positive k that

\[
 1+\sum_i w_i P_k^{(d)}(x_i)\ge0.
\]

For any ordinary LP polynomial \(p=1+\sum a_k P_k\), \(a_k\ge0\), nonpositive on the entire interval, summing gives \(p(1)\ge p(1)+\sum w_i p(x_i)\ge M\). No corresponding code is required. The same reasoning works for absolutely summable expansions by taking limits.

For the infinite tail write \(a=P_{k-1}(x), b=P_k(x)\), and \(c=P_{k+1}(x)=xb+\lambda(xb-a)\) with \(\lambda=k/(k+d-2)\). For \(|x|<1\) the energy

\[
 E_k=b^2+(a-xb)^2/(1-x^2)
\]

satisfies \(E_{k+1}=b^2+(c-xb)^2/(1-x^2)\le E_k\) by substitution. Every subsequent absolute polynomial value is bounded by \(\sqrt{E_k}\). At -1 use the exact bound 1.

For scale \(10^{18}\), floor each scaled moment term for a lower bound and use integer square roots rounded upwards for the scaled \(w_i\sqrt{E_k}\). Once the latter sum is at most the scale, the tail follows. Every intermediate polynomial value is rational. The scale is an outward-rounding choice and cannot cause false acceptance.

|ID|s13|s16|s19|s21|b4|b5|b52|b6|b62|b7|b72|
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
|M|13|16|19|21|24|38|42|62|72|99|123|
|Tail from k|16|24|32|32|32|24|24|16|16|16|16|
|M minus our floor|1|1|1|1|2|3|2|3|2|2|5|

The verifier tests the tail only at multiples of 8, so the reported tail degrees 16, 24, 32, 32, 32, 24, 24, 16, 16, 16, 16 are the first tested multiple at or above the true threshold in table order. The earliest degree at which each tail actually closes is 14, 24, 28, 25, 27, 17, 18, 14, 15, 13, 15.

For s13, s16, s19 and s21 the atom supports already fit inside the smaller thresholds 269/1000, 71/200, 2/5 and 11/25. In particular the result for 2/5 also separates the two methods. These witnesses say nothing against strengthened LPs with extra combinatorial or geometric conditions.

## Controls and geometry

**Icosahedron.** Let \(w=1/\sqrt5\). The rational file uses \(s=223607/500000>w\) and the normalized polynomial obtained from

\[
 p_s(t)=(1+t)(t+s)^2(t-s).
\]

Its constant coefficient in dimension three is \(1/5+(s-s^2)/3-s^3\). The other coefficients before normalization are \((1+s)(3/5-s^2),4/7+2(s-s^2)/3,2(1+s)/5,8/35\). The rational file proves the same floor for every intermediate threshold by inclusion.

At \(s=w\) the constant is \(2(1+w)/15\) and \(p_w(1)=8(1+w)/5\), giving exactly 12. Cyclic shifts of \((0,\pm1,\pm(1+5w)/2)\), divided by the common norm, have off-diagonal products \(-1,\pm w\). All are roots.

Equality at a strictly smaller threshold would force every pair to have product \(-1\) or \(-w\), making the squared norm of the sum at most \(12-132w<0\). This last equality argument proves the optimal **angle**, which would not follow just from excluding 13. The point checker implements the quadratic arithmetic by pairs of rationals.

**24-cell.** Take all vectors with two coordinates independently ±1 and two zero, divided by \(\sqrt2\). The largest off-diagonal product is \(1/2\). Our certificate has equality at this contact in the pair inequality and on the triple of three contacts.

For instance, three roots with common positive first coordinate and differing second support positions realize the latter. This is sharp after flooring. The rational objective exceeds 24, so there is no assertion of equality on every orbit or a proof of uniqueness from this witness.

**E₈.** In eight coordinates take all vectors with two nonzero entries ±2 and all sign vectors with an even number of minus signs, divided by \(\sqrt8\). This gives 112+128 roots. Distinct products are \(-1,-1/2,0,1/2\), the roots of the LP polynomial proportional to \((1+t)(t-1/2)t^2(t+1/2)^2\).

The normalized coefficients after the constant are \(8,25,52,133/2,60,55/2\), giving exactly 240. The LP triple polynomials vanish identically.

**Local implication.** For a five-dimensional code of threshold 12/25, fix an anchor and select neighbors with radial product at least 23/50. For distinct selected neighbors with radial products u,v and mutual product t, the normalized transversal dot product is \((t-uv)/\sqrt{(1-u^2)(1-v^2)}\).

The denominator is positive and at least \(1-(12/25)^2\). A negative numerator already gives the desired upper bound. Otherwise the quotient is at most

\[
 \frac{12/25-(23/50)^2}{1-(12/25)^2}=\frac{671}{1924}<\frac9{25}.
\]

In particular projection cannot identify two selected points. The s16 certificate therefore gives at most 15 such neighbors at every anchor. This is a corollary. No local restriction was assumed in the global certificates, and no incremental gain from adding this cut to the SDP is claimed.

## Search, failure modes and reconstruction

The numerical generator uses the same polynomial basis, with a separate numerical matrix builder. It minimizes the BV objective with a small trace penalty using SDPA, then can correct equality residuals by Gauss-Newton in matrix square-root coordinates. For \(X=YY^t\) the differential is \(dY\,Y^t+Y\,dY^t\). The step uses the Jacobian in these coordinates.

For t28 a degree-12 solve alone was inaccurate. A feasibility step including an objective target of 27.97 produced a suitable starting point for exact correction. No solver status or stopping tolerance is used by the verifier.

The search also tested cosine 1/3 and the kissing cases in dimensions 5-7. The d=4 degree-10 numerical 1/3 run returned about 15.006 before correction. The degree-nine kissing trials produced weaker corrected values 45.3164, 79.5685, 136.3843. These are search notes, excluded from the portfolio.

To try for 117 at d=7 and s=12/25 I embedded the degree-nine result into degrees 12 and 14 with an objective target of 117.99. The large residual required a correction giving 266.846 at degree 14. I discarded that trial. There is no degree-16 claim. Degree 12 is the highest useful truncation retained. I did not run a full four-point hierarchy.

The indispensable reconstruction steps are as follows.

1. Round numerical entries to integers in units of \(10^{-15}\). Save the lower triangles as integer seeds. Raise diagonals in exact increments when necessary until LDL succeeds, and clamp negative pair coefficients to zero. Solve the two LP controls directly.

2. Form the exact negative triple residual R after subtracting the stored SOS. In ordinary style each nonconstant coefficient w of R is encoded by the corresponding correction above. Change \(b_{22}\) by the constant coefficient of R minus \(\sum |w|\). This accounts for every constant used in the corrections. Require the new \(b_{22}>0\).

3. In contact style the principal unweighted squares were constrained to vanish at contact during the search. Change \(b_{22}\) by \(R(s,s,s)\). For each tensor term telescope its difference from the contact value, changing one argument at a time. Each difference \(T_j(x)-T_j(s)\) divides by \(s-x\) exactly. By permutation averaging we may use u for the argument changed.

   This produces \(\mathcal R((s-u)q)\). The constant coefficient of q must cover all absolute nonconstant coefficients. Store any excess as the zero-index term. This retains the exact triple zero.

4. Choose \(b_{11}=b_{12}^2/b_{22}\). Form the negative residual of the pair expression with its leading 1 removed. Transfer the nonconstant coefficients to positive elementary terms as above, retaining a positive constant c. In contact style first retain the value c at s and divide the remaining polynomial by \(s-x\).

   The quotient again needs enough constant slack. Convert the resulting terms to the two interval matrices using \((1+s)\ell=\ell^2+h\) for \(\ell=s-x,1+x\) and \(1-x=(s-x)+(1-s)\). The verifier sees the final matrices directly.

5. Divide the nonconstant pair coefficients, all matrices and the correction weights by c to restore the leading 1. Increase only \(b_{11}\) to round U up to the next multiple of 1/10000 in the SDP rows. This preserves PSD and changes neither sign identity. All checks are rerun on the resulting exact data.

## Reproduction and tests

Run from the directory containing this report. The proof path uses Python's standard library. Only the optional numerical search needs additional packages. All files used for exact verification are local.

~~~sh
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C
sha256sum -c SHA256SUMS
python -I -B verify_spherical_codes.py --seal
python -I -B verify_spherical_codes.py
python -I -B verify_spherical_codes.py certificates/cell24.json
python -I -B mutate_spherical_codes.py
python -I -B check_known_codes.py
~~~

The checker accepts no task parameters from an untrusted file without testing their range and matching the catalog. It rejects malformed UTF-8, JSON syntax errors, duplicate keys, nonfinite tokens, actual JSON floating-point values, nulls, booleans, excessive depth, out-of-policy lengths, noncanonical rationals and inconsistent dimensions.

The AST audit in the mutation suite found only `fractions hashlib json math pathlib sys`, zero floating literals, zero true divisions, zero assertions and zero float calls. Each negative case must raise the verifier's `Invalid`. A crash fails the suite.

The suite checks known-good inputs too, and tests a real digest before corrupting the manifest fixture. **75 distinct families killed, zero survivors.**

The point checker independently contracts the harmonic matrices at scalar arguments. It evaluates all root pair and triple patterns, including 2,275,280 unordered triples in E₈ and 2,024 in the 24-cell. In the icosahedron case the quadratic LP handles all pairs, and the triple polynomial is identically zero.

It tests all pairs and all triples on the indicated feasible smaller codes for Tammes, all pairs for the larger benchmarks, and triples among the first 12 vertices for dimensions 5-7. The N-point constructions for the opposite side of the bracket generally exceed s, so they are used for the construction check and are not assumed to lie in the SDP domain.

Each case also receives 64 deterministic rejection-sampled triples and boundary points. All inequalities passed with zero violations. The samples are independent checks of implementation and normalization. The polynomial identities cover the continuum.

To rerun the nine acceptance commands use `python -I -B reproduce.py`. This rewrites the four transcripts. The recorded runs used Python 3.14.8 with `-I -B`, `-I -O -B` and `-I -B -W error`. Every exit status was 0 with zero stderr bytes. Within each row stdout was byte-identical.

|Transcript|Bytes|SHA-256 of stdout|
|---|--:|---|
|[verification.txt](verification.txt)|1868|`c0322ed201f6530dae48d3b026903c7ebd7253da6eae0a0ff73f32e3e172fab8`|
|[mutation_audit.txt](mutation_audit.txt)|1750|`54b9fbdf04adeb5e9d2d0884b8a64728dedd5e4c8f68b45d5f79af550fb0b4cb`|
|[point_checks.txt](point_checks.txt)|2643|`52e68813a9789dd3591e051c8cc2ad00b7db97dc985ec5606918ca7ff105a265`|

The per-command record is [parity.txt](parity.txt). The seal covers the static package as shipped: this report, the README, the prior-art audit, comparison data, charts, scripts, certificates, integer seeds and transcripts. Execution logs and working directories are outside the package.

The manifest omits itself. Use `python -I -B reproduce.py seal` only to issue a new seal after intentional changes. The manifest detects changes relative to a trusted copy. It carries no digital signature.

**Deterministic regeneration.** The shipped `seeds/` directory holds the integer search seeds. The following commands regenerate the 18 JSON files without a solver. This was tested with a byte comparison. The generator imports its sibling checker, so use this command without isolated mode.

~~~sh
mkdir -p .work
python -B generate_spherical_codes.py replay .work/replay
diff -rq certificates .work/replay
~~~

For a fresh exploratory run, use the optional `solve` mode, for example `python -B generate_spherical_codes.py solve .work/search cell24`. The CPU search used Python 3.12.16, NumPy 2.5.5, SciPy 1.18.1, sdpa-python 0.2.3 and one BLAS thread. The `lp` mode accepts an output filename and reruns the discretized search for obstruction measures.

Numerical candidates may vary by solver and platform. In the shipped proofs the candidate seeds never enter the acceptance path.
