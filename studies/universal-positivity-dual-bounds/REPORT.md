# Positivity after projection and the cost of an integral lift

## Main results

A linear functional can be positive on every tested square and still fail to come from a configuration. In the most explicit example here, on \(S^4\), the **exact supremum of the strength-seven polynomial lower-bound method** is
\[
 \boxed{\mathcal L_7=\frac{5\sqrt{897}-5}{2}\in
 (72.374895659359,\ 72.374895659360)}.
\]
Thus rounding certifies 73. An additional rank and parity argument gives **at least 74 nodes**. At strength five the corresponding comparison is **30 versus at least 34**. Neither cardinality assertion claims attainment.

Other results of this study follow.

* **Subspace packings.** Two strengthened uniform formulas follow by changing the trial size and retaining a square root through coefficient extraction. The second replaces \(q^5-4\) by \(2q^5-2q^4-q^3+3q+1\) throughout \(n=3k-2,\ k\ge4\). Its integer ceiling drops by at least three everywhere relative to the previous uniform formula.
* **Regular orbits on \(S^2\).** The lower bound \(N\ge t(t+1)/2\) extends from the finite screen \(49\le t\le180\) to **every \(t\ge30\)** for the stated group families. Full orbits and full row rank matter.
* **All degrees on the circle.** Repartitioning the ratio axis at the intersections of existing affine witnesses gives
  \[
   \boxed{34.48812211044\le W_*<34.488145977}.
  \]
  The width is \(0.00002386656\). The lower endpoint gains \(0.00000211044\) over the supplied unrestricted certificate, with the same kernels and weights.
* **Discrete transfers.** A ternary shell of commuting full-support words has sharp size three where its entire real distance program permits four. A two-color triangle count gains seven at order 56. The strength-seven example above uses both a squared-kernel transfer and a discrete lift.

**Credit and scope.** N1 here would require a strict record relative to the best applicable comparison located, including prior special cases. We credit the improvements to named formulas and relaxations as **OBSTRUCTION** results. We claim **zero independently established new table records**. In particular, a stronger general expression need not beat a specialized finite calculation. A priority claim would require a broader comparison. All decimals in mathematical inequalities denote exact rationals.

## What the twelve problems share

The specified corpus contains eleven reports. The joint study of subspace packings and unrestricted coverings contributes two problems. The following table identifies the reports by subject and leading SHA-256 digits. The references are snapshots identified by subject and digest prefix. The last column specifies what the projected inequalities do not capture.

| Subject and report digest prefix | State, pairing and positive rows | Extra structure |
|---|---|---|
| Subspace packing `7ea25042ca10` | Point degrees, two span dimensions, section factorial moments | Integral section counts and the support forced by uncovered lines |
| Unrestricted covering `7ea25042ca10` | Inner distance distribution, radial convolution, Krawtchouk rows and products of local slacks | Equal parity extension, shell rounding and incidence charges |
| Equal-weight designs and frames `22a76700386d` | Invariant evaluations, Gegenbauer moment squares, displacement Fourier inversion | Rank of the evaluation map, orbit sizes and actual algebraic or interval witnesses |
| Extremal cosine polynomials `a930bd416085` | Coefficients paired with moments of a positive measure | All frequencies must satisfy the caps, including the first multiplier loss |
| Gaussian packing and energy `77f15d97a951` | Radial Fourier transform diagonal in the Laguerre basis, signs on two rays | Summability, normalization, periodic approximation and packing geometry |
| Extremal graphs `55d762c60083` | Finite host densities, rooted products, rational positive semidefinite blocks | Collisions in sampling, degree and codegree feasibility |
| Binary stabilizers `807c464fccdf` | Pauli weight distribution, ordinary and signed quaternary transforms | Even or mixed stabilizer, shadow coset and commuting pairs |
| Linear codes over orders two, seven, eight and nine `384442738f51` | Hamming transform on either side, support exclusions | Hull rank, phase and projective pencil counts |
| Binary, quaternary and quinary codes `24cec149cb24` | Matched primal and dual weight programs or one-sided rays | Even half-weight phases, Hermitian parity and quinary supports |
| Ternary codes `60a2e2858da3` | Dual weight histogram, shifted character moments | Quadratic-form rank and type, residual zeros, even nonzero multiplicities |
| Constant weight and permutation codes `5a3bbd0752cd` | Johnson and rooted blocks, conjugacy classes and characters | Integral pair multiplicities, stabilizers, action fibers and actual codebooks |
| Spherical codes `973d195f9c42` | Nonnegative Gegenbauer coefficients with a cap sign, dual measures | Tail control at all orders, and the separate Gram realization problem |

### The quotient-split weak-duality theorem

Let \(x\) range over objects, \(\pi x=y\) over retained statistics, and let a finite list of branches cover every realizable lift \((x,b)\). On each branch choose functions \(g_i\) known to be nonnegative and functions \(e_j\) known to vanish. The functions can involve additional lifted statistics. Over a linearly ordered commutative ring suppose the following identity holds on that branch,
\[
 B-F(x)=\sum_i\lambda_i g_i(x,b)+\sum_j\nu_j e_j(x,b),
 \qquad \lambda_i\ge0 .
\]
Then \(F(x)\le B\) for every object. For a lower bound reverse the gap. For exclusion of a trial size take a strictly negative constant gap. To prove the assertion, choose a branch for the object, multiply each valid inequality by its nonnegative weight and sum. All equality terms vanish even for signed weights. This argument needs neither closure nor a constraint qualification. It asserts no converse.

In coordinates, substituting \(g=Ay-a,\ e=Ey-e_0\) means checking the transpose identity for the coefficient of every component of \(y\), and then the constant. Positive semidefinite blocks enter as sums of weighted squares after a Gram or \(LDL^\top\) decomposition. Products of nonnegative quantities are valid **on the same lift**. Multiplying unrelated expectations and substituting an expectation of a product would invalidate the theorem.

Two reusable rules enlarge the list of valid rows.

1. **Lattice support.** For \(X=o+hj\), \(j\in\mathbb Z\), and \(a=o+hb,\ b\in\mathbb Z\), use
   \[
   (X-a)(X-a-h)=h^2(j-b)(j-b-1)\ge0.
   \]
   For mean \(\mu\in[a,a+h]\), \(h>0\), this says \(\operatorname{Var}X\ge(\mu-a)(a+h-\mu)\). Adjacent support attains equality. This is the exact lower boundary of the first two moments on that lattice interval. At fixed total \(L=pu+r,\ 0\le r<p\), summing over \(p\) integral bins gives
   \[
      p\sum z_i^2-L^2\ge r(p-r).
   \]
   The continuous equal-bin solution loses exactly the displayed term. A residue split chooses the lattice before projecting.
2. **Positive smoothing.** Take a positive measure and average translates of a normalized nonnegative squared kernel of finite spectral support. In a scalar product formula, the new moments are \(m_k b_k\) with \(b_0=1\) and \(b_k=0\) past the support. Indeed integrate the product formula first against the kernel and then against the measure. Orthogonality gives the zero tail. This proves infinitely many inequalities whose zero value is allowed. Any unsmoothed component must still be tested. A nonvanishing tail may instead be bounded by an energy recurrence. Polynomial signs follow from a square decomposition, positive Bernstein coefficients on subintervals, or a root-free interval with a known sign and certified Sturm variation counts.

Where a commutative association scheme or hypergroup is available, the positive rows come from its characters or spherical functions. On an Abelian group they come from the Fourier transform of an autocorrelation. For example, the Hamming coefficients are
\[
 K_j(i)=[z^j](1-z)^i(1+(q-1)z)^{n-i}.
\]
For a code the corresponding transformed inner distribution is a sum of squared character sums divided by size. For a linear code the dual weights give more equalities. A flag product uses a different algebra. On a fixed host its value can be negative. Independent extensions conditioned on a root have a positive quadratic expectation, and replacing disjoint extensions costs \(O(1/N)\) for fixed flags in a large host. Only the limit removes this error. Likewise a contraction proof constructing a design, or an explicit codebook, is an existence certificate. Weak duality alone does not construct it. These distinctions prevent a literal identification of all twelve subjects with one commutative hypergroup.

**Looking back from a successful lift.** The hidden modeling step would be to treat positivity of the retained statistics as sufficient for a joint realization with the specified atoms, ranks and multiplicities. Classical upper bounds only need necessity and remain sound. Different branch witnesses work because convexifying before retaining the branch can mix incompatible lifts. This explanation has limits. Real packing centers have no universal arithmetic mesh. Unrestricted polynomial degree is an analytic tail problem. Singular solutions can evade a dimension count. The results below exhibit each distinction directly.

## Why the two subspace families work

Use vector dimensions. Put \([j]=(q^j-1)/(q-1),\ N=[n],\ V=[k],\ w=V-1,\ L=[k-1]\), and \(G(j)=[j][j-1]/(q+1)\) for \(j\ge2\), zero otherwise. Assume \(q\) is a prime power, \(n\ge2k\), and minimum subspace distance at least \(2k-2\).

**First layer, the loss in the point quotient.** Quotienting at a point gives disjoint \((k-1)\)-spaces away from zero. In the regular case \(L\mid[n-1]\) let \(A=[n-1]/L\). Set \(r_x=A-\deg(x)\ge0\). Counting incidences gives \(D=\sum r_x=NA-MV\). A first-moment bound uses \(D\ge0\). A divisibility test further restricts possible totals. Neither fixes where the mass lies.

**Second layer, retain the second moment.** Write \(Q=\sum r_x^2\). A pair of different codewords meets in at most one point. Exactly
\[
 P=NA(A-1)-(2A-1)D+Q
\]
ordered pairs meet. Their span has dimension \(2k-1\), versus \(2k\) for a disjoint pair. If \(B_S\) counts words contained in a codimension-two section, a fixed \(i\)-space is in \(G(n-i)\) such sections. Double counting the terms of its adjacent-integer row gives
\[
 0\le\Phi(Q)=P\{G(n-2k+1)-G(n-2k)\}
 + M(M-1)G(n-2k)-2bMG(n-k)+b(b+1)G(n).
 \tag{1}
\]
The coefficient of \(Q\) is positive. There is no independence assumption on the sections.

**Third layer, force support before maximizing \(Q\).** A point with deficit \(m=\max r_x>0\) lies on \(Lm\) uncovered lines because each incident codeword accounts for \(L\) distinct lines. Every point on such a line has positive deficit. Two such lines share only the chosen point. Thus the support size \(S\ge1+wm\). On it \((r_x-1)(m-r_x)\ge0\), whence
\[
 Q\le D+m(D-S)\le D+m(D-1-wm)\le D+(D-1)^2/(4w).
 \tag{2}
\]
The last step subtracts the nonnegative square \((D-1-2wm)^2\) after clearing \(4w\). For \(D=0\) use \(Q=0\). In particular \(Q\le D+D^2/(4w)\) always.

**Fourth layer, identify the discrete gain.** At \(q=3,n=10,k=4,M=558417,b=84\) the upper value of (1) from (2) is \(-29367\). The continuous centered-square test on the same section mean adds \(R(Z-R)/Z\) where \(Z=G(10)=72636421\) and \(R=MG(6)-bZ=47270223\). The corrected value is positive. This is a separation of these scalar tests. It does not prove feasibility of every continuous relaxation. In the separate conditional hyperplane method, if a form takes value one at a chosen point with deficit \(r\), its kernel mass \(H\) satisfies \(H\equiv D\bmod q^{k-1}\) by counting points off the kernel. The centered variable \(qH-D+r\) lies in \((q-1)D+r+q^k\mathbb Z\). For residue \(u\in[0,q^k)\) its variance is at least \(u(q^k-u)\). This explains the common lattice rule. The two uniform theorems themselves use (1) and (2). Integer square root is the final conversion to a cardinality.

### A stronger four-dimensional formula

For \(q\ge3\) put \(U=q^{12}+q^9+q^8+q^6+q^5+q^4+1\). Then
\[
 \boxed{A_q(10,6;4)\le U-2q^4(q-1)+1-(q-3)(q-1)^2.}
 \tag{3}
\]
Trim to one more than this size. Take \(A=q^6+q^3+1,\ b=q^4+q\). The negative of \(4w\Phi(D+(D-1)^2/(4w))\) is \(4581252\) and \(12673360\) at 3 and 4. Its ascending coefficients in \(q-5\) are

~~~text
330728970 1802637469 4117642155 5192734849 4150509047
2273628761 893694269 258741125 55852553 8993087
1067427 90840 5252 185 3
~~~

They are positive. The same test verifies positivity of the trial and \(D\). Equation (1) is contradicted. Omitting the final correction recovers the earlier uniform inequality by the same calculation. At 4, (3) gives 17,108,729, whereas the stronger finite split already gives 17,108,359. The formula is strict against the former uniform version for every \(q\ge4\).

### A stronger simultaneous formula

For \(q\ge2,\ k\ge4\), let \(n=3k-2,\ z=q^{k-4}\) and
\[
 c=2q^5-2q^4-q^3+3q+1.
\]
Then
\[
 \boxed{A_q(n,2k-2;k)\le
 \left\lfloor\frac{AN-1-\operatorname{isqrt}(c^2 z^3 V^2)}{V}\right\rfloor.}
 \tag{4}
\]
Here \(k-1\mid n-1\). The same regularity would require \(k-1\mid3\) at \(n=2k+2\), so that proposed replacement works here only for \(k=4\).

Write \(t=AN/V-M\ge0,\ a=q^3z-1,\ v=q^4z-1,\ f=q^{10}z^3-1\). Put
\[
 \begin{split}
 A&=1+q^3z+q^6z^2,\quad b=q^4z^2+(q+1)z-1,\quad J(x)=(qx-1)(x-1),\\
 m&=Af-vt,\qquad p=4qa\{A(A-1)f-2(A-1)vt\}+v^2t^2,\\
 H(t)&=p z(q+1)(q^2z-1)v^2\\
 &\quad+4a\{m(m-v)J(qz)-2bmvJ(q^5z^2)+b(b+1)v^2J(q^9z^3)\}.
 \end{split}
\]
Indeed \(m=vM,\ D=Vt\) and \(J(q^{j-1})=(q-1)^2(q+1)G(j)\). Substitution gives \(H(t)=4av^2(q-1)^2(q+1)\Phi(D+D^2/(4w))\ge0\).

**Fifth layer, preserve the radical.** Write \(2H(t)=\alpha t^2+\beta t-\gamma\). In \(q-2,z-1\), the 140 nonzero coefficients of \(\alpha\) and 176 of \(\beta\) are positive, including their constants. The old argument replaced \(z^{3/2}\) by \(z^2\) in the linear term. The 300 positive coefficients for \(\gamma-\beta(q^5-4)z^2-\alpha(q^5-4)^2z^3\) are reproduced. Instead substitute \(z=y^2\) and test **the actual endpoint**. All 532 nonzero coefficients of
\[
       -2H(cy^3)\big|_{z=y^2}
\]
in \(q-2,y-1\) are positive, including the constant. Thus \(t>cz^{3/2}\). Since \(D=Vt\) is integral this gives (4), including the case of a perfect square.

[Exact coefficients](coefficients.json) are regenerated by Newton forward differences. Direct degree counting in the displayed products bounds degrees by 40 in \(q\) and 15 in \(z\) for the old tests, and by 40 and 30 in \(q,y\) after substitution. The grids have one more point than these bounds on each axis. The univariate products have degree at most 44. Interpolation therefore proves identities, independent of any empirical sign pattern at large inputs. Sixty field and dimension pairs also check the normalization at three rational trial offsets each.

The difference \(c-(q^5-4)\) has constant 3 and nonnegative other coefficients in \(q-2\). The floor in (4) consequently improves by at least three. For comparison with the point-section refinement, [Kiermaier and Kurz, Lemma 17](https://arxiv.org/pdf/1707.00650v4#page=14) bounds its loss from the ordinary floor by \((q-1)(k-1)\). Already \(q^5-4\ge3q-2,\ z\ge k-3\), and
\((3q-2)(k-3)-1-(q-1)(k-1)=(k-4)(2q-1)\). Thus the strict improvement applies throughout. Examples of **uniform formulas only** are

| \(q,k\) | Earlier uniform | (4) |
|---|---:|---:|
| 2,4 | 4,950 | 4,947 |
| 2,7 | 17,176,990 | 17,176,922 |
| 3,7 | 282,946,831,346 | 282,946,821,806 |
| 4,7 | 281,560,897,554,751 | 281,560,897,316,671 |

The source ledger counts 48 direct improvements and 156 descendants, so 204 subspace entries plus three covering entries give **207 total**. Its 4,945 at \(q=2,k=4\) beats (4). We do not count those entries again.

### Covering and packing as checks on the sign convention

For coverings put \(T=q^n/M\), \(y_i\) equal to ordered center pairs at distance \(i\) divided by \(M\), \(y_0=1\). The character rows are \(\sum K_j(i)y_i\ge0\). If \(L,H\) are radial kernels, \(e_j\) a shell indicator and \(v_i=\binom ni(q-1)^i\), multiplying the two local slacks with thresholds \(b,c\) at roots distance \(j\) gives
\[
 (L*H*e_j)\cdot y-v_j(bH\cdot v+cL\cdot v)+v_jbcT\ge0 .
\]
The replay computes intersection numbers from the coefficient of \(X^iY^j\) in
\((1+(q-1)XY)^{n-d}(X+Y+(q-2)XY)^d\). It checks integer shell rounding and the special incidence rows of the covering proof named in the ledger. In particular, after binary parity extension a tight noncenter has two disjoint two-sets and 48 four-sets, each four-set incidence needed on the 24 free positions. Flipping an occupied bit gives one of at most \(28M\) odd roots with one center each at distances one and three. Each can serve at most three tight roots, so four flips per tight root give at most \(21M\) tight roots. Over the quaternary alphabet each free position requires three distinct alternatives. The audit checks the resulting local inequalities including the piecewise affine breakpoints. Weighted sums of 25, 8 and 11 rows respectively cancel to \(T_{\max}-T\).

| Parameters | \(T_{\max}\) | \(\lceil q^n/T_{\max}\rceil\) |
|---|---:|---:|
| 2, 27, 2 | \(105754368200/300004389\) | 380,750 |
| 4, 8, 1 | \(6443/269\) | 2,737 |
| 4, 10, 1 | \(254920957/8516227\) | 35,031 |

For Euclidean packing let \(s=2\pi\|x\|^2\) and multiply the Laguerre expansions \(P,Q\) by the same Gaussian, with the \(k\)-th Fourier coefficient changing by \((-1)^k\). Certify \(Q\) and \(-P\) on their respective rays starting at 0 and \(s_0\) by identities \(A(s)+(s-l)B(s)\) with both \(A,B\) weighted sums of squares. For \(M\) translates in volume \(v\), Poisson summation gives
\(M^2\widehat f(0)/v+\text{nonzero spectral gain}=Mf(0)-\text{off-diagonal loss}\).
The normalized density bound is \((s_0/8)^{d/2}/\Gamma(1+d/2)\). Assigning an integer lattice to the radii would be invalid. Even the two-point periodic motif \(0,u\) with period 5 and \(1<u<2\) has minimum spacing at least one while the distance \(u\) fills an interval. Between any two neighboring proposed lattice levels meeting that interval one can choose an interior off-lattice value, where their product row is strictly negative. This obstruction concerns a pointwise distance cut. Local **counts** can still be integral.

## Why two spherical construction problems behave differently

**First layer, invariant equations.** An orbit average projects each harmonic space onto its fixed vectors. A union of \(g\) free orbits of \(G\) has \(N=g|G|\). Let \(e\) count independent nonconstant invariant harmonic rows through strength \(t\). A regular zero means that their derivative has full row rank. On \(S^2\) there are two tangent parameters per generator. If a common rotation supplies \(c\) independent null directions, then \(2g\ge e+c\). The design spans by its second moment. Cyclic families have at least one axial rotation, the trivial and central groups three. Use zero for the others. Counting invariant functions alone cannot exclude a singular zero.

**Second layer, an all-strength extension.** For all \(t\ge30\) the following free regular systems satisfy \(N\ge t(t+1)/2\). They are cyclic rotations, their central inversion extensions, rotational dihedral groups, the two reflection extensions specified below, and tetrahedral, octahedral and icosahedral rotations with or without central inversion.

For rotation groups of order \(g_0=12,24,60\), the normalized trace average in degree \(l\) is
\[
 a_l=\frac{2l+1+h(-1)^l+j\,T_l+k\,O_l+p\,I_l}{g_0}.
\]
The tuples \((h,j,k,p)\) are \((3,8,0,0),(9,8,6,0),(15,20,0,12)\). The sequences indexed from zero repeat \((1,0,-1)\), \((1,1,-1,-1)\) and \((2,1,0,-1,-2)\). These follow by summing \(e^{im\theta}\) for \(-l\le m\le l\) over rotation classes, with the two order-five classes combined. Let \(h'=1\) for rotations and 2 for the inversion extension. Define \(D(t)=h'g_0\sum_{1\le l\le t,\ h'\mid l}a_l-t(t+1)\). Its minima over \(30,\dots,89\) are nonnegative in all six cases. Summing one period gives
\[
 D(t+60)-D(t)=
 \begin{cases}60&h'=1,\\120(1-(t\bmod2))+60h&h'=2.\end{cases}
\]
This proves the result for all subsequent strengths without extrapolation.

For axial order \(m\le t\) let \(A=\sum_{l=1}^t\lfloor l/m\rfloor\), \(s=\lfloor t/2\rfloor\), \(E=\sum_{l=1}^s\lfloor2l/m\rfloor\). Only azimuthal modes divisible by \(m\) remain. Write \(t=ma+r\). Then
\[
 m(t+2A)-t(t+1)=ma+r(m-r-1)\ge0.
\]
This suffices for cyclic rotations. A dihedral half-turn retains the even zonal modes and one real component per positive multiple. Its order times the row count is \(2m(s+A)\), losing at most \(m\), which is covered by \(ma\).

For the cyclic group with inversion it suffices to show
\(B=m(s+2E+1)-(2s+1)(s+1)\ge0\), using the axial null direction and the larger odd target. If \(m=2p,\ s=pa+b\), summing the floors gives \(B=pa+2p-b-1+2b(p-b-1)\). For \(m\) odd take \(b=s\bmod m\). Then \(B=(b+1)(m-2b-1)\) when \(2b<m\), and \(B=(2b+1-m)(m-b-1)\) otherwise.

For \(D_{mh}\) add horizontal reflection, requiring \(l+jm\) even for azimuthal order \(jm\). For \(D_{md}\) combine this reflection with a rotation by \(\pi/m\), requiring \(l+j(m+1)\) even. Both groups have order \(4m\). One rule retains \(E\) positive modes, and \(2(s+E)\ge s+2E+1\). The other retains \(F\) with \(l\equiv j\bmod2\) in \(jm\le l\le t\). Here \(2F-A\ge-1\). Indeed only intervals of odd length contribute. For odd \(t\) these start at an odd multiple and favor the required parity. For even \(t\) and odd \(m\) only even \(j\) contribute favorably. For even \(t,m\) the signs alternate starting with a deficit of one. Hence \(2(s+F)\ge s+A\).

When \(m>t\), every axial orbit has constant \(z^2\), for height \(z\). Squaring the polynomial vanishing at its \(g\) squared heights gives a nonzero function of degree \(4g\) with zero sample mean and strictly positive integral. Thus \(g\ge\lfloor t/4\rfloor+1\), sufficient at order at least \(2m\). For a pure cyclic orbit use \(z\) and degree \(2g\). The audit separately reproduces all 75,966 original finite tests. At \(t=120\) the icosahedral group gives 244 rows, allowing 122 orbits of 60.

**Third layer, different multiplicities on \(S^3\).** Identify \(S^3\) with unit quaternions. At \(t=47\) the left binary octahedral action and the right common phase of order 24 share the central sign. The free orbit has \(48\cdot24/2=576\) points. Degree \(2l\) contributes \(a_l\) invariant binary forms on the left, with \(g_0=24\) as above. On the right the exponent difference is divisible by 24, leaving \(1+2\lfloor l/12\rfloor\) modes. The sums of \(a_l\) below 12 and from 12 through 23 are 5 and 18. The real row count is \(5+3\cdot18=59\). One common phase survives, so \(3g\ge60\). Twenty orbits give 11,520 points, 240 below the 11,760-point comparator. This is a saving against a table, with its own regular dimension floor exactly met.

**Fourth layer, existence needs a different certificate.** The stored system uses 80 coordinates, 20 norm rows and one frozen coordinate. A box and preconditioner certify \(\|I-CDF\|\le q\), \(\|CF(x_0)\|\le\eta\), \(q+\eta/r<1\). The map \(x-CF(x)\) contracts the closed box into itself and invertibility makes its fixed point a zero. The source checks orbit separation as well. Our replay counts the modes and the node savings, leaving the box and algebraic frame checks to the pinned source verifiers. Of the source's 51 same-strength improvements, 41 are on \(S^2\), seven on \(S^3\), three on \(S^4\). Its five algebraic frames and 26 higher-sphere obstructions are separate results.

## Why the two cosine objectives have different barriers

**First layer, normalization.** Write \(P=\sum_{k=0}^d a_k\cos(k\theta)\ge0,\ a_k\ge0,\ a_1>a_0\), \(S=\sum_{k>0}a_k\) and \(\Delta=(\sqrt{a_1}-\sqrt{a_0})^2\). Integration gives \(a_0>0\) and \(1<r=a_1/a_0\le2\). The first-harmonic objective \(a_1/\Delta\) decreases in \(r\). Landau's \(S/\Delta\) also charges every higher harmonic.

**Second layer, the exact degree barrier.** Put \(m=d+2,\ c=\cos(\pi/m)\). At angles \((2j+1)\pi/m,\ 0\le j<m\), the masses \((1-\cos(\theta_j)/c)/m\) form a positive probability measure. The geometric sum gives first moment \(-1/(2c)\) and zero moments from 2 to \(d\). Thus \(a_1/a_0\le2c\). The squared modulus with entries \(v_j=\sin((j+1)\pi/m)\), \(0\le j\le d\), has positive autocorrelations. The recurrence \(v_{j-1}+v_{j+1}=2cv_j\) with zero ends gives equality. These are the top path eigenvector and eigenvalue. The ratio bound holds for \(d\ge1\), with \(a_1>a_0\) possible from \(d=2\). The first-objective infimum is \(6+4\sqrt2\). The aliasing of the grid at later frequencies prevents an unrestricted conclusion from a fixed grid.

**Third layer, turn positivity into an affine minorant.** For nonnegative measure with cosine moments \(M_k\le1\) for all \(k\ge2\), integration of \(P\) gives
\[
       S/a_0\ge (1-M_1)r-M_0.
\]
The discrete atoms in [the witness bundle](witnesses.json) have \(x_i=\cos\theta_i=X_i/2^{50}\) and masses \(w_i/C\). Reflect them evenly. For bandwidth \(d\) use
\[
 u_j=((j+1)(d+1-j))^2,\qquad h_k=\sum_{j=0}^{d-k}u_j u_{j+k},\qquad
 K=\left|\sum_{j=0}^d u_j e^{ij\theta}\right|^2/h_0 .
\]
Convolution with \(K\) against normalized Haar measure changes the moments to \(M_k=h_k\sum_i w_i T_k(x_i)/(C h_0)\) through \(d\), zero thereafter. The multiplier at one is essential. Exact integer recurrence for \(2^{50k}T_k(X/2^{50})\) checks each cap through at most 540. A positive atomic measure of mass greater than one alone fails the unrestricted caps. Simultaneous approximation of all its phases makes arbitrarily high cosine moments approach its mass. This follows by placing successive multiples in a finite partition of the phase torus and differencing points in the same small box, repeating a common period in the exact return case.

**Fourth layer, optimize the cover itself.** With the ten source lines numbered from zero, keep \(0,1,2,4,5,6,7,8,9\). For successive lines \(ar+b,\ er+f\) switch at \(x=(b-f)/(e-a)\). The verifier checks the upper envelope there, strict ordering, and both endpoints of every segment including 1 and 2. The floor of \(10^{16}x\) at the limiting switch between 6 and 7 is 17376976136195545. Rational tests use the actual intersections. Since \(ar+b-L(r+1-2\sqrt r)\) is concave for \(L>0\), endpoint tests suffice. For \(N\ge L(\sqrt u-\sqrt v)^2\) set \(h=N-L(u+v)\) and test \(h\ge0\) or \(h^2\le4L^2uv\). The next \(10^{-11}\) step fails on this envelope. This is a limit of these lines only. The upper endpoint follows independently by recomputing every coefficient from the two degree-156 squared moduli. The source's asymptotic zeta coefficient 48.158308 involves a different objective and a degree-60 witness. No zero-free constant, onset or one-sided approximation record is inferred from our narrower interval.

## Cross-domain tests

Each test identifies the source row, identifies the target variables and the hypothesis licensing that row, applies the unchanged inequality, then gives a witness or a precise limit.

### Integral bins in a commuting stabilizer shell

1. **Source.** Sum the adjacent-integer row over the bins of a fixed total.
2. **Target.** Modulo phases a full-support Pauli word is ternary, with symbols \(X,Y,Z\). If \(L\) such words have mutual distances at least \(j\), let \(z_{ca}\) count the occurrences of symbol \(a\) in coordinate \(c\). Then \(\sum_a z_{ca}=L=3u+r\). No linearity of this shell is needed.
3. **Calculation.** Its ordered distance sum lies between \(jL(L-1)\) and \(nL^2-\sum_{c,a}z_{ca}^2\), hence
   \[
     (3j-2n)L^2+nr(3-r)\le3jL.
   \]
   For every integer \(t\ge1,\ n=9t,\ j=8t\), the continuous inequality allows four, at equality. The residue charges \(18t\) at four, so the sharp ceiling is at most three.
4. **Separation and attainment.** The real ternary distance program admits \(A_0=1,A_{8t}=3\). The first moment is zero. For \(l\ge2\),
   \[
   |K_l(8t)|\le[z^l](1+z)^{8t}(1+2z)^t
    =\sum_i\binom ti\binom{9t-i}{l-i}
    \le\binom{9t}l(10/9)^l.
   \]
   The last step uses \(\binom ti/\binom{9t}i\le9^{-i}\) for \(i\le t\). Thus \(K_l(0)+3K_l(8t)>0\) since \(3(5/9)^2<1\). At \(t=1\) the exact moments are \(4,0,180,672,1890,4284,5124,4752,2259,518\). The three words \(X^{8t}X^t,Y^{8t}X^t,Z^{8t}X^t\) commute because each pair differs at \(8t\) nonzero symbols. In their binary span the pair sums vanish on the last \(t\) positions and the triple sum vanishes on the first \(8t\). The full shell has exactly three members. This is a sharp **shell** obstruction. It does not change a logical distance table.

For comparison, in the full shadow problem the replay also checks the supplied length-58, stabilizer-rank-14 example. With \(M=2^{14}\), rows \(D_j(i)=K_j(i)-M[i=j]\), \(T_j(i)=(-1)^iK_j(i)\) now use alphabet order four. A rational unsplit solution has shadow mass \(S_0=23/68\). On a commuting subgroup weight parity is a character, so the mass at zero is either 1 or 0. The supplied two signed combinations have maxima after accounting for the zero word of \(-7920432\) and \(-1607419520\) respectively, strict contradictions. This replays an earlier separation, separately from the ternary shell transfer.

### Three field-sensitive checks and one incidence check

These are independent replays of selected rows, with no additional record credit. The common operation is to price every allowed column, then maximize over a smaller set of possible histograms.

* In a hypothesized \([111,8,\ge70]_3\), weight modulo three is the quadratic form \(\sum x_i^2\) on messages after encoding. Diagonalize, start with counts \((1,0,0)\), and for each nonzero diagonal entry \(b\) replace \(R_j\) by \(R_j+2R_{j-b}\) simultaneously modulo three. Multiply by three for each radical coordinate. The 17 generated rank and type histograms include the zero word. For \((a,p)=((103,8,1),(-466,-154,-454))\) or \(((467,41,5),(-1787,-1391,-1346))\), put \(F(i)=p_{i\bmod3}-\sum_{j=1}^3a_jK_j(i)\). Every allowed positive column has \(F(i)\ge0\), hence \(F(0)\le p\cdot R\). The minimum over histograms of the better contradiction \(F(0)-p\cdot R\) is 13,122.
* For \([59,6,\ge44]_5\) one can zero coordinates until the distance equals 44, preserving dimension as each step starts with distance bigger than one. A weight \(w\) with \(4w<5d\) gives a residual of length \(n-w\), dimension one less and distance at least \(d-\lfloor4w/5\rfloor\). Indeed summing the weights in a noncentral coset of the chosen word gives \(4w+5t\ge5d\), so its outside weight \(t\) is positive. Weights 51 and 52 require \([8,5,\ge4]_5\) and \([7,5,\ge3]_5\). The former fails the row \(120+70K_1+36K_2+15K_3+4K_4+K_7\), nonpositive from 4 to 8 with value at zero below \(120\cdot5^5\). The latter fails radius-one packing. For the center of weight 44 use products \(K_i(x;44)K_j(t;15)\), with \((i,j)=(0,1),(0,2),(0,3),(2,0),(2,1),(3,0)\) and coefficients \(75,10,1,10,1,1\). Call the sum \(P\). Each coset gives five deficits \(44-x\) in \([0,t]\) totaling 44, excluding total weights 51 and 52. Exact partition enumeration gives \(P(0,0)+4P(44,0)+(5^5-1)\max\sum P(x,t)=-315500\), contradicting positivity of the product transform.
* At \([21,3,18]_9\) the uncut one-word split accepts counts \(1,8,216,336,168\) at \((0,0),(18,0),(16,2),(15,3),(18,3)\). Use 24 cosets with nine inside weights 16 and 56 with six 15 and three 18. All 76 product transforms divided by 729 are nonnegative integers, multiples of eight except for the constant one. This proves a limitation of the split. A joint projective placement needs more information. A Hermitian norm alone cannot supply the ternary-style recursion here because its two nonzero values have the same nonzero indicator.
* For 135 seven-subsets of 33 points meeting pairwise in at most two points, pair multiplicity \(\lambda\le6\). For a fixed block two exterior points belong to at most three neighbors meeting that block twice, by disjointness of the interior pairs. Counting first at an exterior point then over the exterior gives at most 18 neighbors through each such point and 93 neighbors in total. Hence \(\sum(\lambda-5)(\lambda-6)\le135(93-210)+30\binom{33}2=45\). Each deficit below five costs at least twice its size. There are at most \(135\cdot21-5\binom{33}2+22=217\) saturated pairs. A point of degree \(r\) leaves \(496-15r\) pairs uncovered with it. Each block avoiding it contains at least three of those pairs by the bound 18, so \(3(135-r)\le6(496-15r)\), giving \(r\le29\). At least 21 points have degree 29, each requiring at least 13 saturated uncovered pairs. Each saturated pair misses just one point, giving at least 273 distinct saturated pairs, a contradiction.

### An integral flag count

1. **Source.** Apply the same lattice rule to one local integer.
2. **Target.** In a two-coloring of the complete graph, red degree \(d_i\) is the count of one rooted flag. The number \(M\) of monochromatic triangles equals \(\binom n3-\tfrac12\sum_i d_i(n-1-d_i)\), since each mixed triangle has two mixed corners.
3. **Calculation.** Completing squares gives
   \[
       8M=8\binom n3-n(n-1)^2+\sum_i(2d_i-(n-1))^2 .
   \]
   For even \(n\) the last terms are odd squares and contribute at least \(n\). At \(56\) this raises 6545 to 6552.
4. **Limit.** Red \(K_{28,28}\) gives \(2\binom{28}3=6552\). This is the familiar Goodman count. Its added term divided by \(\binom n3\) tends to zero. It gives no stronger limiting density. Nor does it resolve the separate \(K_{2,3}\)-free edge interval at order 56. That interval's upper proof is a separate geometric argument in the source.

### A squared kernel on the four-sphere

For ambient dimension five let \(P_0=1,\ P_1=x\) and
\[
 (k+3)P_{k+1}=(2k+3)xP_k-kP_{k-1}.
\]
Define \(\mathcal L_t\) as the supremum of \(F(1)/c_0\) for finite polynomials \(F=\sum c_kP_k\ge0\) on \([-1,1]\), \(c_0>0,\ c_k\le0\) for \(k>t\). Degrees are unbounded. The addition formula and design equations imply \(NF(1)\le\sum_{i,j}F(x_i\cdot x_j)\le c_0N^2\). Conversely, any positive measure of mass \(B\) containing a unit atom at 1 with moments zero for \(1\le k\le t\) and nonnegative thereafter gives \(F(1)\le\int F\le Bc_0\). The measure need not be a distance distribution.

1. **Source.** Convolve positive atoms with a normalized squared kernel of finite bandwidth.
2. **Target.** Use spherical averaging about the pole of an atom. For a pole of inner product \(x\) with the reference pole, the average of \(P_k\) of the new inner product at latitude \(z\) about that pole is \(P_k(x)P_k(z)\). This follows by projecting the addition formula onto the rotationally invariant line and evaluating at the pole. The latitude probability density is \(3(1-z^2)/4\).
3. **Calculation.** Let \(D=80,\ h_j=(2j+3)(j+2)(j+1)/6\),
   \[
    Z=\sum_{j=0}^{D} h_j(81-j)(84+j)P_j,\quad K=Z^2/\langle Z,Z\rangle,\quad
    b_k=\langle P_kZ,Z\rangle/\langle Z,Z\rangle .
   \]
   Orthogonality gives \(\langle P_j,P_j\rangle=1/h_j\). Use unit atoms at both endpoints **without smoothing**. Give the remaining symmetric measure mass \(m_0=71\). Solve successively for its first three moments \(m_i\) in \(y=x^2\) by \(\sum_i [y^i]P_{2j}(\sqrt y)m_i=-2/b_{2j}\) for \(j=1,2,3\). Set
   \[
     u=1/125,\quad v=(m_3-u m_2)/(m_2-u m_1),\quad
     A=(vm_1-m_2)/(u(v-u)),\quad B=(m_2-um_1)/(v(v-u)).
   \]
   The masses \(A,B,71-A-B\) at squared locations \(u,v,0\) are positive. Split each nonzero mass equally between signs. Convolve this part with \(K\). Including endpoints the even moments are \(2+b_{2j}\sum w_i P_{2j}(\sqrt{y_i})\). The first four are \(73,0,0,0\). The smallest through degree 160 after degree six occurs at ten and exceeds \(1/50\). Higher even moments equal 2 exactly and odd moments vanish.
4. **Limit.** No polynomial in this cone can certify 74 by ordinary rounding. The next argument determines the supremum itself and describes how to exceed the rounded answer with extra information.

### Exact all-degree optima

For a uniform tail estimate set \(p=P_k(x),\ q=P_{k-1}(x)\),
\[
 E_k=p^2-2xpq+q^2=(1-x^2)p^2+(xp-q)^2.
\]
Then \(E_{k+1}=(1-x^2)p^2+(k/(k+3))^2(xp-q)^2\le E_k\). Thus a finite check at interior atoms can control every later moment. This tail argument is independent of the finite-bandwidth test.

At strength five put unit masses at \(\pm1\) and mass 14 each at \(\pm1/\sqrt7\). At the positive interior atom \(P_2=P_4=-1/14,\ P_6,P_8>-1/14,\ E_8/(1-x^2)<1/196\). Hence the measure gives \(\mathcal L_5\le30\). The polynomial \((1+x)(7x^2-1)^2\) has value 72 at 1 and mean \(12/5\), so equality holds.

At strength seven let \(B\) be the positive root of \(B^2+5B-5600=0\). The Sturm sequence can be taken as \(X^2+5X-5600,\ 2X+5,\ 22425/4\). The variation drops from one to zero across the stated rational interval. Define
\[
 s=\frac{2(B-50)}{3(B-30)},\quad p=\frac{B-70}{21(B-30)},\quad
 H(y)=y^2-sy+p,\quad a=15/7-2s .
\]
The symbols here are local to this argument. We have \(a>1\) and \(H\) has two roots \(0<u<\mu<v<2/5\) by signs at \(0,\mu=(B/5-2)/(B-2),2/5\). A primal witness is
\[
 F(x)=(1+x)(a-x^2)H(x^2)^2 .
\]
It is nonnegative. Triangular expansion by the recurrence gives \(c_0>0,\ c_8=0,\ c_9,c_{10},c_{11}<0\) and \(F(1)=Bc_0\).

Take unit masses at \(\pm1\). Distribute \(B-2\) symmetrically at squared locations \(u,v\) in proportions \((v-\mu)/(v-u),(\mu-u)/(v-u)\). To compute any even moment, reduce \(P_{2j}(\sqrt y)\) modulo \(H\) to \(e+fy\). The result is \(2+(B-2)e+(B/5-2)f\). Moments 2, 4, 6 and 10 vanish. Those of orders 8, 12, 14, 16 and 18 exceed one. For the tail reduce \(E_{18}\), a polynomial in \(y\), to an affine remainder \(R\). At both \(y=0,2/5\) the verifier obtains \((B-2)^2R(y)<4(1-y)\). Affinity gives the inequality at both roots, so \(|P_k|<2/(B-2)\) there for all \(k\ge18\). The endpoint atoms cover the entire tail. All odd moments vanish by symmetry. This proves \(\mathcal L_7=B\) exactly.

Every coefficient test above uses rational pairs \(a+b\sqrt{897}\), with multiplication reduced by \(897\). For opposite signs compare \(a^2\) with \(897b^2\) after checking signs. Thus even the algebraic optimum needs only rational arithmetic. The unknown interior roots are never rounded or numerically evaluated.

### From harmonic moments to an integral lift

1. **Source.** Retain a discrete local statistic before averaging. Split a zero-excess case from a positive-excess case. Apply the adjacent-integer row literally to an integral matrix entry in the last step.
2. **Target.** The local statistics are ranks of homogeneous evaluations and signed line multiplicities. They require a set of distinct equal-weight points. The continuous dual measures above have no such obligation.
3. **Rank calculation.** The following argument supplies the missing structural input. It uses a tensor product rank inequality and a trace inequality in addition to the lattice row.

**Antipodality theorem.** Let \(d\ge4,\ s\ge2,\ D_r=\binom{r+s-1}s,\ D=D_d\). A spherical \((2s+1)\)-design in \(\mathbb R^d\) with
\[
                       N\le2D+d-1
\]
is antipodal.

*Proof below the endpoint.* Delete complete antipodal pairs, leaving \(U\) of projectively distinct points. If \(U\ne\varnothing\), choose a minimal nonempty \(C\subseteq U\) such that the span of the degree-\((s+1)\) columns \(w_i=x_i\otimes x_i^{\otimes s}\) on \(C\) meets the span on \(U\setminus C\) only at zero. The whole \(U\) is eligible. No proper nonempty subset of \(C\) splits off from the rest of \(C\), since the two spans for \(C\) and its exterior already form a direct sum.

Write \(h_j(T)\) for the dimension of the span of \(x_i^{\otimes j}\) on \(T\), and \(r=h_1(C),h=h_s(C),c=|C|\). Every degree-\((s+1)\) evaluation vector on \(C\) extends to a vector on \(U\) zero off \(C\), by extending linear functionals on the direct sum. Odd exactness, with paired terms canceling, makes this vector orthogonal to degree-\(s\) evaluations. Thus \(h+h_{s+1}(C)\le c\).

For degree \(s\) take a basis orthonormal for the uniform sphere measure. The evaluation matrix on all \(N\) points has column Gram matrix \(NI_D\) by degree-\(2s\) exactness. Each row has squared norm \(D\) by rotation invariance and integration. The submatrix on \(C\) therefore has squared singular values at most \(N\), rank \(h\) and trace of its Gram matrix \(Dc\). Hence \(Dc\le Nh\).

We prove \(h_{s+1}(C)\ge r+h-1\). Start with a singleton \(A\) and enlarge it until it exhausts \(C\). At each step choose a minimal nonempty \(B\subset C\setminus A\) such that a nonzero tensor \(T=\sum_{i\in B}t_iw_i\) lies in the span on \(A\). This is possible by the nonsplitting property. All \(t_i\ne0\). The images of these columns modulo the old span have exactly one relation up to scale. Otherwise a second relation with nonzero image sum in the old span would, by elimination of one coefficient, give a smaller such support, unless the resulting sum is zero. In the latter case there is a nonzero relation with sum zero already before projection. Subtracting a multiple of that relation from the original one eliminates a coefficient while preserving \(T\), again impossible. Thus the gain in \(h_{s+1}\) is \(|B|-1\).

Project the first tensor factor modulo the span of the \(x_i\) on \(A\). The resulting sum is zero. In matrices this is \(X'\operatorname{diag}(t_i)Y^\top=0\), where \(Y\) consists of the degree-\(s\) columns on \(B\). The two row spaces after weighting are orthogonal, so
\(\Delta h_1+h_s(B)\le |B|\). Meanwhile \(T\ne0\) forces an intersection of the degree-\(s\) spans on \(A,B\), by contraction with a linear functional in the first factor. Thus \(\Delta h_s\le h_s(B)-1\). Adding proves the induction.

Rank one is impossible since projective distinctness then gives \(c=1\) and \(h+h_{s+1}=2\). For \(r\ge2\) the resulting inequalities are
\[
       2h+r-1\le c,\qquad Dc\le Nh,\qquad
       D(r-1)\le(N-2D)h,\qquad h\le D_r.
       \tag{5}
\]
The ratio \(D_r/(r-1)\) is nondecreasing for \(r\ge2\), strictly increasing when \(s(r-1)>r\), by dividing successive terms. In particular its maximum at \(d\ge4\) is unique. Thus \(N\ge2D+d-1\).

*The endpoint.* Equality forces \(r=d,\ h=D,\ c=N,\ h_{s+1}(C)=D+d-1\). Every rank gain above is exact for any allowed order of growth. Reversing the two tensor factors in the projection argument shows that the two degree-one spans on \(A,B\) intersect in precisely one dimension too. Indeed \(\Delta h_s+h_1(B)\le |B|\) and \(\Delta h_1\le h_1(B)-1\), with equality in both.

Start the growth with any minimally dependent set of \(w_i\), taking one of its elements as the singleton and the rest as the first \(B\). Such sets exist because \(c>h_{s+1}\). When rank \(d\) is first reached, set \(a=h_1(A),b=h_1(B)\). Then \(a+b=d+1\). All subsequent added sets have rank one by the intersection equality, hence are singletons and add no degree-\(s\) rank. Therefore
\[
 D\le D_a+D_b-1.
\]
Strict convexity of the integer sequence \(D_j\) forces \(\min(a,b)=1\), since its successive differences increase for \(s\ge2\). We have \(a<d\), hence \(a=1,b=d\). This is the first step. It already spans all degree-\((s+1)\) columns because later singleton steps have zero gain. Consequently every minimally dependent set has size \(D+d\).

It follows that every \(D+d-1\) degree-\((s+1)\) columns are independent. Every \(D\) degree-\(s\) columns are independent as well. Otherwise a nonzero degree-\(s\) evaluation would vanish on \(D\) coordinates and, by orthogonality, give a dependence on the remaining \(D+d-1\). A nonzero linear form also vanishes on at most \(D-1\) points, since its \(s\)-th power is nonzero. Thus a product of nonzero forms of degrees 1 and \(s\) cannot vanish on the whole set, as \(2(D-1)<N\). If \(d\) linear columns were dependent, multiply a linear form vanishing on them by a nonzero degree-\(s\) form vanishing on \(D-1\) others. This gives a nonzero evaluation vanishing on \(D+d-1\) points, impossible since those columns span. Hence every \(d\) linear columns are independent.

Finally choose \(D-2\) points \(F\), and two sets \(G,G'\) of \(d-2\) points outside \(F\) differing in one point. The degree-\(s\) forms vanishing on \(F\) have a basis \(Q_1,Q_2\). Linear forms vanishing on \(G\) also form a two-dimensional space. The four products vanish on \(D+d-4\) independent evaluation coordinates, leaving a space of dimension at most three. A relation among them gives \(Q_1L_1+Q_2L_2=0\) on the set. The \(L_i\) are independent, since a rank-one relation would give a product vanishing everywhere, impossible by the zero counts. Repeat with \(G'\). The two linear pencils are distinct by independence on \(G\cup G'\). Thus \(L_1L'_2-L_2L'_1\) is a nonzero quadratic polynomial, since independent linear forms are coprime. At every point outside \(F\) at least one \(Q_i\) is nonzero by degree-\(s\) independence. The determinant therefore vanishes on at least \(D\) points. Multiplication by any nonzero form of degree \(s-2\) contradicts independence of \(D\) degree-\(s\) columns. This excludes the unpaired endpoint and proves the theorem.

4. **Cardinality and arithmetic obstruction.** For \(d=5,s=3\), the polynomial witness forces \(N\ge73\), while (5) forces antipodality at 73. Thus \(N\ge74\). For \(s=2\), every size 30 through 33 must be antipodal. Only 15 and 16 lines remain to test.

Take one unit representative \(v_i\) per line, \(P_i=(v_iv_i^\top-I/5)/\sqrt{4/5}\). These unit vectors in the 14-dimensional traceless symmetric matrices are centered and tight. Indeed \(\sum v_iv_i^\top=(m/5)I\) for \(m\) lines and, for traceless symmetric \(T\), the mean of \((v_i^\top T v_i)^2\) is \(2\operatorname{tr}(T^2)/35\) by fourth moments. Thus \(H=(14/m)\operatorname{Gram}(P)\) is a projection and \(H\mathbf1=0\).

For \(m=15\) its complement is \(J/15\), giving off-diagonal squared inner products \(1/7\). For \(m=16\), \(I-J/16-H\) is a rank-one projection of diagonal \(1/16\), hence \(\epsilon\epsilon^\top/16\) for signs with zero sum. The two classes have eight lines each. Each class is tight since both \(\mathbf1\) and \(\epsilon\) annihilate the projector columns. Within either class the squared inner product is \(1/5-(4/5)(2/14)=3/35\).

For either the full 15 lines or a class of eight, write its ordinary Gram matrix as \(G=I+\sqrt y\,S\), where \(S\) has zero diagonal and integral sign entries off the diagonal. If its size is \(L\), then \(G^2=(L/5)G\), so \(z=|(S^2)_{ij}|\) satisfies \(z^2=(L/5-2)^2/y\) for \(i\ne j\). The values are 7 and \(28/15\). The first requires \(2<z<3\), the second \(1<z<2\). Both violate the adjacent-integer row. Hence \(N\ge34\).

**Prior comparisons.** The source lower bounds of 32 and 73 are strictly improved in this replay. [Reznick's nonexistence result](https://experts.illinois.edu/en/publications/some-constructions-of-spherical-5-designs/) already rules out 16 antipodal pairs. [Theorem 1.3 on near-tight designs](https://borowiecki.dev/pdf/2612.03094#page=7) gives antipodality through excess \(s+1\) in these dimensions. [Earlier odd-cardinality bounds](https://pure.tue.nl/ws/portalfiles/portal/2152866/200210490.pdf#page=81) already exclude 73 for strength seven, and [Boyvalenkov and Nikova, Table 2](https://www.math.bas.bg/infres/MathBalk/MB-12/MB-12-151-160.pdf#page=7) give the rounded polynomial bound 73. We therefore assign no new cardinality record. The uniform range \(d-1\) above extends the stated \(s+1\) criterion when \(d>s+2\). The exact cone optimum also explains why adding degree to that scalar program cannot give the parity gain.

## Audit, reproduction and proof boundary

The [extracted data](witnesses.json), [degree-23 packing example](gaussian.json) and [new coefficient arrays](coefficients.json) are sufficient for portable arithmetic replay. The packing example in dimension eight checks the Laguerre recurrence, sign reversal in odd degrees, both complete ray identities, the values \(P(0)=Q(0)=1\), and the exact density \((s_0/8)^4/24\). It is a verification example without a new packing claim.

The exact verifier works independently of the sibling search and verification programs. It uses integers, fractions, integer square root and pairs of fractions for the indicated real quadratic field. The [three-run receipt](R4.txt) records identical standard output with no diagnostic output. Each mode rejects 1,440 proof, comparison and parser mutations and 5,800 serialization changes. The latter include every scalar token and field name of the three pinned inputs. Digest rejection is counted separately because a modified certificate can remain mathematically valid. The tests cover all source and improved bivariate coefficient entries, ray weights, atomic signs and moment caps, omitted or misordered endpoints, radical comparisons, signed shadow coefficients, integer floors, rank limits and every covering weight.

The [replay runner](run_r4.py) verifies [the manifest](SHA256SUMS) before and after the three modes. The manifest excludes itself.

The [formal development](UniversalPositivityDual.lean) contains 32 theorems and imports only `Init`. It passed version 4.37.1 with warnings treated as errors and a measured peak child resident size of 382,664 KiB. The [guarded check](check_formal.sh) fixes the requested version, single worker, memory option and warning policy. See [the check receipt](formal_receipt.txt). The following boundaries are important for interpreting a successful check.

| Declarations | Formal consequence | Supplied input |
|---|---|---|
| `Row`, `sound`, `weak`, `universalQuotientSplit`, `two_branch` | Sums, products, weighted inequalities, signed equalities, covered branches | Branch coverage and exact gap identities |
| `residue`, `lattice_variance`, `support_cap`, `subspace_sections`, `family_threshold`, `isqrt_ceiling` | Lattice inequality, square completion, section sign and strict integer rounding | Incidence identity, maximum support estimate and polynomial coefficients |
| `covering`, `cover_binary` | A dual bound and its length-27 floor | Validated radial rows and cancellation |
| `sos_ok`, `ray_sign`, `cohn_elkies` | Signs of half-line square decompositions and the packing comparison for finite aggregates | Transform, Poisson balance and any passage to limits |
| `spherical_design`, `energy_step`, `energy_tail`, `design_five_rank`, `design_seven_rank`, `seidel_gap`, `s4_five`, `s4_seven` | Moment inequality, infinite recurrence tail and integer contradictions | Harmonic identities, tensor rank and Gram calculations |
| `circle_square`, `cutoff`, `sturm_path` | Circle square positivity, vanishing of a finite autocorrelation beyond support, and nonnegativity of a tridiagonal quadratic form | Circle chart and positive Sturm pivots with a nonnegative final pivot |
| `sturm_sign`, `band`, `landau_all_degrees`, `landau_interval` | Root-exclusion interface, all-degree cap and interpolation between endpoints | Variation drop and intermediate-value property, positive pairing, cutoff and endpoint data |

The theorem is a soundness result for certificates. The development does not formalize general real analysis, finite-field geometry, Sturm's root-count theorem, every source table, or an implication from a fractional measure to a configuration. The analytic and combinatorial proofs above bridge the stated hypotheses. Exact computation discharges the finite identities and signs. The full source construction searches, design boxes, prime audit and frame identities were not rerun here.
