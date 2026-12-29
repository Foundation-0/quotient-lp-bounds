# Equal-weight designs and obstructions on the three- and four-spheres

The certificates in [higher.json](results/higher.json) prove existence at **ten strictly smaller sizes than the located same-strength tables**. Seven are on \(S^3\) and three on \(S^4\). Five more \(S^3\) cases improve the size supplied by the next listed higher strength. They are marked separately as N1* and excluded from the ten. The comparisons concern specific public tables. They establish neither worldwide priority nor minimality.

## Comparisons

The lower column is an unconditional OBSTRUCTION to every smaller size, without symmetry assumptions. The remaining numeric columns give the new size and the published comparators. A blank means that no row at this strength was used. N0 identifies a matching size. The [Gräf table](https://www-user.tu-chemnitz.de/~potts/workgroup/graef/quadrature/index.php.en) lists equal-weight rules on \(SO(3)\). Its degree \(k\) and size \(M\) become strength \(2k+1\) and size \(2M\) on \(S^3\) by taking both quaternion lifts. Only the Chebyshev rows qualify. A parenthesis gives the actual higher strength of an inherited comparator. W uses the smallest [Womersley three-sphere](https://web.maths.unsw.edu.au/~rsw/Sphere/EffSphDes/S3SD.html) regular or numerical entry. EW doubles the equal-norm column of [Elzenaar and Waldron, Table 1](https://arxiv.org/pdf/2405.19353) at projective order \((t-1)/2\). The weighted column does not enter the comparison.

| \(S^3\) strength | Lower | Certified | W | Gräf | EW | Tag | Orbit family | Generators |
|---:|---:|---:|---:|---:|---:|:---|:---|---:|
| 7 | 42 | 48 | 48 | 48 | 48 | N0 | normalized \(F_4\) | |
| 9 | 74 | 114 | 114 | 114 | 114 | N0 | C(2,1) | 57 |
| 11 | 120 | 120 | 120 | 120 | 120 | N0 | \(H_4\) | |
| 13 | 184 | 308 | 308 | 308 | 308 | N0 | C(22,5) | 14 |
| 15 | 267 | 336 | 458 | 336 | 458 | N0 | O(7) | 1 |
| 17 | 371 | 600 | 650 | 624 | | N1 | T(5) | 5 |
| 19 | 500 | | 890 | 720 | | | | |
| 21 | 655 | 1176 | 1184 | | | N1 | P(6,1) | 98 |
| 23 | 840 | | 1538 | 1344 | | | | |
| 25 | 1058 | 1932 | 1954 | | | N1 | P(7,3) | 46 |
| 27 | 1309 | 2310 | 2440 | 2352 | | N1 | P(7,5) | 33 |
| 29 | 1597 | | 3000 | 2520 | | | | |
| 31 | 1926 | 3456 | 3642 | 3552 | | N1 | O(8) | 9 |
| 33 | 2296 | 4416 | | 5040 (35) | | N1* | T(8) | 23 |
| 35 | 2712 | 4968 | | 5040 | | N1 | T(9) | 23 |
| 37 | 3175 | 6000 | | 6600 (39) | | N1* | T(10) | 25 |
| 39 | 3687 | | | 6600 | | | | |
| 41 | 4252 | 7920 | | 11760 (47) | | N1* | O(11) | 15 |
| 43 | 4874 | 8976 | | 11760 (47) | | N1* | O(11) | 17 |
| 45 | 5551 | 10944 | | 11760 (47) | | N1* | O(12) | 19 |
| 47 | 6291 | 11520 | | 11760 | | N1 | O(12) | 20 |

For the four-sphere W uses [Womersley's higher-dimensional table](https://web.maths.unsw.edu.au/~rsw/Sphere/EffSphDes/SdSD.html). At strength 13, the published 458-line equal-norm example makes the comparison stricter than the nonsymmetric 1053-point row.

| \(S^4\) strength | Lower | Certified | W | EW | Tag | Orbit family | Generators |
|---:|---:|---:|---:|---:|:---|:---|---:|
| 5 | 32 | 40 | 40 | 40 | N0 | C(5,2) | 4 |
| 7 | 73 | 110 | 110 | 110 | N0 | C(5,2) | 11 |
| 9 | 150 | 250 | 252 | 252 | N1 | C(5,2) | 25 |
| 11 | 280 | 504 | 506 | 506 | N1 | C(9,2) | 28 |
| 13 | 481 | 896 | 1053 | 916 | N1 | C(7,1) | 64 |

The 48- and 120-point three-sphere examples are also in [Sloane, Hardin and Cara, Table 1](https://dl.icdst.org/pdfs/files/c83508c41195e37dbd6c238755743f0c.pdf). [Hughes and Waldron, Table 1](https://www.math.auckland.ac.nz/~waldron/Preprints/Numerical-t-designs/numerical-t-designs.pdf) gives 20 equal-norm lines in dimension five at projective order two and 60 in dimension four at order five. [Bannai and Bannai](https://www.math.unipd.it/~alvise/PHD_2024/LEZIONI/SPHERE/PDF/BANNAI%20Survey.pdf) and the [numerical survey](https://arxiv.org/pdf/2601.11963) discuss the 600-cell and the Fisher bounds. These historical matches carry no novelty claim.

## Why the orbit equations suffice

Use the uniform probability measure. Write a point as \((u,v)\in\mathbb C^2\), adding a real coordinate \(z\) on \(S^4\). Store each complex number as its real and imaginary parts, in that order. Every orbit is closed under the antipodal map.

* C(h,w) uses \((u,v)\mapsto(\zeta u,\zeta^w v)\) for \(\zeta=e^{2\pi i/h}\). On \(S^3\), \(h\) is even and \(w\) odd. On \(S^4\), keep \(z\) fixed under this rotation and include both signs of the entire vector. The orbit sizes are \(h\) and \(2h\).
* P(h,k), encoded by \(w=-k\), uses common phase of order \(2h\) and opposite phases of order \(2k\). Their intersection has order two, so the size is \(2hk\). Both complex coordinates are nonzero. The verifier separates different C or P generators by their squared first radii. A nonzero height distinguishes the two signs on \(S^4\).
* For each monomial let \(a,b\) denote the holomorphic exponents less the antiholomorphic ones in the two coordinates. C requires \(a+wb\equiv0\pmod h\). P requires \(2h\mid a+b\) and \(2k\mid a-b\). Cancel pairs with \(v\bar v=1-u\bar u-z^2\), omitting \(z\) in dimension four. Keep the real and imaginary parts of the remaining nonconstant modes, taking just one of each conjugate pair. Their means vanish by separate circle rotations. The zero mode is \(|u|^{2i}z^l\), with even \(l\). Gaussian radial integration gives mean
\[
\frac{2^i i! (l-1)!!}{d(d+2)\cdots(d+2i+l-2)}
\]
in ambient dimension \(d\), with empty products equal to one.

For T(h) and O(h) write
\[
Q=\begin{pmatrix}u&-\bar v\\v&\bar u\end{pmatrix}.
\]
Use left multiplication by the binary tetrahedral or octahedral group and right multiplication by a diagonal matrix giving the first column a common phase of order \(2h\). These are Hopf fibers. The two groups share the central sign. The orbit sizes are \(24h\) and \(48h\). To prove disjointness compare the complex determinant of \(g x_i,x_j\) for every left group element \(g\) and generator pair. Omit only \(i=j\) with central \(g\). The verifier uses primitive integer quaternions of norm at most two before normalization. The determinant varies by at most \(32r\) under coordinate perturbations bounded by \(r\), by bilinearity and the unit-disk checks. Strict separation leaves only the stated central overlap.

For each degree-\(m\) binary form \(f\), use the coefficients of \(f(Q(X,Y)^T)\). These coefficients span all homogeneous polynomials in the point coordinates modulo multiples of \(|u|^2+|v|^2\). Indeed, in the polynomial ring with formal conjugates, substitute \(\bar v=-uW,\bar u=vW\). For \(f=U^a V^{m-a}\), the coefficient of \(X^jY^{m-j}\) becomes \(\binom mj u^a v^{m-a} W^{m-j}\). The \((m+1)^2\) images are independent and equal the dimension of that quotient in degree \(m\). On the sphere the discarded multiples reduce to lower degrees. For \(m>0\) the sphere average is zero. Left or right multiplication preserves uniform measure, and a homogeneous holomorphic form invariant under all of \(SU(2)\) must vanish by transitivity and common phase scaling on the unit sphere.

Averaging on the left therefore requires only invariant forms. The verifier constructs the finite groups and tests invariance of every proposed form on all generators by polynomial interpolation. Distinct vanishing orders at \(U=0\) prove independence. The dimension equals the trace of the group averaging projection. For eigenvalues \(\lambda,\lambda^{-1}\) the trace on degree \(m\) is \(\sum_{a=0}^m\lambda^{2a-m}\). Its even-degree recurrence uses \(\lambda^2+\lambda^{-2}=4\operatorname{Re}(g)^2-2\) for a normalized quaternion. This dimension check proves completeness without an assumption on generators of invariant rings. Right averaging leaves \(2j-m\equiv0\pmod{2h}\). Every chosen form has real coefficients and satisfies \(f(-V,U)=f(U,V)\). The coefficients at \(j\) and \(m-j\) are conjugates up to \((-1)^j\), so the middle term contributes just its real or imaginary component according to parity.

For the two finite shells, normalized binary octahedral elements give \(F_4\). To the 24 binary tetrahedral elements add the 96 even permutations with independent signs of \((0,1,\phi,\phi-1)/2\), where \(\phi^2=\phi+1\), to obtain \(H_4\). Reflection closure and all even monomials of total degree \(t-1\) are checked directly. Lower even degrees follow by multiplication by powers of the unit norm squared.

## Box proof

Each center has denominator \(D=2^{280}\). Freeze the listed zero-based coordinates of the flattened generator array and use radius \(r=2^{-136}\) on every other coordinate. Add one squared-norm equation per generator. With \(n\) generators, a degree-\(k\) mode of coefficient absolute sum \(W\) has Hessian entrywise absolute sum at most \(4nk(k-1)W\) on the box. Each linear factor has coefficient one-norm at most two and modulus at most one there. Take \(H\) as the maximum of these bounds and \(2d\).

The checker floors each component of a complex product to denominator \(D\). Its error is below \(2/D\) in modulus. Repeated multiplication by an exact variable gives power error at most \(2e/D\) in exponent \(e\). Accumulating powers has error at most \(6k/D\), since intermediate products have modulus at most two and every new nonconstant power costs at most \((4e+2)/D\). Thus \(6nkW/D\) covers a complete mode's rounding error. For derivatives, multiply terms by their exponents, then divide by the corresponding variable, combining conjugate terms by the chain rule. Every divisor has modulus at least \(2^{-16}\) at the center. The error per entry before rescaling is at most \((6k^2W 2^{16}+1)/D\), checked to be at most \(1/S\) for \(S=2^{96}\). One more floor gives the integer matrix \(J\) with \(J/S\) within \(2/S\) entrywise of the true center Jacobian.

Truncated elimination proposes \(A/S\). For \(m\) equations and a rigorous upper bound \(E\) on the center residual, direct integer products establish
\[
q=\|I-AJ/S^2\|_\infty+\|A/S\|_\infty(2m/S+Hr),\qquad
\eta=\|A/S\|_\infty E,\qquad q+\eta/r<1.
\]
The map \(x\mapsto x-(A/S)F(x)\) contracts strictly into the box. The derivative bound forces the square preconditioner to be invertible. Hence its unique fixed point is a zero on the chosen slice. The largest rounded upper bound on \(q\) is \(572/10^{18}\) and every \(\eta/r\) is at most \(1/10^{18}\).

## Lower bounds

Each Delsarte certificate encodes \(F=\sum c_k P_k\), where \(P_k\) is the normalized Gegenbauer polynomial for ambient dimension \(d\), with \(P_k(1)=1\). The spherical harmonic addition formula gives \(\sum_{x,y}P_k(x\cdot y)\ge0\) as a sum of squares, zero for \(1\le k\le t\). The checker proves \(c_0>0\), \(c_k\le0\) for \(k>t\) and \(F\ge0\) on the entire interval by rational Bernstein subdivision. Hence \(NF(1)\le\sum_{x,y}F(x\cdot y)\le c_0 N^2\). The 25 resulting bounds exceed the odd-strength dimension bound \(2\binom{d-1+\lfloor t/2\rfloor}{d-1}\). At strength eleven on \(S^3\) the lower and upper counts both equal 120, recovering the known minimum.

For strength five on \(S^4\), fix a node and let \(x\) denote its inner product with a variable point. Both \(g=(7x^2-1)^2\) and \(p=(1+x)g\) have mean \(12/5\). The diagonal contribution to \(p\) gives \(N\ge30\). For \(N=30,31\), removing the diagonal and taking the \(g\)-weighted mean gives a neighbor with
\[
x\le-a,\qquad a=1-\frac{12N/5-72}{12N/5-36}.
\]
Two such neighbors have inner product at least \(b=2a^2-1>1/\sqrt7\). Since \(p\) increases there and \(p(b)>12N/5-72\), this is impossible. The unique-neighbor relation pairs the points, excluding 31. For 30 this gives antipodal pairs and all remaining inner products have square \(1/7\). The Gram matrix \(G\) of 15 representatives satisfies \(G^2=3G\) by the second moment. The integral matrix \(U=\sqrt7(G-I)\) would satisfy \(U^2=14I+\sqrt7 U\), impossible on the off-diagonal. Thus \(N\ge32\).

## Replay and sources

Run `python3 -I -B verify_higher_spheres_sic_exact.py --mutations` from the package directory. The higher-sphere checks reject 159 mutations. Two further tests exercise the [axial height obstruction](S2.md), followed by the separate SIC tests. The optional search scripts in `search/higher` use numerical least squares, high-precision correction and linear programming solely for discovery. Running `python3 -B rediscover.py` from a fresh copy of that directory uses NumPy, SciPy and gmpy2. Its output stays in `tmp`. A clean run with Python 3.13.18, NumPy 2.6.0, SciPy 1.18.1 and gmpy2 2.3.2 reproduced `higher.json` byte for byte. Approximate search trajectories may vary across installations. The exact checker uses only the standard library and does not import search code.

The following are response-body hashes and completion times in UTC on 2026-12-29. Each link identifies the exact retrieval URL.

| Source | UTC | SHA-256 |
|---|---|---|
| [Womersley, three-sphere](https://web.maths.unsw.edu.au/~rsw/Sphere/EffSphDes/S3SD.html) | 20:41:19 | `987fcea7bdb9fb94e0b3644da6b022639cb24209b186d23d3da8c97faf79035d` |
| [Gräf](https://www-user.tu-chemnitz.de/~potts/workgroup/graef/quadrature/index.php.en) | 20:41:21 | `e03cbf8e7b528c69adae13d05a7dea05966bac3f22ec94d36f797a21fbd4f67e` |
| [Womersley, higher dimensions](https://web.maths.unsw.edu.au/~rsw/Sphere/EffSphDes/SdSD.html) | 20:41:46 | `b7ad03ac79e11d4267e2dd51bb4e8d4459807b4ba37958f0820a836e118b6056` |
| [Hughes and Waldron](https://www.math.auckland.ac.nz/~waldron/Preprints/Numerical-t-designs/numerical-t-designs.pdf) | 20:42:20 | `44ffab16201fa284997f0fda9a2f24890792325d59a505f18fd185dff4d0d83b` |
| [Elzenaar and Waldron](https://arxiv.org/pdf/2405.19353) | 20:43:11 | `8124682944a7166562616c42797b6a951b2408284c85493909cac5a2899ac065` |
| [Sloane, Hardin and Cara](https://dl.icdst.org/pdfs/files/c83508c41195e37dbd6c238755743f0c.pdf) | 20:54:24 | `7930ba8026ab34443426ee52c6bc478e1656a31adc78dca60ef7d5d6a1c6d46b` |
| [Bannai and Bannai](https://www.math.unipd.it/~alvise/PHD_2024/LEZIONI/SPHERE/PDF/BANNAI%20Survey.pdf) | 20:54:51 | `622db15bd07e25ef33a4dc5eee69180a2390201a86ae5eb515805c840f5fb456` |
| [Numerical survey](https://arxiv.org/pdf/2601.11963) | 20:54:51 | `4bd2be2261b528dd234abbbb24e21a7d7cf9aa016adf7719bb252b89755a44d8` |
