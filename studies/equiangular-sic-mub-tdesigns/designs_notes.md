# Spherical cubature certificates

## Five strictly smaller constructions on the two-sphere

Each row gives a certified equal-weight design on the unit sphere in three real dimensions. The two reference columns are numerical configurations from [Gräf’s Chebyshev-type quadratures](https://www-user.tu-chemnitz.de/~potts/workgroup/graef/quadrature/index.php.en) and [Womersley’s symmetric designs](https://web.maths.unsw.edu.au/~rsw/Sphere/EffSphDes/ss.html). Both live tables were checked. The N1 tags describe strict improvements over the listed configurations. At strength 47 the comparison uses Womersley alone because Gräf omits this row. Global priority and optimality remain unproved.

| Tag | Strength | Gräf | Womersley | Certified size | Rotation order | Generators | Equations | Radius | Upper bound on contraction test |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| N1 | 23 | 278 | 278 | 276 | 3 | 46 | 137 | 10⁻³⁰ | 14319 / 62500000000000000 |
| N1 | 27 | 380 | 380 | 378 | 3 | 63 | 188 | 10⁻³⁰ | 6344961 / 125000000000000000 |
| N1 | 35 | 632 | 632 | 630 | 5 | 63 | 188 | 10⁻⁴⁰ | 823 / 500000000000000000 |
| N1 | 39 | 782 | 782 | 780 | 5 | 78 | 233 | 10⁻⁴⁰ | 1157349 / 1000000000000000000 |
| N1 | 47 | unlisted | 1130 | 1128 | 3 | 188 | 563 | 10⁻⁴⁶ | 12366353 / 250000000000000000 |

The five sizes are all \(t(t+1)/2\). The input boxes begin at the corresponding strength fields in `results/design_boxes.json:896`, `:1139`, `:1467`, `:1795`, and `:2564`. The rounded-up rational bounds are in `results/design_certificates.json:133` through `:187` and at `:215`. See also `results/design_index.csv:12` through `:15` and at `:18`.

The search used numerical least squares for the symmetry-invariant spherical harmonic equations, then Newton refinement. These calculations only supplied candidate boxes. Verification reads each center as a vector of integers divided by its recorded denominator. The exact witness is the unique zero on the given slice inside the rational box. The center is generally off the sphere.

### Orbit and equations

Use \(w=x+iy\) and a primitive \(h\)-th root of unity \(\zeta\), with \(h=3\) or \(5\). Include all \(\pm(\zeta^j w,z)\) for each generator, \(0\le j<h\). The intervals for absolute heights are disjoint and contained in \((0,1)\), which proves distinctness. Odd monomials cancel under inversion. Rotation kills \(w^p\bar w^q z^r\) unless \(h\mid p-q\). Reducing by \(w\bar w=1-z^2\) leaves even powers of \(z\), whose means are \(1/(2a+1)\) in degree \(2a\), plus real and imaginary parts of \(w^m z^{k-m}\) for positive multiples \(m\) of \(h\) and even \(k\le t\). Every such nonzero Fourier mode has zero spherical mean. The code gives the expanded polynomials in `verify_spherical_tdesign_exact.py:36`, evaluates them and their derivatives using Gaussian integer powers at line 569, checks separation at line 103 and adds one unit-norm equation per generator at line 165. No numerical evaluation of the roots of unity enters the proof.

### Exact interval argument

Fix the zero-based flattened coordinates listed in `frozen` at their centers. Write \(F\) for the square system, \(u\) for the free center, \(r\) for its infinity-norm radius, and \(m\) for the number of free variables. The entire box is in the unit cube. A degree-\(k\) monomial has Hessian with sum of absolute entries at most \(k(k-1)\) there. The verifier multiplies by the sum of coefficient magnitudes and the generator count and takes the maximum \(H\) across all equations, including the norm rows. It follows that \(\|DF(v)-DF(u)\|_\infty\le Hr\) on the box.

For binary scale \(S\), form the integer matrix \(J=\lfloor SDF(u)\rfloor\) entrywise. Truncated elimination merely proposes a matrix \(C=A/S\). The verifier independently calculates the following rational bounds at `verify_spherical_tdesign_exact.py:138`.

\[
q=\|I-CJ/S\|_\infty + \|C\|_\infty(m/S+Hr),\qquad
\eta=\|C\|_\infty\|F(u)\|_\infty.
\]

All products, residuals and comparisons are exact. The inequality \(q+\eta/r<1\) gives a contraction \(v\mapsto v-CF(v)\) strictly into the box. The bound \(q<1\) forces both \(C\) and \(DF(v)\) to be nonsingular, so the fixed point is an exact solution. Invertibility also isolates the solution on the chosen slice of the rational polynomial system.

## Other certificates

- **N0** on \(S^2\). The tetrahedral designs have \((t,N)=(8,36),(10,60),(12,84),(14,108),(16,144),(17,156),(18,180)\). The cyclic designs with inversion give \((15,120),(19,192),(21,234)\). These cardinalities match Gräf’s numerical table (see line 5). [Hardin and Sloane](https://neilsloane.com/sphdesigns/) list several of the smaller tetrahedral cases as numerical. The verifier reduces cyclic sums of monomials modulo \(z^2=1-x^2-y^2\) and uses rational elimination to select independent tetrahedral equations at line 66.
- **N0** on \(S^3,S^4,S^5\). Strength four with \(N=20,29,27\), respectively, matches [Hardin and Sloane’s minimum listed sizes](https://neilsloane.com/doc/spher.pdf). Their discussion of the 29-point case gives numerical evidence. The new box independently proves existence, with no claim of first proof. In the 29-point case the verified 133-by-133 Jacobian minor among 145 coordinates gives local dimension 12 for the labeled solution manifold. Isotropy of the second moment implies spanning, so quotienting by the 10-dimensional orthogonal group leaves dimension two. The 27-point Schläfli configuration is tight by the degree-four bound \(d(d+3)/2\). A scalar interval Newton step isolates its common \(\sqrt3\) and an exact metric checks every tensor degree at lines 294 and 211. Its coordinates are the recorded integer rows multiplied in the first five components by \(\sqrt3\), then divided throughout by four.
- **N0** for 37 root systems and related shells, including the 120-point 600-cell of strength 11, 48-point normalized \(F_4\) roots and 240-point \(E_8\) roots both of strength 7, and 56-point Gosset design of strength 5. Lines 211–338 use the fact that the squared distance between the empirical and spherical moment tensors of degree \(k\) equals the mean of the \(k\)-th powers of pairwise inner products minus the sphere mean of \(x_1^k\). This follows by expanding the square and using rotation invariance. All points are normalized and the span dimension is checked for embedded shells. The golden-ratio cases use \(\phi^2=1+\phi\).
- **N0** for every ambient \(3\le d\le48\). One equal-weight signed-permutation orbit and one positive weighted formula of strength 7 per dimension appear at lines 342–441. For the single orbit, take positive square roots of the three certified squared coordinates with the indicated multiplicities, append any zeros, and take all distinct signed permutations. For weighted rules, orbit \(k\) uses \(k\) nonzero entries of magnitude \(1/\sqrt{k}\). Sign averaging removes odd powers. Symmetric polynomials of degree at most three in the squares reduce on the sphere to the span of \(1,p_2,p_3\), where \(p_j=\sum_i x_i^{2j}\). Their means are \(1,3/(d+2),15/((d+2)(d+4))\). The 24-point McLaren design retains only determinant-positive permutations with signs from the 48-point orbit in dimension three. The extra odd terms vanish by alternation below degree nine.
- **OBSTRUCTION** on \(S^4\). Four equally populated parallel layers cannot give a strength-four design, including four seven-point rings for a 28-point attempt. Newton’s identities force the four heights to be the roots of \(X^4-2X^2/5-1/175\), which has only two real roots. See line 444. This does not exclude general 28-point configurations.

Run `python3 -I -B verify_spherical_tdesign_exact.py --mutations` to check all certificates and 187 negative cases. This includes 17 one-unit edits to pinned inputs, mathematical checks on dimensions, node collisions, radii, moments, weights, singularity and inclusion, a failed latitude threshold, and six edits to the regenerated summaries. The same command accepts `--generate` to rewrite both summaries from the preserved input boxes.

## OBSTRUCTION for the order-11 search at strength 43

An antipodal rule consisting of 43 free orbits of 22 points under order-11 rotations and inversion would give 43 equal-weight samples of \(u=z^2\) integrating every polynomial through degree 21 with moments \(E[u^j]=1/(2j+1)\). In fact at least 65 such equal-weight samples are required. For \(a=247/250\), let \(P\) be the reproducing kernel through degree 10 evaluated at \(a\) for this measure. The integer and rational check at `verify_spherical_tdesign_exact.py:606` derives its coefficients and proves three inequalities. The certificate is in `results/design_certificates.json:230`. The same computation can be reproduced independently below.

```python
from fractions import Fraction as Q
from math import comb
a = Q(247, 250)
rows = [[Q((-1)**(i-j)*comb(2*i, i-j)*comb(2*i+2*j, 2*i), 4**i)
         for j in range(i+1)] for i in range(11)]
y = [sum(c*a**j for j, c in enumerate(row)) for row in rows]
p = [sum((4*i+1)*rows[i][j]*y[i] for i in range(j, 11)) for j in range(11)]
shift = [sum(p[i]*comb(i, j)*a**(i-j) for i in range(j, 11)) for j in range(11)]
s = [sum(x*y/(2*(i+j+k)+1) for i, x in enumerate(p) for j, y in enumerate(p))
     for k in (0, 1)]
if min(shift) <= 0 or s[1] <= a*s[0] or shift[0]**2 <= 64*s[0]:
    raise ValueError('height test failed')
```

Indeed \(E[(u-a)P^2]>0\) forces a sample with \(u>a\). All coefficients in powers of \(u-a\) are positive, so this sample contributes more than \(64 E[P^2]\) to the sum of squares. The conclusion excludes this 946-point orbit decomposition only. It leaves general strength-43 existence at that size open.
