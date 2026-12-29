# Five exact Weyl-Heisenberg SIC certificates

All five results are **N0**. These dimensions occur in [Appleby, Bengtsson, Grassl, Harrison and McConnell, Section IX and Table III](https://arxiv.org/pdf/2112.05552). The 52-dimensional construction follows [Bengtsson, Grassl and McConnell, Section 6](https://arxiv.org/pdf/2403.02872). The checks establish algebraic identities and unit degrees. They make no priority claim, identify no full ray class field and assume no analytic Stark conjecture.

| Dimension | Rays | Real base field generators | Normal basis group | Phase unit degree over the rationals | Residue data |
|---:|---:|---|---|---:|---|
|39|1,521|√2, √5|C₄ × C₂|32|(31,8,6,6), (31,8,25,1)|
|52|2,704|√53|C₁₂|24|(11,3,1)|
|67|4,489|√17|C₂₂|44|(13,2,3)|
|103|10,609|√2, √13|C₃₄|136|(103,38,61,27)|
|199|39,601|√2|C₂₂|44|(17,6,19)|

## How to read the field tables

In each `results/sic*.json`, write the real base as \(K\), using the positive square roots above. Coefficient lists use the basis 1, first generator, then the second generator and the product when present. Let \(z_i\) be basis vectors indexed by the indicated group \(G\) of order \(n\), with the cyclic groups written additively. For 39 use the index \(a+4b\) for \((a,b)\) in \(C_4\times C_2\). Translation \(\sigma_j\) sends \(z_i\) to \(z_{i+j}\). The row `products[j]` divided by `denominator` gives \(z_0 z_j\) in this basis. Complete missing cyclic rows by commutativity and translate to obtain every product.

The verifier checks associativity on basis triples, reducing by translation. It finds a nonzero \(t\in K\) such that multiplication by \(\sum_i z_i\) is scalar \(t\), giving the identity element. For packed dot products the absolute sum of the input coefficients times an upper bound on a matrix entry must lie below half the radix. The bound uses the maximum absolute table coefficient multiplied by \(\max(26,S)\), with \(S\) the recorded radicand. Larger vectors use direct sums.

Each residue tuple gives a prime, simple residues of the listed generators and a translation index. At this place the tables have integral coefficients, the unit is defined, and the verifier checks that the prime power map on \(z_0\) is the indicated translation. By covariance this holds on the entire basis. Thus Frobenius is bijective, and the algebra after reduction has no nilpotents.

To see why this proves a field even in dimension 39, embed \(K\) in the corresponding adic field by lifting the simple roots. Any nonzero nilpotent in the original algebra could be rescaled by a power of the prime to have nonzero reduction, a contradiction. An idempotent must be integral here, since clearing a positive denominator valuation would likewise give a nonzero square-zero reduction. Its reduction is fixed by Frobenius. The difference \(w\) between that idempotent and its translate satisfies \(w^3=w\) by commutativity. Since it reduces to zero, successive cubing forces it to vanish. The tested translations generate \(G\), so all idempotents are invariant and therefore scalar. A finite-dimensional reduced commutative algebra over a field is a product of fields. The absence of nontrivial idempotents leaves a single field. The \(n\) translations give its complete Galois group over \(K\).

## Complex place and minimal degree

Write \(\rho=2+\sqrt{d+1}\) and let \(c=\rho\) for odd dimensions, \(c=1\) for 52. Put \(U=-z_0^2/c\). The table gives \(z_0 z_{n/2}=c\). The verifier checks that the translated squares are distinct and recovers the minimal polynomial \(H\) of \(U\) over \(K\) by Newton identities, since every basis vector has trace \(t\). Its coefficients have trivial common stabilizer among the sign changes of the base generators. Consequently the distinct conjugate polynomials are pairwise coprime, and their product is the absolute minimal polynomial. This product must match `phase_polynomial` in descending order, monic integral with constant coefficient one. This proves the unit and degree claims. These degrees concern the indicated units, with no optimization over other fiducials or coordinate systems.

The reciprocal polynomial \(H(Y)=Y^{n/2}R(Y+1/Y)\) passes an exact sign-change test on the five integers from −2 through 2 for \(R\). This yields an embedding with \(|U|=1\), so \(\overline{z_0}=c/z_0=z_{n/2}\). As \(U\) generates the field over \(K\), complex conjugation is translation by \(n/2\). Any compatible embedding works.

## Fiducials and identities

For odd primes take \(v_0=-\rho\) and \(v_{g^j}=z_{j\bmod n}\), with \(g\) from `generator`. For 39 take \(v_1=z_0\) and read \(v_3,v_{13},v_0\) from `vectors`, each a denominator followed by a list of coefficients. Multiplying an index by 2 or −1 translates the coefficient basis by 1 or 4 respectively. Multiplication by 16 fixes the vector. The verifier checks consistency at every index, including \(v_0=-\rho\). All odd-dimensional labels satisfy \(v_{-j}=\bar v_j\). Multiplication of indices by \(a=g^{(d-1)/3}\) for prime \(d\), or \(a=16\) for 39, gives an order-three permutation preserving the ray. Its symplectic action has diagonal entries \(a,a^{-1}\) and trace −1 modulo \(d\). In 39 the action is scalar modulo 3.

With \(h=\sum|v_j|^2\), Fourier inversion in the clock index gives the required squared overlaps exactly when
\[
(d+1)\sum_j v_j v_{j+s+k}\bar v_{j+s}\bar v_{j+k}
 =h^2(\delta_{s,0}+\delta_{k,0}).
\]
The zero-shift and zero-lag tests use the squared magnitudes. The remaining tests use shift 1 at prime dimensions and shifts 1, 3, 13 in dimension 39. Multiplication by units of the index ring permutes all remaining pairs by field translations. Interchanging \(s,k\) preserves the sum and negating either conjugates it.

For 52 let \(\xi^2=-\rho\) and use the product system on four rows and thirteen columns. Put \(v_{r,0}=1\) in rows \(r=0,1,2\) and \(v_{3,0}=\xi\). At column \(7^j\) the first three rows are \(z_{j+4r}\), and the fourth is \(\sigma_j(\alpha)/\xi\) with \(\alpha\) encoded by `alpha`. The verifier checks \(|\alpha|^2=\rho\) and period four. The fourth row therefore has unit magnitudes away from the origin and \(h=53+\sqrt{53}\).

The four-dimensional operators act by
\[
X(a,b,c,d)=(ib,-a,id,c),\quad Z(a,b,c,d)=(-c,-id,ia,-b).
\]
They satisfy \(ZX=-iXZ\) and \(X^4=Z^4=-I\). Scalar rephasing and the Chinese remainder theorem identify the tensor displacement labels with the cyclic system, allowing a choice of primitive clock. The row permutation \((a,b,c,d)\mapsto(b,c,a,d)\) conjugates \(X,Z\) projectively to \(Z^{-1},XZ^{-1}\), giving a trace −1 order-three matrix. Paired with multiplication of column indices by 9 it fixes the fiducial.

For each of the sixteen row displacements \(F\), define \(W_j=v_{:,j+s}^* Fv_{:,j}\). Fourier inversion in the thirteen-dimensional clock gives the equivalent tests
\[
53\sum_j\bar W_j W_{j+k}=h^2(\delta_{k,0}+4\delta_{F,I}\delta_{s,0}).
\]
Only shifts 0 and 1 are needed because translating the normal basis multiplies column labels by 7. Every coefficient is checked in the free algebra adjoining \(i^2=-1\) and \(u^2=(2-\sqrt{53})/49\), then evaluated at \(u=1/\xi\). This avoids assumptions on the degrees of those auxiliary extensions.

In every case normalize by \(\sqrt h\). Summing the translated projectors first over clocks and then over shifts gives \(dI\). Dividing each projector by \(d\) therefore gives a POVM.

## Discovery and source log

The optional `search/sic/reconstruct.py` recovers the multiplication tables and exceptional vectors using high precision phase refinement, small integer relations among pair and triple traces, and inversion of the trace pairing. It uses mpmath and SymPy. Approximate inputs are confined to the search directory. The 39 and 103 seeds came from least squares on the almost-flat shift equations. The 67 seed came from a Fourier transform with quadratic phases applied to the numerical 67a vector. The 199 seed uses equation (89) and Appendix B of the prime-dimension paper. We negate that cycle of roots for the convention \(v_0=-\rho\). Changing just the central sign fails the exact fourth moments. The 52 reconstruction uses equations (78), (80), (81), (82) of the composite-dimension paper.

| Retrieved document | UTC on 2026-12-29 | SHA-256 |
|---|---|---|
|[Prime dimensions](https://arxiv.org/pdf/2112.05552)|20:41:20|`a83d0fcb6a6eb4a3fd089a77cd0387a594020f71e6a32522147bcbb14684e1c9`|
|[Dimension 52](https://arxiv.org/pdf/2403.02872)|20:42:06|`5cf729c1d6ef8026c9ba5dde895dce39bff6b0a6cd4d95ec5336a1152ec5a3c2`|
|[Scott and Grassl 67a](http://s208785153.online.de/SICPOVM/ScGr2010/sicfiducial_67a.txt)|20:42:06|`df399d69facb2ba9df6455355c1efb37c3693afcafa385f86537f47d3c61d7e2`|

Run `python3 -I -B verify_sic_exact.py --mutations` for the independent check. The suite rejects 25 edits, including norm-preserving central sign changes, altered coordinates, modified products, faulty residue data, broken index generation, an incorrect unit polynomial and byte-level changes.
