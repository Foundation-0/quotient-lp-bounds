# Conditional deficits, uncovered lines and higher moments

Use vector dimensions throughout. A point has dimension one and a line has dimension two. Put \([i]=(q^i-1)/(q-1), N=[n], V=[k], L=[k-1], w=V-1=qL, T=q^k\). At distance \(2k-2\) two distinct words share at most a point. Throughout this note assume \((k-1)\mid(n-1)\) and put \(A=[n-1]/L\). This restriction applies only to the uncovered-line method. [The section method](codim.md) also works with general partial-spread caps.

For a putative size \(M\), set \(r_x=A-\deg(x)\), \(D=AN-MV=\sum_x r_x\), \(Q=\sum_x r_x^2\). Quotienting through a point gives a partial spread, so the deficits are nonnegative integers. The number of uncovered lines through a point is \(Lr_x\), since words through it cover disjoint sets of \(L\) lines. Hence every point of every uncovered line is positive. There are \(H_0=LD/(q+1)\) such lines. Use only \(D>0\) here. If \(m=\max r_x\), the support has size \(S\ge1+wm\), and \(D\ge mV\). Each certificate excludes just one size, since larger codes can be trimmed.

## Variance and cubic test

These steps generalize the read-only proofs and the [binary point-deficit argument](https://github.com/karma012382/binary-subspace-codes-lean4-v1). For a hyperplane let \(H\) be its deficit mass. The complement of a hyperplane has \(q^{n-1}\) points and contains either zero or \(q^{k-1}\) points of a word. Hence \(H\equiv D\pmod {q^{k-1}}\). Choose a uniform linear form over the field, conditioned to take value 1 on a representative of a point \(x\) with \(r=r_x>0\). For any other point, vanishing has probability \(1/q\). Two such events are independent off a common line through \(x\) by linear independence, and mutually exclusive on it. Thus \(Z=qH-D+r\) has mean zero and lies in \((q-1)D+r+T\mathbb Z\). For any representative \(u\) of that class, \((Z-u)(Z-u+T)\ge0\) gives the variance lower bound \(u(T-u)\).

At a maximum, remove its entire mass and one copy of each other point of its uncovered lines. Exactly one copy per line belongs to the kernel. Thus \(Z=q(H-mL)-(D-mV)\) is unchanged. The residual weights are at most \(m\), and the scaled covariances between distinct terms are nonpositive. This yields
\[
 u(T-u)\le(q-1)m(D-mV).
\]

For all positive points take \(a=(q-1)D\bmod T\), \(u=a+r\), \(c=a(T-a)\), and \(B=(q-1)D-(T-2a)-(q-2)\). The covariance of the scaled indicators of collinear points is exactly \(-1\). Therefore
\[
 (q-1)Q\ge c+(T-2a)r+(q-2)r^2+
 \sum_{y,z}r_y r_z,
\]
where the sum counts ordered distinct other points collinear with \(x\). Multiply by \(r_x\) and sum over \(x\). Keep only uncovered lines in the triple term and use \(\sum r_x^3\ge Q\). If \(P_\ell\) is the ordered distinct triple sum of the weights on a line and \(S_\ell\) its sum, we obtain
\[
 \sum_\ell P_\ell\le BQ-cD,\quad \sum_\ell S_\ell=LQ,\quad
 \sum_\ell(LP_\ell-BS_\ell+(q+1)c)\le0.
\]
A function affine separately in each coordinate attains its minimum on a box at a corner, by moving each coordinate to a minimizing endpoint. On \([1,m]^{q+1}\) there are only \(q+2\) corner types, with \(i\) high entries. The verifier counts triples by \(6\sum_{j=0}^3\binom ij\binom{q+1-i}{3-j}m^j\).

## Pair and third-moment refinements

Set \(e_x=r_x-1\) on the support and zero elsewhere. Define
\[
 E=D-S\le E_0=D-1-wm,\quad Y=Q-D=\sum r_x e_x,\quad
 Z_3=\sum r_x^2e_x,\quad X=(q+1)Y/D,\quad G=T-2a+q(q-1)L.
\]
Here \(Y\) is even, \(Y\le mE\), and \(X\) is the mean of \(X_\ell=\sum_{x\in\ell}e_x\) on uncovered lines. Let \(P\) be the total of the **ordered** products \(e_x e_z\) at distinct points on these lines. Each pair occurs at most once. Its unrestricted total is \(E^2-\sum e_x^2=E(E+1)-Y\). Thus
\[
 L Y(X-m+1)\le L(YX+Y-Z_3)\le P\le E(E+1)-Y.
\]
Indeed \(\sum X_\ell^2\ge H_0X^2\), while the diagonal contributes \(L(Z_3-Y)\), and \(Z_3\le mY\). Also, for any integer \(i\ge1\),
\[
 P\ge p_i(X)=H_0\left(2i(m-1)X-i(i+1)(m-1)^2\right).
\]
On each line the inequality is separately affine in the excess weights, and at a corner with \(j\) high entries the difference is \((m-1)^2(j-i)(j-i-1)\ge0\).

Expanding the local covariance sum on each uncovered line through \(x\) gives a constant \(q(q-1)\) and at least \(2(q-1)\sum_{z\ne x}e_z\) more. At the maximum this forces
\[
 (q-1)(D+Y)\ge c+Gm+(q-2)m^2.
\]
The code uses the resulting least even lower threshold \(y\) for \(Y\). Weighting the local bounds by \(e_x\) and summing gives
\[
 0\ge (c-(q-1)(D+Y))E+GY+(q-2)Z_3+2(q-1)P. \tag{1}
\]
For the weighted test use \(Z_3 E\ge Y^2\). When \(Y>0,G\ge0,p_i(X)\ge0\), divide (1) by \(E\), weaken the positive fractions using \(E_0\), and multiply through by \(E_0^2\). The result required to be nonpositive is
\[
 (c-(q-1)(D+Y))E_0^2+GYE_0+(q-2)Y^2+2(q-1)E_0 p_i(X).
\]
A positive value and nonnegative derivative at \(Y=y\) suffice by convexity.

For the third-moment test retain \(Z_3\) in the line-square estimate. Since \((r_x-2)(r_x-m)e_x\le0\), we have \(Z_3\le(m+2)Y-2mE\). Its coefficient after substitution in (1) is negative. Consequently
\[
 0\ge [c-(q-1)(D+Y)-2m(q-2)+4(q-1)mL]E+
 [G+(q-2)(m+2)+2(q-1)L(X-m-1)]Y.
\]
At fixed \(Y\) this is affine in \(E\in[Y/m,E_0]\). At both endpoints the verifier checks positive value and nonnegative first and second forward differences at \(y\). The two quadratics then stay positive for all integers \(Y\ge y\). In particular this excludes the surviving maximum 14 for \(q=4,k=4,D=1510\).

## Combining line pairs with codimension two

In [pair_bound.py](../pair_bound.py) the exact section sum of [codim.md](codim.md) is \(g+hY\), where \(h=G_2(n-2k+1)-G_2(n-2k)>0\) and \(G_2(j)={j\brack 2}_q\). For \(g<0\) let \(y\) be the least even integer with \(g+hy\ge0\). Solving \(y\le m(D-1-wm)\) by integer square root gives an interval \([l,u]\), intersected with \([1,\lfloor D/V\rfloor]\). A negative discriminant or empty interval suffices. Otherwise verify \((q+1)y\ge D(u-1)\). Both the Jensen and \(p_1\) lower bounds increase with \(Y\ge y\), while the upper bound \(E_0(E_0+1)-Y\) decreases. At \(Y=y\) the two gaps are concave quadratics in \(m\). Check the Jensen gap at the endpoints of \([l,\lfloor(l+u)/2\rfloor]\) and the \(p_1\) gap at those of the remaining closed interval. Four positive values suffice. This last refinement gives the additional unit at \(A_3(11,4;3)\).

**OBSTRUCTION.** For each base ceiling, [obstructions.json](../certificates/subspace/obstructions.json) supplies even \(Y\ge0\) satisfying the scalar section bound and \(D+Y\) below the computed square cap. Where positive deficits have the regular line counts, it also gives \(m\) satisfying the degree, Jensen and \(p_1\) inequalities. The quadratic sum in \(b\) is minimized over integers by the chosen floor of the mean. Thus no choice of \(b\) refutes these scalar witnesses. This is tightness for that relaxation only. It gives no code or actual moment distribution.

## Symbolic consequences of the conditional method alone

[The polynomial checker](../symbolic.py) represents rational polynomials as sparse arrays of coefficients. A zero array certifies an identity. For strict positivity it requires a positive constant and all other coefficients nonnegative. The stored triples are two exponents followed by their exact rational coefficient.

* **Dimension four.** Let \(U\) be the point-section Kiermaier–Kurz ceiling in [codim.md](codim.md). The conditional method gives \(A_q(10,6;4)\le U-q^2+\lceil q/2\rceil-1\) for every prime power \(q\ge3\). Exclude \(M=U-q^2+\lceil q/2\rceil\). For \(q=3,4,5\) the exact checks are in [moments.json](../certificates/subspace/moments.json). Otherwise put \(q=7+x\), with \(x\ge0\), and in each parity take \(t=q^2+\lfloor q/2\rfloor, h=t-q\). We have \(D=tV-q(q+1)\) and \(a=T-q^3-t+q\). For \(m\ge h+1\) substitute \(m=h+1+z\) with \(z\ge0\) in the maximum-variance gap, using representative \(a+m\). For \(m\le q^2/2\) test the cubic on the larger box with upper endpoint \(q^2/2\), using the four cases \(i=0,1,2,3+z\). All these polynomials are positive.
* For \(m\le h\), substituting \(m=h-z\) in the lower bound from the local inequality at the maximum proves \(X>x_0(m)=m-1+1/8+9(h-m)/10\). On \([q^2/2,h-1]\), \((q+1)(p_1(x_0(m))-E_0^2)\) is concave, and its two endpoint polynomials are positive. This contradicts \(P\le E^2\). At \(m=h\), the weighted inequality is contradicted with \(X=x_0(h)+z\), \(Y=DX/(q+1)\), after multiplying through by \((q+1)^2\). Here \(G>0,E_0>0\) and \(p_1(X)>0\). The section argument in [codim.md](codim.md) gives a considerably stronger universal bound.
* **Higher dimensions.** For \(k\ge5, n=3k-2\), take \(s=q^{\lfloor(k-1)/2\rfloor}\), \(W=(q^3-q-1)q^{k-4}+1\). Exclude the size with \(D=sV-W/(q-1)\). This is integral since \((q-1)AN\equiv-W\pmod{T-1}\) by reducing powers of \(q\) modulo \(q^k-1\). Also \(0<W<T-1\) and \((q-1)\mid W\). Hence \(1\le m<s\). With representative \(T-W-s+m\), the variance lower bound is at least \((T-W-s)W\) and the upper bound is at most \((T-1)s^2/4\). Put \(z=q^{k-5}\). Using \(s\le q^2 z\) and \(s^2\le q^4z\), the checker certifies the strict gap in powers of \(q-2,z-1\). Even this trial lies within improved Johnson. In fact \((q-1)D=sT-(s+W)\). Represent \(s+W\) as a sum of \(s\) powers \(q^i\) with \(0\le i<k\). For \(k=5\) start with \(s_0=2q-1\) using \(q+(q-1)(q^2+q^3)\). For \(k\ge6,q\ge3\) start with \(s_0=3q-1\) using \(3q+q^{k-4}((q-1)+(q-2)q+(q-1)q^2)\). For binary \(k\ge6\) use \(s_0=3\) and \(4+2^{k-4}+2^{k-2}\). Append \(s-s_0\) ones. This expresses the trial deficit as a sum of allowed lengths \(q^i[k-i]\).
* **Dimension three.** For \(n=6j+5\), \(j\ge1\), the sharpened point-section trial has \(D=q^3\). Indeed \([n]\equiv[2]\) and \(A\equiv1+q^2\pmod{[3]}\), by grouping terms over periods three. The length \(q^3\) is allowed, whereas the signed digits of \(q^3-[3]\) are \((q-1,q-1,-q-1)\). Some hyperplane has \(H<D/q\) by averaging. Since \(q^2\mid H\), it has zero mass, impossible as it meets every uncovered line. This excludes that trial for all these parameters.

## Propagation

Quotienting each point preserves the distance for words containing it, and a word contains \([k]\) points. Therefore \([k]M\le[n]A_q(n-1,d;k-1)\). The same deficit congruence permits [Kiermaier–Kurz, Theorems 1 and 5](https://arxiv.org/pdf/1707.00650v4) at every step, without the extra line hypotheses. The canonical expansion of \([n]A-[k]M\) in lengths \(q^i[k-i]\) has digits in \(0,\dots,q-1\) except the last. A negative final digit excludes the length. Each [recurrence record](../certificates/subspace/recurrence.json) stores both digit vectors at the reported rounded ceiling and one above it. The first is allowed and the second forbidden. Removing one word adds the allowed length \([k]\), so this is the strongest such rounding.

Every strict row is propagated in both orientations under orthogonal complementation. Fold the child to the smaller dimension, take the best threshold, and repeat until there are no strict children. For the old comparison the identical recurrence starts with the old ceiling, including. A stopped edge cannot help a later step because replacing any ceiling by a larger one cannot improve this recurrence. The point count \([n]\) is itself an allowed divisible length. The trace includes the losing orientations and terminal edges.

## Extra plane tests

A projective plane has vector dimension three. Write \(G_3(j)={j\brack3}_q\) and \(\delta=[n-1]-LA\), now allowing arbitrary point-section caps with \(\delta\ge0\). A point is incident with \(\delta+Lr_x\) uncovered lines. The total number of uncovered lines is \(F=(N\delta+LD)/(q+1)\). For their count per plane the first moment sum is \(F[n-2]\). The second factorial moment sum is
\[
 N\delta(\delta-1)+(2\delta-1)LD+L^2Q.
\]
Each ordered intersecting pair has one intersection and spans one plane. Skew pairs share no plane. In the dual, count the dual words containing a plane, equivalently words inside a codimension-three section. The first and second factorial moment sums are the expressions in [codim.md](codim.md) with \(G_3\) replacing \(G\). In either case the integer test subtracts twice the floored mean times the first sum and adds \(b(b+1)G_3(n)\), where \(b\) is the floored mean. [planes.py](../planes.py) evaluates both on the same endpoint witnesses, with no further exclusion. Each [plane record](../certificates/subspace/planes.json) lists the first and second factorial sums, integer \(b\), then gap, separately for each orientation.
