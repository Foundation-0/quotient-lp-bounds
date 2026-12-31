# Codimension-two sections and the deficit second moment

Let \(n\ge2k\) and \(d=2k-2\). Put \(N=[n],V=[k],w=V-1=qL,L=[k-1]\), where \([j]=(q^j-1)/(q-1)\). Use the [published partial spread cap](../prior_art/subspace.md) \(A\) at \((n-1,2k-2,k-1)\). At each projective point \(x\), a code of size \(M\) has degree \(A-r_x\) by quotienting through that point. Let \(D=NA-VM=\sum_x r_x\) and \(Q=\sum_x r_x^2\). An ordered pair of distinct words intersects in at most one point. Consequently exactly
\[
 P=\sum_x(A-r_x)(A-r_x-1)=NA(A-1)-(2A-1)D+Q
\]
ordered pairs meet, and the other \(M(M-1)-P\) have zero intersection.

## The inequality

Let \(G(j)=[j][j-1]/(q+1)\) for \(j\ge2\), zero otherwise. For each codimension-two vector subspace \(S\) count words \(B_S\) **contained** in it. Every fixed vector subspace of dimension \(i\) is contained in \(G(n-i)\) such sections by taking the quotient and dualizing. The spans of intersecting and disjoint pairs have vector dimensions \(2k-1\) and \(2k\) respectively. Thus for any integer \(b\),
\[
\begin{aligned}
 0&\le \sum_S (B_S-b)(B_S-b-1)\\
 &=P G(n-2k+1)+(M(M-1)-P)G(n-2k)\\
 &\qquad -2bM G(n-k)+b(b+1) G(n).
\end{aligned}
\]
The coefficient of \(Q\) is positive. An upper bound on \(Q\) producing a negative right side excludes \(M\), hence every larger size by trimming. The finite certificates choose \(b=\lfloor M G(n-k)/G(n)\rfloor\). The displayed expectation is an integer sum, with no independent-section assumption. Compare [Etzion–Kurz–Otal–Özbudak, pp. 12–13](https://arxiv.org/pdf/1909.06081#page=12) for integer quadratic rounding and hyperplane pair counts in a different packing problem. Here the two distinct span dimensions matter.

## Bounds on the deficit squares

Always \(0\le r_x\le A\). Writing \(D=aA+s\), \(0\le s<A\), gives \(Q\le aA^2+s^2\). Transferring a unit from the smaller to the larger of any two entries strictly between zero and \(A\) only increases the sum of squares. This bound alone is used at \((14,10,6)\), where a point section has unavoidable holes.

Suppose now that \(k-1\) divides \(n-1\), so that \(AL=[n-1]\). For \(D>0\), let \(m=\max_x r_x\) and let \(s_0\) be the number of positive deficits. Each point belongs to exactly \(Lr_x\) uncovered lines. Each of the \(Lm\) uncovered lines through a maximizing point contributes \(q\) distinct further points with positive deficit. Hence \(s_0\ge1+wm\) and \(1\le m\le\min(A,\lfloor D/V\rfloor)\). On the support,
\((r_x-1)(m-r_x)\ge0\), giving
\[
 Q \le D+m(D-s_0)\le D+m(D-1-wm)\le D+\frac{(D-1)^2}{4w}.
\]

For a further bound when \(m>1\), put \(y=m-1\) and \(e_x=r_x-1\) on the support. On each uncovered line, \(\sum e_x\le y+\sum_{x<z} e_x e_z/y\). This is affine separately in each \(e_x\) on \([0,y]\), and at a corner with \(j\) entries equal to \(y\) it follows from \(j\le1+\binom j2\). Since any pair is on one line and the number of uncovered lines is \(LD/(q+1)\), summation gives
\[
 L(Q-D)\le \frac{yLD}{q+1}+\frac{(D-s_0)^2}{2y},\qquad
 Q\le D+\frac{(m-1)D}{q+1}+\frac{(D-1-wm)^2}{2L(m-1)}.
\]
This last bound is convex in \(m>1\), since it is affine in \(y\) plus a nonnegative constant times \(1/y\).

The trial fields \(t,u\) record a split. For \(m\le t\), use \(Q\le tD\). For \(t+1\le m\le u\), take the larger endpoint of the convex bound. For the remaining \(m\), maximize the support quadratic at the nearest allowed integers to its vertex. Take the maximum over these disjoint ranges. The choice \(t=u=0\) uses the elementary bounds alone. All caps round down only after evaluating their expressions exactly. Search bisections choose candidates and splits. Every reported strict exclusion tests the final trial cardinality independently of the search path.

## Infinite family

For every prime power \(q\ge3\), write \(U=q^{12}+q^9+q^8+q^6+q^5+q^4+1\), the [Kiermaier–Kurz evaluation](../prior_art/subspace.md). Then
\[
 \boxed{A_q(10,6;4)\le U-2q^4(q-1)+1.}
\]
Indeed choose \(M=U-2q^4(q-1)+2\), \(A=q^6+q^3+1\), \(b=q^4+q\), \(w=q+q^2+q^3\). Substitute \(Q\le D+(D-1)^2/(4w)\) in the codimension-two inequality and multiply by \(4w>0\). The **negative** of the resulting right hand side has the following coefficients in ascending powers of \(q-3\).

 4581252 65507325 282166301 640437077 925107057 932046557
 689531931 386159463 166593727 55813915 14523355 2911788
 441828 49128 3780 180 4

All coefficients are positive, as is the constant term. This contradicts the inequality. The polynomial identities for this proof and the positivity of \(M,D\) are checked by [codim.py](../codim.py) using the formal polynomial ring from [symbolic.py](../symbolic.py). The [certificate](../certificates/subspace/codim.json) includes all finite test values. In the trial array, \(Q,P\) and the ordered-pair count are **upper bounds**. A nonnegative gap only indicates that this particular test did not exclude the candidate.

## A simultaneous family in the field size and word dimension

For **every prime power \(q\ge2\) and integer \(k\ge4\)** put \(n=3k-2,\ d=2k-2,\ z=q^{k-4}\), \(A=[n-1]/[k-1]\), \(c=q^5-4\). Then
\[
 A_q(n,d;k)\ \le\
 \left\lfloor\frac{A[n]-1-\operatorname{isqrt}\!\left(c^2z^3[k]^2\right)}{[k]}\right\rfloor.
\]
In fact every code satisfies \(t=A[n]/[k]-M>c\,z^{3/2}\). The displayed bound uses only the integer square root, since \(D=[k]t\) is an integer.

Use the preceding second moment with the slightly weaker cap \(Q\le D+D^2/(4w)\), also valid at \(D=0\). Here \(A=1+q^3z+q^6z^2\). Choose \(b=q^4z^2+qz+z-1\). Write \(f=q^{10}z^3-1,\ v=q^4z-1,\ a=q^3z-1\). Thus \((q-1)N=f,\ (q-1)V=v,\ (q-1)w=qa\). Set \(J(x)=(qx-1)(x-1)\), so \(J(q^{j-1})=(q-1)^2(q+1)G(j)\).

After substitution and multiplication by \(4av^2(q-1)^2(q+1)>0\), the right hand side of the codimension-two inequality becomes
\[
\begin{aligned}
 H(t)&=p\,z(q+1)(q^2z-1)v^2\\
 &\quad+4a\big(m(m-v)J(qz)-2bmvJ(q^5z^2)+b(b+1)v^2 J(q^9z^3)\big),\\
 m&=Af-vt,\qquad p=4qa\big(A(A-1)f-2(A-1)vt\big)+v^2t^2.
\end{aligned}
\]
Indeed \(m=vM\), \(p\) is the upper bound on \(4qa(q-1)P\), and \(J(q^2z)-J(qz)=qz(q^2-1)(q^2z-1)\). Necessarily \(H(t)\ge0\).

Write \(2H(t)=\alpha t^2+\beta t-\gamma\). The [coefficient certificate](../certificates/subspace/codim_family.json) gives the complete nonzero terms of \(\alpha,\beta,\gamma-\beta c z^2-\alpha c^2 z^3\) in powers of \(q-2,z-1\). Every coefficient is positive and every polynomial includes its positive constant. The function **family** in [codim.py](../codim.py) computes the coefficient triples by formal polynomial arithmetic. It extracts \(\alpha,\beta,\gamma\) from \(H(0),H(1),H(2)\), an identity since the displayed polynomial is quadratic in \(t\). The independent rational comparisons at 60 choices of \(q,k\) also check the scaling. If \(0\le t\le c z^{3/2}\), then \(t^2\le c^2z^3\) and \(t\le c z^2\) since \(z\ge1\). The three coefficient signs would imply \(2H(t)<0\), a contradiction.

This strictly beats the **point-section improved Johnson expression** for all these parameters. By [Kiermaier–Kurz, Lemma 17](https://arxiv.org/pdf/1707.00650v4#page=14), that expression loses at most \((q-1)(k-1)\) below the ordinary floor. But \(c\ge3q-2\) and \(z\ge k-3\), so
\[
 c\,z^{3/2}\ge(3q-2)(k-3)\ge1+(q-1)(k-1).
\]
The last difference is \((k-4)(2q-1)\). Literature priority outside the audited finite table is a separate question.
