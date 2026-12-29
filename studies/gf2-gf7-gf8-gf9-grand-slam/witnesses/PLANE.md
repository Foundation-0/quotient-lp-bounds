# Three finite-plane exclusions over GF(9)

The three parameter triples are $[29,3,25]$, $[57,3,50]$ and $[67,3,59]$. Each is an **N0** exclusion. The stronger or equal maxima for arcs are tabulated in [Table 1 of Improved Bounds on $m_r(2,q)$](https://doi.org/10.1155/2013/628952). The following argument works directly on the proposed generators and does not invoke a classification.

## Points and deficits

Replace every zero column by any nonzero column, which cannot decrease rank or minimum weight. In dimension three the generator columns give a multiset in the projective plane. Its 91 points are the $(9^3-1)/8$ nonzero column directions. The lines are the kernels of nonzero linear forms, up to scalar. Each line has 10 points, each point has 10 lines through it, and two distinct points or two distinct lines determine a unique joining line or intersection point by linear algebra. The same counts follow by considering the two-dimensional subspace or quotient and counting directions.

Set $r=n-d$. Every line contains at most $r$ columns with multiplicity, since the corresponding word has its zeros there. Summing these sizes over the ten lines through a point of multiplicity $h$ gives $n+9h$. As $n+18>10r$, all multiplicities are at most one. Denote the set by $S$, and its complement by $B$ of size $b=91-n$. A line containing $j$ points of $S$ has **deficit** $r-j$. At each point of $S$ the sum of incident deficits is $10r-n-9$, and at each point of $B$ it is $10r-n$.

## The case $n=29$, $r=4$

At a point of $S$ the deficit sum is 2. There are no singleton lines. No point of $S$ is on two bisecants, so there are at most 14 bisecants. Counting ordered pairs of different points of $S$ by lines gives
$$
\sum_L (4-j_L)(3-j_L) = 29\cdot28-6\cdot10\cdot29+12\cdot91=164 .
$$
An empty line contributes 12 and a bisecant contributes 2. All others contribute zero. At least 12 lines are empty. No point of $B$ is on three empty lines because its deficit sum is 11. Thus the empty lines have at least $\binom{12}2=66$ distinct intersections in $B$, which has only 62 points.

## An affine blocking argument

For the cases $(n,r)=(57,7)$ and $(67,8)$ an empty line would lie in $B$. Use that line as the line at infinity. Each of the other lines meets $B$ at least $10-r$ times, including once at infinity. Hence $N=b-10$ affine points block every affine line at least $t=9-r$ times. In both cases $N=9(t+1)-t-1$, with $t=2$ or $1$.

Write the points as $(a_i,b_i)$ and put
$$
 F(X,Y)=\prod_i (X+a_iY-b_i).
$$
At any field pair $(x,y)$, at least $t$ factors vanish because of the affine line of intercept $x$ and slope $y$. Therefore $F$ vanishes to order at least $t$ there, meaning that the expansion about the pair has no terms of total degree below $t$. Let $U=X^9-X$ and $V=Y^9-Y$. Every monomial $X^aY^b$ with $\lfloor a/9\rfloor+\lfloor b/9\rfloor\ge t$ can be reduced by subtracting a monomial multiple of $U^iV^{t-i}$ matching its leading term, for some $0\le i\le t$. This does not change the required vanishing order anywhere since the two polynomials vanish at every field pair. Reductions strictly lower total degree in the replaced terms.

The remainder must vanish identically. For $t=1$ its degrees in each variable are below 9, so this follows by univariate interpolation twice. For $t=2$ it has the form $A+UB+VC$ with each coefficient polynomial of degree below 9 in each variable. Evaluation forces $A=0$ by the same interpolation. The two first derivatives then force $B=C=0$ since $U'=V'=-1$ in their respective variables.

But each vertical line is blocked at least $t$ times. The top homogeneous part of $F$ is therefore $(X^9-XY^8)^t R$, using $\prod_{a\in\mathbb F_9}(X+aY)=X^9-XY^8$ by the nine roots. Here $R$ has degree $N-9t$ and is monic in $X$. The coefficient of $X^{N-8t}Y^{8t}$ is $(-1)^t$ since $\deg R<8$. This monomial survives reduction, as $N-8t=8$ and $\lfloor8t/9\rfloor=t-1$. No lower term can cancel it. Thus no line is empty.

## Counting the remaining line spectra

Now the sums of deficits are 4 at each point in $S$ and 13 in $B$. Since no line is empty, every deficit is in $\{0,1,2,3,4\}$. Write $(f,a,y,c,u)$ for their counts in that order. The total is 91. By counting incidences and ordered pairs in $S$ we get
$$
 M=a+2y+3c+4u=91r-10n,\qquad W=3a+4y+3c=3M-\bigl(91r(r-1)-20n(r-1)+n(n-1)\bigr).
$$
Indeed $W$ sums $i(4-i)$ over the deficits $i$. For each $a,c\ge0$ with $3(a+c)\le W$, solve for $y,u,f$ and discard negative or nonintegral solutions. This gives 9 possibilities for length 57 and 14 for length 67.

* Each point in $B$ needs at least four lines of positive deficit to reach 13. Hence $(10-r)f\le 6b$.
* If $y=0$ and $c\le1$, a point in $B$ must have a line of deficit 1 since 13 modulo 4 cannot be obtained with only 4s and at most one 3. Thus $(11-r)a\ge b$.
* Each point of $S$ lies either on a single line of deficit 4 with the other nine deficits zero, or on at least two lines of deficits 1 through 3. Hence $(r-1)a+(r-2)y+(r-3)c\ge2(n-(r-4)u)$.
* Let $x_j$ count points of $B$ incident with $j$ lines of deficit 4. We have $0\le j\le3$. Two such lines cannot intersect in $S$. Therefore
$$
 \sum x_j=b,\qquad \sum j x_j=(14-r)u,\qquad x_2+3x_3=\binom{u}{2}.
$$
For each $x_3$ from 0 to $b$ these identities fix $x_2,x_1,x_0$. Keep nonnegative counts only. A point counted by $x_j$ has at most $\lfloor(13-4j)/3\rfloor$ lines of deficit 3. This requires $(13-r)c\le4x_0+3x_1+x_2$.

No possibilities remain. The verifier runs these small integer loops. [The independent check](plane_audit.py) tests the counting rules on explicit codes and the affine argument on blocking examples. Longer arcs with the same line cap would give the excluded sizes by taking subsets. The lower-bound matrices use the projective line, as described in [the construction notes](README.md).
