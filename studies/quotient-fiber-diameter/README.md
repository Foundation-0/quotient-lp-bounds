# How much can a sound lower bound miss?

Two states can have the same summary and still be different distances from a goal. If those distances are 3 and 7, a lower bound that sees only the summary has to report at most 3. On the farther state it misses by at least 4. If the task is to guess the distance and either kind of error is allowed, guessing 5 misses by at most 2.

This note proves both limits and shows how to certify the full gap with a linear program when the inputs form a cube.

## Full diameter for a sound lower bound

Let $S:X\to Y$ be the summary and $F:X\to\mathbb R$ the target. The inputs with summary $y$ form the fiber $X_y=\{x:S(x)=y\}$. Suppose $X_y$ is nonempty and its target values are bounded. Write $m_y=\inf_{X_y}F$, $M_y=\sup_{X_y}F$ and $D_y=M_y-m_y$.

Soundness means $L(S(x))\le F(x)$ for every input, so $L(y)\le m_y$. Therefore

$$
\sup_{x\in X_y}(F(x)-L(y))=D_y+(m_y-L(y))\ge D_y.
$$

Taking $L(y)=m_y$ attains $D_y$, even if either endpoint is open.

The pairwise proof also applies without boundedness. For equal-summary inputs, soundness forces the report below the smaller target. Its shortfall on the larger target is at least the absolute difference. Taking the supremum over pairs yields the diameter bound whenever the diameter is finite. An unbounded diameter forces unbounded shortfall for any finite sound report that exists.

A point estimate $a$ incurs absolute error at both ends. The triangle inequality gives a worst error of at least $D_y/2$. The midpoint $(m_y+M_y)/2$ attains this value. The midpoint violates soundness for every nonconstant fiber.

## Quotient graph repair

Use the soundness hypotheses of the quotient graph repair theorem. Concrete goals project to quotient goals, and each concrete transition projects to a loop or to an edge of no greater cost. Then the feasible potential $h$ gives a sound bound on every concrete state with finite distance to a goal. [Quotient graph repair theorem](../../PROOF.md)

On a finite quotient cell, let $m_y$ and $M_y$ be the smallest and largest concrete goal distances. The term $m_y-h(y)$ is the additional shortfall caused by the feasible potential. It can remain positive on a cell of diameter zero.

For concrete distances 3 and 7, a quotient edge of cost 2 gives the optimal potential 2 and the shortfall $5=4+1$. A unit edge multiplier gives a dual certificate. With a quotient edge of cost 3 and a cap of 1, the optimal potential is 1 and the shortfall is $6=4+2$. A unit cap multiplier gives the corresponding certificate.

## Zero dual gap on an affine cube

Let $X=x_0+[-R,R]^n$ with $R\ge0$, $S(x)=Ax+s$, and $F(x)=c^\top x+t$. The largest full diameter among the fibers is the optimum of

$$
\max_{z}\{c^\top z: Az=0,\ -2R\mathbf 1\le z\le 2R\mathbf 1\}.
$$

Every same-summary difference is feasible. Conversely, a feasible difference $z$ comes from $x_0+z/2$ and $x_0-z/2$, which share the central summary. The feasible differences are symmetric, so maximizing $c^\top z$ gives the maximum absolute gap. Affine offsets cancel.

The dual minimizes $2R\,\mathbf 1^\top(u+v)$ over $u,v\ge0$ and an unrestricted $\lambda$, subject to $u-v+A^\top\lambda=c$. For fixed $\lambda$, the minimum of $\mathbf 1^\top(u+v)$ is $\|c-A^\top\lambda\|_1$, by taking the positive and negative parts of the residual. The primal is feasible and bounded for every $R\ge0$. Linear programming strong duality gives equality and dual attainment.

For a general polyhedron $Px\le q$, the two-copy primal uses $Px\le q$, $Px'\le q$ and $A(x-x')=0$. The dual uses $P^\top u+A^\top\lambda=c$ and $P^\top v-A^\top\lambda=-c$ with $u,v\ge0$ and minimizes $q^\top(u+v)$. Summing the inequalities gives the dual upper bound. Equality follows when the primal is feasible with finite optimum.

### Exact example

On $[-1,1]^3$, take $S(x)=7+x_1+x_2+x_3$ and $F(x)=2+3x_1+x_2-2x_3$. The points $(1,0,-1)$ and $(-1,0,1)$ both have summary 7 and attain objective 10. For $\lambda=1$, the residual is $(2,0,-3)$, so the dual objective is $2(2+3)=10$. The gap is zero. The worst shortfall for a cellwise sound lower bound on this slice is 10. The midpoint's worst absolute error is 5.

At summary 10, the point $(1,1,1)$ is the only feasible input and the diameter is zero. Over the unrestricted domain, the direction $(1,0,-1)$ stays within one summary and allows the target to grow without bound.

## Reproduce the checks

The exact rational verifier checks the primal and dual equations on the unit cube and a translated rational cube. It also checks a constant target, a singleton slice, an unbounded-domain control, and the graph examples. The Lean module proves the soundness bound and checks the matching upper and lower certificates for the unit cube. The general cube result above uses linear programming strong duality.

Run from this study directory.

```bash
set -euo pipefail
for flags in "-I -B" "-I -B" "-I -B" "-I -O -B" "-I -B -W error"; do
  python3 $flags verify_fiber_dual.py | cmp - verify_fiber_dual.out
done

cd lean
lake build QuotientFiberDiameter
lake env leanchecker --fresh QuotientFiberDiameter
```
