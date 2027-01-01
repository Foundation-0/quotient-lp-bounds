# Strict real LP separation and a local bound on the four-sphere

Let $A(d,s)$ be the largest size of a finite set $C\subset S^{d-1}$ with $x\cdot y\le s$ for distinct $x,y\in C$. Write $L(d,s)$ for the infimum of the real objectives of ordinary Delsarte linear programming (LP) in ambient dimension $d$.

**Theorem 1.** For each row of the table below, $L(d,s)\ge M+(M-1)m$ with $0<m<1$ and $(M-1)m>1/250$. The companion three-point semidefinite programming (SDP) certificate gives $A(d,s)\le\lfloor U\rfloor$, with $U<M$. These inequalities separate the two methods before flooring.

**Theorem 2.** In any code $C\subset S^4$ with maximum inner product $12/25$, each $e\in C$ has at most 15 neighbors $y$ with $e\cdot y\ge\sqrt{3}/4$. This includes equality at the radial cutoff.

## 1. The pair LP and the normalized polynomials

For $d\ge3$ put $\lambda=(d-2)/2$. The coefficient of $z^k$ in $G=(1-2xz+z^2)^{-\lambda}$ is $C_k^\lambda(x)$. Define $P_k^{(d)}(x)=C_k^\lambda(x)/C_k^\lambda(1)$. At $x=1$, $G=(1-z)^{-2\lambda}$, so the denominator is $(2\lambda)_k/k!>0$, where $(a)_k=\prod_{j=0}^{k-1}(a+j)$.

The identity $(1-2xz+z^2)G_z=2\lambda(x-z)G$ gives the recurrence by comparing the coefficient of $z^k$ and using the ratios of the denominators at 1. With $P_0=1$ and $P_1=x$ the result is

$$
(k+d-2)P_{k+1}=(2k+d-2)xP_k-kP_{k-1}\qquad(k\ge1).
$$

In particular $P_k(1)=1$ and $P_k(-1)=(-1)^k$. The same family satisfies

$$
(1-x^2)P_k''-(d-1)xP_k'+k(k+d-2)P_k=0.
$$

For the differential identity, set $D=1-2xz+z^2$ in the generating function. Its second derivatives are $G_{xx}=4\lambda(\lambda+1)z^2D^{-\lambda-2}$ and $G_{zz}=-2\lambda D^{-\lambda-1}+4\lambda(\lambda+1)(x-z)^2D^{-\lambda-2}$. Using $(1-x^2)+(x-z)^2=D$ gives $(1-x^2)G_{xx}-(d-1)xG_x+z^2G_{zz}+(d-1)zG_z=0$. Extract the coefficient of $z^k$.

For an independent reconstruction over $\mathbb Q$, start with a monic polynomial of degree $k$ and zero coefficients of parity opposite to $k$. Compute its coefficients downwards from

$$
(j+2)(j+1)c_{j+2}=(j-k)(j+k+d-2)c_j
$$

and divide by its value at 1. The recurrence determines all $c_j$ with $j<k$ because the right factor multiplying $c_j$ is nonzero. This gives the normalized polynomial by uniqueness and is the oracle's construction. The primary verifier evaluates the three-term recurrence at each atom.

### Positivity

Take an orthonormal basis of the degree-$k$ homogeneous harmonics restricted to the sphere, using the rotation-invariant integral as inner product. The sum of the products of corresponding basis functions at two points is a Gram kernel. Rotation preserves the inner product and hence the kernel.

Its diagonal has a positive constant value, since the harmonic space contains $\operatorname{Re}(x_1+\mathrm i x_2)^k$ and rotations act transitively.

Fix the second point at the first coordinate axis. The kernel is invariant under orthogonal changes of the transverse coordinates. Restrict those coordinates to a line. Reflection leaves only even powers, so the transverse norm enters through its square. On the sphere the squared transverse norm is $1-t^2$, where $t$ is the first coordinate. The restricted kernel is therefore a polynomial $p(t)$.

For a general vector put $r=\|x\|$ and $t=x_1/r$. The Laplacian of $r^k p(t)$ is $r^{k-2}$ times $(1-t^2)p''-(d-1)tp'+k(k+d-2)p$. Indeed $\nabla r\cdot\nabla t=0$, $\|\nabla t\|^2=(1-t^2)/r^2$, $\Delta t=-(d-1)t/r^2$ and $\Delta r^k=k(k+d-2)r^{k-2}$. Thus after dividing by its positive diagonal the kernel is $P_k^{(d)}(x\cdot y)$ by the coefficient uniqueness above.

Consequently $\sum_{x,y\in C}P_k^{(d)}(x\cdot y)\ge0$. Positivity of every two-by-two principal Gram matrix also gives $|P_k^{(d)}(t)|\le1$ for $-1\le t\le1$.

### Primal and dual inequalities

The polynomial side of the LP minimizes $f(1)$ over real $f=1+\sum_{k\ge1}a_kP_k^{(d)}$ with $a_k\ge0$ and $f\le0$ on $[-1,s]$. The usual LP uses finite sums. The same reasoning applies to absolutely summable expansions by $|P_k^{(d)}|\le1$. For a nonempty code of size $n$, polynomial positivity gives $n^2\le\sum_{x,y\in C}f(x\cdot y)\le n f(1)$.

On the measure side, a positive measure $\mu$ on $[-1,s]$ with $1+\int P_k^{(d)}\,d\mu\ge0$ for every $k\ge1$ has objective $1+\mu([-1,s])$. The code measure assigns mass $1/n$ to each ordered unequal pair's inner product. A certificate may use any measure satisfying those inequalities.

For any pair of feasible objects,

$$
f(1)\ge f(1)+\int f\,d\mu
=1+\mu([-1,s])+\sum_{k\ge1}a_k\left(1+\int P_k^{(d)}\,d\mu\right)
\ge 1+\mu([-1,s]).
$$

This is weak duality over $\mathbb R$. The rational certificate supplies the measure, while the same lower bound holds for every feasible real polynomial.

## 2. Uniform tail and strict separation

For each row, take $\mu=\sum_i w_i\delta_{x_i}$ with $-1\le x_i\le s$, $w_i>0$ and $\sum_i w_i=M-1$. The first 64 moments are $v_k=1+\sum_i w_i P_k^{(d)}(x_i)$ for $1\le k\le64$.

For $|x|<1$ and $k\ge1$, let $a=P_{k-1}(x)$, $b=P_k(x)$, $c=P_{k+1}(x)$, $h=1-x^2$, and $\rho=k/(k+d-2)$. The recurrence gives $c=xb+\rho(xb-a)$ with $0<\rho<1$. Define the rational energy

$$
E_k=b^2+\frac{(a-xb)^2}{h}.
$$

Then $E_{k+1}=b^2+\rho^2(a-xb)^2/h\le E_k$. Since $P_k(x)^2\le E_k$, induction gives the uniform squared bound $|P_j(x)|^2\le E_{64}$ for every $j\ge64$. For $x=-1$ set $E_{64}=1$ by parity. All atom supports have $x<1$.

The oracle verifies the same contraction in the coordinates $(b,a-xb)$. The transition matrix is $\begin{pmatrix}x&-\rho\\ h&x\rho\end{pmatrix}$, and its transpose times $\operatorname{diag}(1,1/h)$ times itself is $\operatorname{diag}(1,\rho^2/h)$. The diagonal comparison gives the inequality for every state.

Use $S=10^{22}$. At each atom compute $R_i=1+\operatorname{isqrt}(\lfloor S^2 w_i^2 E_{64}\rfloor)$. The exact comparison $(R_i-1)^2\le S^2w_i^2 E_{64}<R_i^2$ proves $w_i|P_j(x_i)|\le R_i/S$ for all $j\ge64$. Thus the tail has the rational bound $v_j\ge 1-\sum_i R_i/S$.

Set $m=\min(v_1,\ldots,v_{64},1-\sum_i R_i/S)$. If $0<m<1$, multiply every off-diagonal weight by $1+m$. For any $j\ge1$ the scaled moment is $1+(1+m)(v_j-1)\ge 1+(1+m)(m-1)=m^2>0$. The scaled measure has objective $1+(1+m)(M-1)=M+(M-1)m$. The tail bound covers the overlap at $k=64$ and every later degree.

### Exact results

Here $M$ is the companion's certified lower bound on the integer floor of the pair LP objective. The lifted real lower bound also has floor $M$ for these witnesses. The data certify $\lfloor L(d,s)\rfloor\ge M$. The companion column is the real three-point upper value $U$.

| Row | $d$ | $s$ | $M$ | $U$ | $\lfloor U\rfloor$ |
|:---|---:|---:|---:|---:|---:|
| s13 | 4 | 27/100 | 13 | 64717/5000 | 12 |
| s16 | 4 | 9/25 | 16 | 159841/10000 | 15 |
| s19 | 4 | 81/200 | 19 | 11639/625 | 18 |
| s21 | 4 | 89/200 | 21 | 104143/5000 | 20 |
| b4 | 4 | 12/25 | 24 | 22917/1000 | 22 |
| b5 | 5 | 9/20 | 38 | 179447/5000 | 35 |
| b52 | 5 | 12/25 | 42 | 3259/80 | 40 |
| b6 | 6 | 9/20 | 62 | 598469/10000 | 59 |
| b62 | 6 | 12/25 | 72 | 708551/10000 | 70 |
| b7 | 7 | 9/20 | 99 | 978041/10000 | 97 |
| b72 | 7 | 12/25 | 123 | 1189847/10000 | 118 |

The exact gain is $\Delta=(M-1)m$. The last column gives a common-scale lower enclosure $\lfloor 10^{12}\Delta\rfloor$ using integer flooring. Each minimum here is attained at a finite degree in the displayed range.

| Row | Minimizing degree | Exact $m$ | $\lfloor 10^{12}\Delta\rfloor$ |
|:---|---:|---:|---:|
| s13 | 2 | 990704469344073370603/40000000000000000000000 | 297211340803 |
| s16 | 7 | 6612515873797626167434769353671663272598016646039/131072000000000000000000000000000000000000000000000 | 756742386680 |
| s19 | 2 | 66334590902878061/3000000000000000000 | 398007545417 |
| s21 | 2 | 21748824605720997/781250000000000000 | 556769909906 |
| b4 | 3 | 22629723262861617890437/5000000000000000000000000 | 104096727009 |
| b5 | 1 | 914743144419/800000000000000 | 42306870429 |
| b52 | 2 | 172775896381631333/16000000000000000000 | 442738234477 |
| b6 | 2 | 5331105523426117/80000000000000000000 | 4064967961 |
| b62 | 2 | 139567781293286391/15625000000000000000 | 634195998196 |
| b7 | 1 | 1923328386627/400000000000000 | 471215454723 |
| b72 | 1 | 1530168023753/500000000000000 | 373360997795 |

The smallest gain has scaled floor $4{,}064{,}967{,}961$, which exceeds $10^{12}/250$. The atoms alone prove the strict LP lower bounds. The separation from $U$ uses the additional three-point certificates described next.

## 3. Three-point bounds and repeated vertices

Use coordinates $(u,v,t)=(x\cdot y,x\cdot z,y\cdot z)$ for an ordered triple of unit vectors. Set $X=t-uv$ and $Y=(1-u^2)(1-v^2)$. If $P_k^{(d-1)}(z)=\sum_j c_{k-2j}z^{k-2j}$, define the polynomial

$$
Q_k(u,v,t)=\sum_{0\le j\le k/2} c_{k-2j}X^{k-2j}Y^j.
$$

When $Y>0$ this equals $Y^{k/2}P_k^{(d-1)}(X/\sqrt Y)$. Define $T_0=1$, $T_1=x$, $T_{i+1}=2xT_i-T_{i-1}$. These first-kind Chebyshev polynomials satisfy $T_i(1)=1$. With harmonic degree limit $D$, let $(Y_k)_{ij}=T_i(u)T_j(v)Q_k$ for $0\le i,j\le D-k$. Let $S_k=\mathcal R(Y_k)$, where $\mathcal R$ averages over all six permutations of the three edge variables.

### Matrix positivity and the diagonal terms

For an anchor $x$, project $y,z$ orthogonally to $x^\perp$ and normalize. Their projected inner product is $X/\sqrt Y$. Scale their degree-$k$ Gram features by $(1-u^2)^{k/2}$ and $(1-v^2)^{k/2}$, respectively, to get features with inner product $Q_k$.

When a projected vector vanishes, $X=Y=0$. Use the zero feature for $k>0$ and the constant feature 1 at $k=0$, which agrees with $Q_k$ at these values.

Summing $Y_k$ over $y,z$ for an anchor gives the Gram matrix of the vectors $\sum_y T_i(x\cdot y)\psi_y$. Its sum over anchors stays positive semidefinite. Each permutation of the three edges comes from permuting vertices. Thus the sum over ordered triples of $S_k$ is positive semidefinite as well.

On the all-equal triple $(1,1,1)$, $X=Y=0$. Only $S_0$ contributes, with every entry 1. For a repeated unequal pair with product $x$ the three edge placements are $(x,x,1)$, $(1,x,x)$, $(x,1,x)$, each with the same weight in the average. At the first placement $X=1-x^2$ and $Y=(1-x^2)^2$, so $Q_k=(1-x^2)^k$ by normalization. This polynomial evaluation also holds for $x=-1$.

In the other two placements both $X$ and $Y$ vanish. The three evaluations of $(Y_0)_{ij}$ sum to $T_i(x)T_j(x)+T_i(x)+T_j(x)$. For $k>0$ the sum is $(1-x^2)^kT_i(x)T_j(x)$. The latter term enters the repeated-pair inequality at every positive harmonic degree.

### The dual objective

Let $B=(b_{ij})$ be a positive semidefinite two-by-two matrix, $a_j\ge0$ for $1\le j\le L$, and $F_k\succeq0$ of size $D-k+1$. Define $H=\sum_k\langle F_k,S_k\rangle$, where $\langle\cdot,\cdot\rangle$ is the sum of entrywise products. Set

$$
\begin{aligned}
f_2(x)&=1+\sum_{j=1}^L a_j P_j^{(d)}(x)+2b_{12}+b_{22}+3H(x,x,1),\\
f_3(u,v,t)&=b_{22}+H(u,v,t),\\
U&=1+\sum_{j=1}^L a_j+b_{11}+\mathbf1^{\mathsf T}F_0\mathbf1.
\end{aligned}
$$

Let $n=|C|>0$. The sum of the weighted pair kernels and of $H$ over ordered triples, each divided by $n$, plus $(1,n-1)B(1,n-1)^{\mathsf T}$ is nonnegative. For the $H$ term use that the entrywise product sum of two positive semidefinite matrices is nonnegative, as follows by writing one matrix as a sum of rank-one matrices.

A triple with two equal vertices has three positions for the single distinct vertex. For each ordered unequal pair this gives three terms $H(x,x,1)$. All-equal triples give $\mathbf1^{\mathsf T}F_0\mathbf1$ after dividing by $n$. The $b_{22}$ contribution splits as $(n-1)+(n-1)(n-2)=(n-1)^2$, from unequal pairs and distinct triples respectively.

After expanding, the nonnegative sum is

$$
U-n+\frac1n\sum_{i\ne j} f_2(t_{ij})
     +\frac1n\sum_{i,j,k\ \mathrm{distinct}} f_3(t_{ij},t_{ik},t_{jk}),
$$

where $t_{ij}$ is the inner product of the indexed vertices. Indeed the constant 1 in $f_2$ contributes $n-1$, which cancels the $1-n$ in $U-n$.

Each unequal pair has product in $[-1,s]$. The three edges of a distinct triple lie there and satisfy $g=1+2uvt-u^2-v^2-t^2\ge0$, the determinant of their positive semidefinite Gram matrix. If $f_2\le0$ on the interval and $f_3\le0$ on this triple domain, the expansion yields $n\le U$. The empty code satisfies the same upper bounds.

### Rational encoding of the inequalities

Each rational number in the certificates is a reduced integer string or a reduced numerator/denominator string with positive denominator. Matrices store their lower triangle. Dimension, degrees, indices, and counts use JSON integers. The certificate data contain the coefficients and matrices required for the identities below.

Write $h(x)=(s-x)(1+x)$ and $z_j=(T_0,\ldots,T_j)^{\mathsf T}$. The two interval matrices $P[0],P[1]$ certify

$$
-f_2=z_r^{\mathsf T}P[0]z_r+h\,z_{r-1}^{\mathsf T}P[1]z_{r-1},
\qquad r=\max(D,L/2).
$$

On $[-1,s]$, both $h\ge0$ and each quadratic form is nonnegative. For the triple identity write $h_1=h(u)$, $h_2=h(v)$ and $h_3=h(t)$. The five localizers, indexed by $\ell=0,\ldots,4$, are

$$
\Lambda_0=1,\quad\Lambda_1=\sum_i h_i,\quad
\Lambda_2=\sum_{i<j}h_i h_j,\quad\Lambda_3=h_1h_2h_3,\quad\Lambda_4=g .
$$

Each is nonnegative on the triple domain. A matrix under the key `G` followed by $\ell$ and a mode $m$ contributes $\Lambda_\ell\mathcal R(z^{\mathsf T}Gz)$. The bounds on the total tensor index are $D,D-1,D-2,D-3,D-2$ for the five localizers, respectively. The vector $z$ for each key is formed as follows.

For each sorted triple $a\le b\le c$ of total index within the block limit, in lexicographic order, consider the tensor term $T_a(u)T_b(v)T_c(t)$ and its three cyclic index placements $p_0,p_1,p_2$. Put $d_i=p_i-p_i^{\mathrm{swap}}$, where the swap exchanges the first two variable slots.

- Mode 0 takes the sum of the distinct tensor terms in the full permutation orbit.

- For $a<b<c$, mode 1 takes $d_0+d_1+d_2$ and mode 2 takes $d_0-d_1$ followed by $d_0-d_2$.

- For two distinct indices, mode 2 takes the tensor term with index $(a,c,b)$ minus the one with index $(c,a,b)$. The other cases supply no additional elements. Empty blocks are omitted.

The last terms of $-f_3$ come from `patch`. At the zero tensor index the polynomial is the positive constant $w$. At any other index $(a,b,c)$ a nonzero signed $w$ gives $|w|+wT_a(u)T_b(v)T_c(t)$. It is nonnegative because $|T_i(x)|\le1$ on $[-1,1]$. In fact, with $A=T_a(u)$, $B'=T_b(v)$ and $C'=T_c(t)$, the polynomial is

$$
\frac{|w|}{4}\sum_{\epsilon,\eta\in\{-1,1\}}
      (1+\epsilon A)(1+\eta B')(1+\epsilon\eta\operatorname{sgn}(w)C').
$$

Expanding cancels every nonconstant term except the triple product. The sum of the averaged patch and all localizer terms equals $-f_3$.

For the primary verifier's expansion, let $V_{-1}=0,V_0=1,V_{j+1}=2xV_j-V_{j-1}$. With $x=(z+z^{-1})/2$, the recurrences give $2T_i=z^i+z^{-i}$ and $V_j=\sum_{p=0}^j z^{j-2p}$. Multiplying these Laurent expressions gives $2T_iT_j=T_{i+j}+T_{|i-j|}$ and

$$
1+T_{2m}=2T_m^2,\quad
1-T_{2m}=2(1-x^2)V_{m-1}^2,\quad
1\pm T_{2m+1}=(1\pm x)(V_m\mp V_{m-1})^2 .
$$

On the unit circle the formula for $T_i$ gives $|T_i|\le1$. On the interval, $1-x=(s-x)+(1-s)$ and $1-x^2=(1+x)(1-x)$ express these factors through nonnegative interval generators.

### Exact verification of the identities

For the primary checker, the products above expand the identities in the tensor Chebyshev basis. Sorted indices encode orbit averages. Summing coefficients in each orbit computes the coefficient of that orbit average, since all basis terms in the orbit have the same average. Distinct orbits have disjoint supports. Chebyshev polynomials of increasing degree form a basis by their nonzero leading coefficients.

The oracle expands in ordinary monomials and averages by summing monomial coefficients over each orbit at the end. It evaluates $H(1,1,1)$ and the three repeated-pair placements by substitution into the unaveraged kernel. These substitutions and the primary's repeated-pair formula both give the exact identities on all eleven certificates.

For a symmetric rational matrix, a positive leading pivot allows a Schur complement. If $A=\begin{pmatrix}p&r^{\mathsf T}\\r&S\end{pmatrix}$ and $p>0$, its quadratic form is $p(x+r^{\mathsf T}y/p)^2+y^{\mathsf T}(S-rr^{\mathsf T}/p)y$. A negative pivot fails, and at a zero pivot every entry of its row must vanish by the corresponding two-by-two principal minors.

The oracle takes the rational Schur complements directly. The primary clears denominators and uses the integer update $(pA_{ij}-A_{ik}A_{kj})/p_{\rm prev}$, starting at $p_{\rm prev}=1$. The update rescales the Schur complement by $p/p_{\rm prev}>0$. It checks the remainder of each division and retains the last positive pivot when removing a zero row.

These tests verify all pair coefficients, all positive semidefinite blocks, and the two polynomial identities over $\mathbb Q$. The identities give the needed signs on the entire domains, including their boundaries. The reconstructed $U$ and its floor match the displayed objectives.

## 4. The larger dimension-five cap

Let $e\in C$ be an anchor, $s=12/25$, $q=9/25$, $r=\sqrt{3}/4$, and $R=r^2=3/16$. For a neighbor $y$ select $u=e\cdot y$ by $u\ge0$ and $u^2\ge R$. Since $y\ne e$, $u\le s<1$. The projection $y^\perp=y-u e$ therefore has squared norm $1-u^2>0$.

For selected $y,z$ with radial products $u,v$, the inner product of the normalized projections satisfies

$$
\frac{y\cdot z-uv}{\sqrt{(1-u^2)(1-v^2)}}
\le J(u,v):=\frac{s-uv}{\sqrt{(1-u^2)(1-v^2)}}.
$$

On $[r,s]^2$ both denominator factors are positive and $s-uv\ge s(1-s)>0$. Differentiation in $u$ gives numerator $-v(1-u^2)+u(s-uv)=su-v$ over the positive denominator $(1-u^2)^{3/2}(1-v^2)^{1/2}$. As $s^4<R$, $su\le s^2<r\le v$. The same calculation with $u,v$ exchanged gives the other derivative sign. The maximum is at $(r,r)$.

The oracle uses a squared comparison. For $r\le a\le b\le s$, the numerator of $J(a,v)^2-J(b,v)^2$ after clearing positive denominators is

$$
(s-av)^2(1-b^2)-(s-bv)^2(1-a^2)
=(b-a)\big[2sv(1+ab)-(s^2+v^2)(a+b)\big].
$$

The bracket is at least $2s[r(1+R)-2s^2]>0$, using $ab\ge R$, $v\ge r$, $s^2+v^2\le2s^2$, $a+b\le2s$, and the rational inequality $R(1+R)^2>4s^4$. The sign survives removing the squares because $J$ is positive throughout the rectangle.

At the corner,

$$
J(r,r)=\frac{s-R}{1-R}=q .
$$

The code projected to $S^3\subset e^\perp$ therefore has maximum inner product at most $q<1$. Two selected points cannot project to the same unit vector, since that would give inner product 1. The certified $s16$ row gives $A(4,q)\le\lfloor159841/10000\rfloor=15$.

The previous cutoff $23/50$ is the value recorded in the companion study's certificate data, cited in section 5. The present cutoff is smaller because $R=3/16<(23/50)^2$, so the cap of counted neighbors is larger.

| Ambient dimension | Code cosine | Previous cutoff | New cutoff squared | Projected cosine | Neighbor ceiling |
|---:|---:|---:|---:|---:|---:|
| 5 | 12/25 | 23/50 | 3/16 | 9/25 | 15 |

### Boundary and sharpness of the projection

For a radial square $h\in[0,R]$, take an anchor and two neighbors with both radial products $\sqrt h$ and mutual product $s$. Their unit-diagonal Gram matrix has Schur complement at the anchor

$$
\begin{pmatrix}1-h&s-h\\s-h&1-h\end{pmatrix}
$$

with positive eigenvalues $1-s$ and $1+s-2h$. Its determinant is $(1-h)^2-(s-h)^2>0$. This gives a positive definite Gram matrix of rank three, realizable in $\mathbb R^5$. The anchor products satisfy $\sqrt h\le s$ by $R<s^2$. All comparisons use rational squares.

At $h=R$ the projected product is $q$. For $h<R$, its excess over $q$ is $(1-q)(R-h)/(1-h)>0$. In particular the two programs test $h=R$ and $h=R-1/1000$. For any smaller nonnegative radial cutoff one can take a rational $h$ between its square and $R$. This proves sharpness of the cutoff for the universal projected cosine $q$. The number 15 is an upper bound.

## 5. Sources and scope

Boyvalenkov and Kazakov's Tables 1 and 2 give the historical LP comparisons at $9/20$ and $12/25$. Their Example 2b proves $A(4,1/4)\le12$ by excluding equality at 13. That result applies at $1/4$, below the $27/100$ tested here. [New upper bounds for some spherical codes, Serdica Math. J. 21 (1995), 231 to 238](https://www.math.bas.bg/serdica/1995/1995-231-238.pdf)

Cohn, de Laat and Leijenhorst list the $(4,12,1/4)$ optimum in Table 1.1. Their first five tables are labeled 1.1, 1.2, 1.3, 6.1 and A.1 in version 2. Tables 1.2 and 6.1 give proved and conjectured optima, respectively. [Optimality of spherical codes via exact semidefinite programming bounds, version 2](https://arxiv.org/pdf/2403.16874v2)

Boyvalenkov, Dragnev, Hardin, Saff and Stoyanova report a second-level LP benchmark at cosine $0.44767$ in the $(4,22)$ row of Table 5. The accompanying Levenshtein value is $22.18545$, and the refined bound is 22 at the tabulated algebraic threshold. [Universal bounds for spherical codes: the Levenshtein framework lifted, Math. Comp. 90 (2021), 1323 to 1356](https://arxiv.org/abs/1906.03062)

The three-point dual follows Bachoc and Vallentin's polynomial bound in a rational Chebyshev basis. [New upper bounds for kissing numbers from semidefinite programming, Theorem 4.2](https://arxiv.org/abs/math/0608426)

The cap argument uses projection to an equator and computes the maximum projected product at the lower corner. [Barg and Musin, Codes in spherical caps](https://arxiv.org/abs/math/0606734)

The LP obstruction and the projection estimates follow from the rational atoms and arithmetic in this bundle. Comparing with $U$ and bounding the neighbor count also require the companion three-point values. Both programs verify the embedded companion certificates for those values.

The certificate data come from commit `8a6970252fce62cd122ed7bcfdbbbf0882359768`. [Companion study, pull request 52](https://github.com/Foundation-0/quotient-lp-bounds/pull/52)

The portfolio is a comparison of ordinary pair LP with specified three-point bounds. The LP infimum may lie above the supplied witness objective. Extra constraints on a distance distribution, including integrality or higher-point conditions, can give different bounds. The historical references give context for the comparisons and establish no priority claim for the eleven rows or for the cap cutoff here.

## 6. Replay

The bundle check verifies the manifest, runs the two verifiers and the mutation harness in a read-only copy, and recomputes the receipt. The source mutants exercise live algebra in both engines without loading the receipt or manifest. Certificate edits and injected crashes are counted separately. Every command requires Python 3.10 or later on a POSIX system.

```sh
PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_bundle.py --check
PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_spherical_tightenings.py --pure-math
PYTHONDONTWRITEBYTECODE=1 python3 -I -B independent_oracle.py --pure-math
sha256sum -c SHA256SUMS.txt
```
