# Justification of the screening rules

Use threshold distance throughout. A higher dimensional space contains a subspace of the excluded dimension. The zero vector counts once. Scalar multiples partition nonzero words into orbits of size q−1.

Write C for the k-dimensional code and D for its ordinary orthogonal complement of dimension n−k. Use an additive character χ given by exponentiating the absolute trace divided by the characteristic with factor 2πi. For q=8 the trace of 1 is 1, for q=9 it is 2, and for prime q use the identity. Translation proves the sum of a nontrivial character is zero. A nonzero linear functional on D is onto. Hence the sum over D of χ(x·y) is |D| on C and zero off C. At a single position, summing over nonzero symbols gives q−1 at zero and −1 elsewhere. Thus with
$$K_j(x;N)=[z^j](1+(q-1)z)^{N-x}(1-z)^x$$
the sums of K_j over the weights of C are |C| times the weight-j counts of D, and conversely. Separate indeterminates on disjoint blocks give the product version for split weights.

For a positive constant b and nonnegative coefficients v of positive orders, H=b+Σv_j K_j has sum at least b|C|. If nonpositive at every allowed positive weight its sum is at most H(0). A feasible distribution of this size with mass 1 at zero and all transforms nonnegative proves that the real optimum equals H(0)/b. A ray P=p+Σw_j K_j with nonpositive coefficients except at known zero transforms instead has sum at most p times the size of the chosen side. Nonnegative values outside fixed columns and fixed contribution strictly larger than this upper bound are impossible. These statements follow by multiplying each identity by its coefficient and adding.

Fix a word of weight w and take any coset modulo its span except the zero coset. At each of the w positions exactly one of its q representatives is zero. Each has the same weight t outside. Their weights sum to (q−1)w+qt, at least qd. Thus the q+1 projective weights on each line sum to a multiple of q, including over extension fields. Under (q−1)w<qd the off-support projection has kernel precisely the chosen span. Its image has parameters [n−w,k−1,d−floor((q−1)w/q)]. An exclusion there rules out w. At the actual minimum this argument iterated yields the Griesmer length sum Σ ceil(d/q^i) for 0≤i<k by nesting ceilings. Balls of radius floor((d−1)/2) are disjoint by the triangle inequality and have size Σ binom(n,j)(q−1)^j over j through that radius. At actual minimum e≥d one can set e−d supported coordinates to zero, preserving dimension and attaining d. In binary at odd d appending parity increases the threshold by one. At even d puncture one position first and append parity to obtain an even code at the same parameters. Puncturing fewer than d positions loses at most their number in distance while preserving dimension. Shortening costs at most one dimension per position and preserves distance, since setting a coordinate to zero imposes at most one equation. Padding with zeros is free.

For a line residue test let S be the residues modulo q present among nonzero words of the chosen side of dimension h≥2. Give residue j price p_j. Fix a represented center residue b. Lines through the center partition the other projective points in groups of q by their span with the center. Each group has price at least L_b, the minimum total price of q residues from S summing to −b modulo q. Thus total price over nonzero words is at least (q−1)p_b+(q^(h−1)−1)L_b. Maximize over b. Adding a nonnegative combination U of positive order polynomials to the prices, including U(0) once, cannot decrease this lower bound. Coefficients on known zero transforms can have either sign. A strict upper bound from U(0)+(q^h−1) max_j(p_{j mod q}+U(j)) below this value excludes S. Empty choices exclude S directly. In the verifier S starts as the full set of residues and can contain more classes than actually occur. At each pass compute the bound separately for each possible center b in S. A larger S can only decrease its line minimum and increase the upper bound. Delete a center only when it fails that necessary condition, including the case of no admissible group. Induction shows that every represented center survives. Termination with S empty proves the exclusion, since a space of positive dimension contains nonzero words.

## Binary ranks and signed shifted moments

The derivation below is retained from PR #35. GF(4) occurs only for comparison. The additive character there uses trace x+x².

Let $E$ be either $C$ or $D$ with dimension $h$. Its Gram rank $r$ is for the ordinary product over GF(2) and the Hermitian product $x\cdot\bar y$ over GF(4), where $\bar y=y^2$ entrywise. Write $\ell=h-r$ for the dimension of the radical. It is the same on the two sides. For binary codes the common radical is $C\cap D$. In GF(4) the radicals $C\cap\bar D$ and $D\cap\bar C$ are conjugate. The checker tries every $0\le\ell\le\min(k,n-k)$, subject only to the following proved restrictions.

**Quaternary norm.** Each nonzero symbol has cube one. The Hermitian norm of a word is therefore its weight modulo two. A nonzero Hermitian form has a vector of norm one. If all norms were zero, evaluating on $x+\lambda y$ would force $\operatorname{Tr}(\bar\lambda\,x\cdot\bar y)=0$ for every $\lambda$, forcing every pairing to vanish. Split off a norm-one vector and repeat on its orthogonal complement. The diagonalized form has $r$ ones. Its signed weight sum and even count, including zero, are
$$
 S_E=\sum_{y\in E}(-1)^{\operatorname{wt}(y)}=(-2)^r4^{h-r},
 \qquad R_{\rm even}=(4^h+S_E)/2.
$$
Each diagonal unit gives one zero input and three nonzero inputs. At primal rank one the norm is the cube of a linear functional. Appending that functional changes every odd weight to an even one, preserving dimension and raising an odd distance threshold by one. PR #35 used a prior proof of the longer exclusion for its extension branch at $[116,7,83]_4$.

**Binary phases.** Parity is linear, so the even count is $2^h$ or $2^{h-1}$. On the normalized even primal code put $f(y)=\mathrm i^{\operatorname{wt}(y)}=(-1)^{\operatorname{wt}(y)/2}$. Its polar sign $f(x+y)/(f(x)f(y))$ is $(-1)^{x\cdot y}$ by support intersection. The restricted dot product is alternating, so its rank $s$ is even. To see this, split off a pair with pairing one and zero diagonal, an invertible two-dimensional block, and continue on its orthogonal complement.

The squared-sum calculation below gives $S_C=\sum_{y\in C}f(y)=u2^{k-s/2}$ with $u\in\{0,1,-1\}$. This fixes the two counts at residues 0 and 2 modulo four by their sum and difference. Zero requires a nontrivial radical, and a negative sign requires positive rank since a real character on the entire space has sum zero or $2^k$. In particular a vanishing sum is possible. For example the span of 11 has sum zero.

### Why the shifts have bounded mass

Now take $E=D$, $h=n-k$ and a row generator $G$ for $D$. Use $f(y)=(-1)^{\operatorname{wt}(y)}$ in GF(4) and $\mathrm i^{\operatorname{wt}(y)}$ in GF(2), allowing complex values on $D$. Define
$$
 F(Ge)=\sum_{y\in D}f(y)\chi(y\cdot e).
$$
Here $Ge$ treats $e$ as a column. It indexes the characters bijectively as the index runs through $\mathbb F_q^h$, because $G$ is onto and the trace pairing is nondegenerate. By one-coordinate summation,
$$
 \sum_{\operatorname{wt}(e)=i} F(Ge)
 =\sum_j B_j f(j)K_i(j), \tag{2}
$$
where $f(j)$ denotes the phase at weight $j$. For GF(4) the polar sign is $\chi(x\cdot\bar y)$ by expanding the norm. For GF(2) the same formula holds with trivial conjugation. In $|F|^2$, group the summands by word difference $v$ and sum the polar sign over the other word. This cancels outside the radical $R$ and gives
$$
 |F(Ge)|^2=q^h\sum_{v\in R} f(v)\chi(v\cdot e).
$$
On $R$ the phase is an additive character. There are exactly $q^r$ contributing indices, those inducing its inverse on $R$. They form an affine coset of the annihilator of $R$, of dimension $r$, since a character on a subspace extends by choosing a complementary basis. The squared magnitude there is $q^{2h-r}$. This also proves the binary primal sum formula by using $C$ and the zero shift. The contributing indices span dimension at most $b=r+\mathbf1_{F(0)=0}$. Orthogonality also gives $\sum_s F(s)=q^h$.

**Quaternary sign counts.** The values are real and the nonzero magnitude is $A=2^{2h-r}$. The zero shift has sign $u=(-1)^r$. Exactly $(4^r+\epsilon 2^r)/2$ indices have sign $\epsilon=\pm1$, by taking the sum and difference of the counts. Use $\phi_i(j)=(-1)^j$ for all orders.

**Binary sign counts.** Set $z=(1+\mathrm i)^n/2^{\lfloor n/2\rfloor}=a+\mathrm i b_0$. At order $i$ use the real projection
$$
 \phi_i(j)=\Re\big(\overline{\mathrm i^{i\bmod2}z}\ \mathrm i^j\big).
$$
This is an integer in $\{-1,0,1\}$. Translating $y$ by the all-ones word of $D$ gives $F(Ge)=(-1)^i\mathrm i^n\overline{F(Ge)}$ for $\operatorname{wt}(e)=i$. Hence $\bar z F$ is real at even shifts and purely imaginary at odd shifts. Since $r=n-2k+s$ has the parity of $n$, the magnitude in the selected projection at contributing indices is $A=2^{h-\lfloor r/2\rfloor}$. At shift zero the sign agrees with the primal sign $u$, including zero. Indeed the one-coordinate transform at $\mathrm i$ gives
$$
 F(0)=2^{-k}(1+\mathrm i)^n\sum_{x\in C}(-\mathrm i)^{\operatorname{wt}(x)}
     =2^{-k}(1+\mathrm i)^n S_C.
$$

The parity of a shift is well-defined on its index, since the kernel $C$ is even. If $D$ contains an odd word then the all-ones vector is outside $R$, and evaluation at that vector splits the contributing coset evenly. If $D$ is even, $F$ is real, so only shifts with $n+2i\equiv0\pmod4$ can contribute. Thus the number of contributing indices at parity $i$ is at most $L_i=2^r$ when $4\mid(n+2i)$ and $\lfloor2^r/2\rfloor$ otherwise. Project the sum of all $F$ values onto the selected axis. Opposite-parity shifts project to zero. At most
$$
 \left\lfloor (L_i+\epsilon\,\phi_i(0)2^h/A)/2 \right\rfloor
$$
indices have the projected sign $\epsilon$. In particular the coefficient at odd orders is $-b_0$, which is needed for the length-125 exclusion.

### From indices to a Krawtchouk inequality

For $1\le i<d$ the zero index is absent from the sphere because $\ker G=C$. In the corresponding sign count above subtract one for the zero index if its sign is $\epsilon$ and it belongs to this projection (always in GF(4), even $i$ in binary). Call the result $m$. A negative putative capacity can only belong to an impossible branch and is replaced by zero. Each fiber of $G$ on the sphere has distance at least $d$. A constant-weight family of weight $w$ and length $N$ has at most
$$
 J(N,w)=
 \begin{cases}
 1 & 2w<d,\\
 \lfloor (q-1)N J(N-1,w-1)/w\rfloor & 2w\ge d
 \end{cases}
$$
members. The base follows from the triangle inequality. Among the $(q-1)N$ coordinate and nonzero-symbol choices, one occurs on at least a fraction $w/((q-1)N)$ of the words. Delete it from those words to prove the recursion.

Consequently (2) implies
$$
 \epsilon\sum_j B_j \phi_i(j)K_i(j)
 \le U_{i,\epsilon}=A\min\left((q-1)^i\binom ni,\ mJ(n,i)\right).
$$
When $(b+1)i<d$ take the further minimum inside the parentheses with $\sum_{t=1}^i(q-1)^t\binom bt$. Indeed, $b+1$ independent contributing vectors would have dependent images and yield a nonzero kernel vector of weight at most $(b+1)i$. The vectors thus span dimension at most $b$. Projecting injectively onto information coordinates cannot increase weight, which proves the extra count.


### Additional nonbinary moment cuts

Let G generate D of size M, and V_i count vectors of weight i. The function
$$F_i(Ge)=\sum_{y\in D}\chi(-e\cdot y)K_i(\mathrm{wt}(y))$$
equals M times the number of x of weight i with Gx=Ge, by the same character sum. Each such fiber has minimum distance at least d. Summing over e of weight l gives
$$\sum_j B_j K_i(j)K_l(j)\le M V_l J(n,i).$$
This also works at l=0. Use the Johnson recurrence above. A second bound at any recurrence step comes from the average distance including self-pairs. For L words of weight w in length N, at coordinate a with s_a nonzero symbols the contribution to total ordered distance is at most 2Ls_a−qs_a²/(q−1), by minimizing the sum of squares of the nonzero symbol counts. Since Σs_a=Lw, the mean is at most 2w−qw²/((q−1)N) by the sum of squares inequality. The lower bound d(1−1/L) therefore gives the additional floor of d divided by d minus that upper mean whenever the denominator is positive. Subtracting a nonnegative multiple of each product in a line price proof subtracts at most the same multiple of its stated upper bound from the guaranteed total.

For q=p^m in {8,9} write field coordinates in a prime-field basis. A weight residue equals the sum of nonzero indicators modulo p. Each indicator is one minus the product over m components of one minus the component to power p−1. Over nine one may equivalently use the square of the Hermitian norm x·x³ on each symbol. Thus the indicator of one represented residue has degree at most m(p−1)² in mh variables, by raising a difference to power p−1 and subtracting from one. Reduction by X^p=X preserves the function and does not increase degree. A nonzero reduced polynomial of degree D on N variables has at least p^(N−D/(p−1)) nonzeros. Indeed take the leading coefficient in one variable of degree a. It has degree at most D−a. Wherever nonzero the slice has at least p−a nonzeros by the root bound, and p−a≥p^(1−a/(p−1)) by concavity of log. Induct starting with a nonzero constant. Thus the number of nonzero words with the center residue modulo p is at least q^max(0,h−p+1) minus one if the residue is zero. A separate nonnegative price for this event can be added to the point prices and its guaranteed mass to the lower bound. This proof uses the trace-coordinate or polynomial basis equivalently since the trace pairing is nondegenerate.

### Cap cut

For odd q, at most q+1 points of a projective plane have no three collinear. Indeed the q+1 lines through a selected point give at most q+2. At equality every line containing a selected point is a secant. Through an external point these lines partition the odd number q+2 into pairs, impossible. In projective three-space the q+1 planes through two fixed points then accommodate at most 2+(q+1)(q−1)=q²+1 such points. The counts follow by quotienting out a point or a line and counting one-dimensional subspaces of a two-dimensional vector space. A parity check of redundancy four at distance four has nonzero, pairwise independent columns with no dependent triples, so the cut applies.
