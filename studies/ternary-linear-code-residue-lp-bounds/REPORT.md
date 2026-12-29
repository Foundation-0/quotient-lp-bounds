# Exact upper bounds for ternary linear codes

**485 strict reductions of Grassl's dimension ceiling, including 100 candidates beyond the prior work located.** The other 385 reproduce earlier results. The comparison uses the complete Grassl GF(3) table retrieved on 2026-12-29 at 17:28:53 UTC. The proofs are independent of its upper bounds. Priority remains open for the 100 candidates.

Five upper bounds meet explicit constructions. The verifier computes the minimum weight and checks the number of distinct codewords in each construction. The short cubic certificates below suffice for the four N1 equalities.

| $n$ | $d$ | Grassl interval for $k$ | Proved $k_3(n,d)$ | Enumerated witness | Tag |
|---:|---:|---:|---:|---|---|
| 57 | 35 | 6–7 | **6** | $[57,6,36]$ | N1 |
| 79 | 51 | 5–6 | **5** | $[79,5,52]$ | N0 |
| 99 | 62 | 7–8 | **7** | $[99,7,62]$ | N1 |
| 108 | 68 | 7–8 | **7** | $[108,7,69]$ | N1 |
| 111 | 70 | 7–8 | **7** | $[111,7,71]$ | N1 |

[All 485 rows](#complete-results) · [Machine-readable results](certificates/claims.csv) · [Exact LP frontier](certificates/frontier.csv) · [Per-case mechanisms](verification/mechanisms.csv) · [Independent verifier](verify_ternary_duals.py) · [Source audit](prior_art/literature/FINDINGS.md) · [Checksums](SHA256SUMS)

## What was proved

Here $[n,k,d]$ means a ternary linear code of dimension $k$ and distance **at least** $d$. Excluding it also excludes all larger dimensions by taking a subcode. One can pad with zero columns, so an exclusion gives $n_3(k,d)\ge n+1$.

Of the 6,363 requested $(n,d)$ pairs in the rectangle, 1,275 have $d>n$ and no positive dimension. Among the remaining 5,088, the table has 1,500 equal endpoints and **3,588 open cells**. Every open cell has an exact ordinary LP optimum with matching rational primal and dual witnesses. The portfolio lowers 432 dimension ceilings by one and 53 by two. Of the 485 improved cells, 480 still have room between the proved ceiling and the tabulated lower bound. No blanket claim of optimality is made for those 480 or for the 3,103 unchanged open cells.

| Selected proof | Strict Grassl reductions | N0 | N1 |
|---|---:|---:|---:|
| Ordinary Delsarte LP | 368 | 368 | 0 |
| LP with certified residual zeros | 17 | 14 | 3 |
| Dual residue counts | 13 | 0 | 13 |
| Dual residue counts with shifted moments | 54 | 0 | 54 |
| Shifted moments with constant-weight fiber bounds | 3 | 0 | 3 |
| Primal residue counts | 19 | 0 | 19 |
| Primal residue counts with extension | 8 | 2 | 6 |
| Projective lines and integer counts | 1 | 1 | 0 |
| Puncturing consequences | 2 | 0 | 2 |
| **Total** | **485** | **385** | **100** |

N0 means a previously reported bound was located, even when the pinned Grassl table is weaker. N1 means a rigorous strict improvement over Grassl and the additional tables checked, with no matching earlier result identified by the recorded searches. Six of the N1 cases use extension and two use puncturing. The count is of table cells, so related consequences can appear together. No N2 or definitive first-publication claim is made. The scope is ternary. The optional binary and quaternary comparisons were left out.

## Four short proofs of exact values

Let $K_j(i)$ be the ternary Krawtchouk polynomial defined below. For each row form
$$
F(i)=p_{i\bmod3}-aK_1(i)-bK_2(i)-cK_3(i).
$$
All $a,b,c$ are nonnegative. For a hypothesized code let $R_s$ count all codewords, **including zero**, whose weight is $s$ modulo 3. The row is a contradiction whenever $p\cdot R<F(0)$, because $F(i)\ge0$ for all permitted nonzero weights and the MacWilliams inequalities imply $F(0)\le\sum_i A_i F(i)\le p\cdot R$. Negative values of $F(0)$ are allowed in this form of the argument.

| Excluded triple | $(a,b,c)$ | $(p_0,p_1,p_2)$ | $F(0)$ | Required omitted weight |
|---|---|---|---:|---|
| $[57,7,35]$ | (62,8,1) | (−226,−340,5) | −292446 | 43 |
| $[99,8,62]$ | (91,8,1) | (−366,−378,−66) | −1428408 | none |
| $[108,8,68]$ | (100,8,1) | (−432,−444,−132) | −1840176 | none |
| $[111,8,70]$ | (103,8,1) | (−466,−154,−454) | −1993212 | none |
| $[111,8,70]$ | (467,41,5) | (−1787,−1391,−1346) | −9979281 | none |

Weight 43 at length 57 would give $[14,6,7]$. Its distance cannot be 8 since $g_3(6,8)=15$. A word of weight 7 would give $[7,5,3]$, contrary to $15\cdot3^5>3^7$ by radius-one packing. This chain uses only the strict residual lemma.

Enumerate the possible $R$ by the three-entry recursion below. For the first three triples set aside the rank-one branch with $R_1=0$. The minimum over the other branches of the best $F(0)-p\cdot R$ is respectively **32688, 115614, 136872**. For length 111 use both rows and all branches. The corresponding minimum is **13122**. The verifier computes each sign on every required integer column.

The rank-one exception has weight form $2\ell^2$. Appending the coordinate $\ell$ raises the distance by at least one since $d\equiv2\pmod3$. For the resulting length $N=n+1$, the following $H(i)=D+v_1K_1(i;N)+v_2K_2(i;N)+v_3K_3(i;N)$ is nonpositive on $d+1\le i\le N$. Consequently $3^k\le H(0)/D$, contradicted in each row.

| Extension | $(D,v_1,v_2,v_3)$ | $H(0)/D$ | Required size |
|---|---|---:|---:|
| $[58,7,36]$ | (148,57,8,1) | 76626/37 | 2187 |
| $[100,8,63]$ | (276,90,9,1) | 124173/23 | 6561 |
| $[109,8,69]$ | (351,99,9,1) | 5451 | 6561 |

These small integers are checked independently in `compact()`. The main results table also gives the distinct certificates obtained during the sweep. The smaller proofs remove several redundant exclusions.

**Lower bounds.** [Generator rows](certificates/lower.json) are strings of trits. For 57 the eight length-seven blocks come from Grassl's quasi-twisted construction, using six successive shifts modulo $x^7-2$ followed by a zero column. At 79 evaluate the five affine basis functions $1,x_1,\ldots,x_4$ on the first 79 lexicographic points of $\mathbb F_3^4$. For 99 and 111 remove the last column of the supplied length-100 and length-112 matrices. At 108 use the stored matrix directly. Enumerating all $3^k$ linear combinations certifies dimension as well as distance.

## Exact proof system

### MacWilliams and a two-sided LP certificate

Write $A_i$ and $B_j$ for the weight frequencies of $C$ and $C^\perp$, respectively, with $A_0=B_0=1$. Put $M=3^k$. For $0\le j,i\le n$,
$$
 K_j(i)=[z^j] (1+2z)^{n-i}(1-z)^i
 =\sum_t(-1)^t2^{j-t}{i\choose t}{n-i\choose j-t}.
$$
Here and below out-of-range binomial coefficients vanish. A nonzero coordinate of a word contributes the sum of the two nontrivial character values, equal to $-1$. A zero coordinate contributes 2. Summing the product over $C$ cancels all characters except those indexed by $C^\perp$, each contributing $M$. Thus
$$
 \sum_i A_iK_j(i)=MB_j,\qquad \sum_j B_jK_i(j)=3^{n-k}A_i.
$$
In particular the second transform vanishes at $1\le i<d$. Both formulas can also be obtained by counting the three dot products, as in the integer argument below.

For allowed nonzero weights $X$, maximize $1+\sum_{i\in X}A_i$ over nonnegative real $A_i$ with nonnegative transforms in every order. For the ordinary LP take $X=\{d,\ldots,n\}$. A dual consists of integers $D>0$ and $v_j\ge0$ with
$$
 H(i)=D+\sum_{j=1}^n v_j K_j(i)\le0\quad(i\in X),\qquad t=H(0).
$$
Then $D M\le\sum_i A_i H(i)\le t$. The stored format is $[t,D,a,\alpha,v]$, with sparse maps for $a,v$. The verifier supplies $A_0=1$, tests $A_i=a_i/\alpha$ in every primal inequality, checks every dual column and requires $D(\alpha+\sum_i a_i)=\alpha t$. Hence the real optimum equals $t/D$ exactly. It can exceed a power of three even when a linear code of that size is impossible. A threshold claim needs strict $t<D3^{k_*}$, where $k_*$ is the **smallest** excluded dimension in the row. A restricted LP with exclusions proved for dimension $k$ is used only to exclude that $k$ and larger dimensions via subcodes.

Equivalently, in a nonnegative-variable system $Lx=b$, a rational $y$ with $y^\top L\ge0$ and $y^\top b<0$ gives $0\le y^\top Lx<0$. To see the signs for the more general polynomials below, write $P$ for a linear combination of exact rows and rows bounded above, with nonnegative multipliers for upper bounds. If its aggregate is at most $U$, remove the unit mass at zero. Nonnegative $P(i)$ on all remaining columns gives $0\le\sum_{i>0}P(i)x_i\le U-P(0)$. The right side is strictly negative in a certified branch. The slack-variable coefficients are the nonnegative inequality multipliers. No tolerance enters this test.

### Residuals, projectivity and rounding

For $c$ of weight $w$ and $z$ outside its span, let $t$ count the nonzeros of $z$ off the support of $c$. Across $z,z+c,z-c$ the weight sum is $2w+3t\ge3d$. If **$2w<3d$**, then $t>0$ and puncturing the support has kernel precisely $\langle c\rangle$. Its image has length $n-w$, dimension $k-1$ and distance at least $h=d-\lfloor2w/3\rfloor$. At equality or above the dimension conclusion can fail. No residual exclusion crosses this boundary.

Applying this lemma at the true minimum weight and iterating yields $n\ge g_3(k,d)=\sum_{i=0}^{k-1}\lceil d/3^i\rceil$ by monotonicity and nesting of ceilings. Another leaf is disjoint Hamming balls, requiring $3^k\sum_{i=0}^{\lfloor(d-1)/2\rfloor}2^i{n\choose i}\le3^n$. A third leaf is the finite cap proof below. All further residual claims must reference an already proved impossibility at the exact child triple. [Dependencies](certificates/dependencies.json) stores 59 ordered auxiliary proofs. The kernel admits a node only after its children pass. The [restricted LPs](certificates/residual.json) and [primal branches](certificates/primal.json) use that completed dictionary. A longer rank-one extension is allowed only when already proved independently. A node may have the same parameters as another result elsewhere in the portfolio. No edge consults the live upper bound or an unverified result. The disputed $[33,18,10]$ exclusion is never assumed.

A zero column yields $[n-1,k,d]$ by deletion. A dual word of weight $j$ means the $j$ indicated generator columns have rank at most $j-1$. Shortening there yields dimension at least $k-j+1$ at length $n-j$. This justifies setting $B_j=0$ when that shorter code is excluded. In particular, a dependent pair gives the $B_2$ test. The general LP uses nonnegativity throughout. Each of the 3,588 supplied ordinary primal optima already has $B_1=B_2=0$, so adding both equalities keeps that optimum. For the length-79 argument both equalities follow from explicit impossibilities. Duplicated columns cannot simply be discarded while preserving distance.

For positive weights the involution $c\mapsto-c$ has no fixed point. Both enumerators therefore have even entries off zero. The exact identity
$$
 t-DM=\sum_{i\in X}(-H(i))A_i+M\sum_{j\ge1} v_jB_j
$$
gives an even upper bound $2\lfloor(t-DM)/(2p)\rfloor$ on each count of positive price $p=-H(i)$ or $Mv_j$. In [frontier.csv](certificates/frontier.csv) the last columns list nontrivial caps as weight=bound, conditional on $k$ being the old ceiling. A blank can also mean the LP already excludes that ceiling. Seven cells give additional primal zeros and 2,161 give dual zeros. These are one pass of valid cuts. The length-79 proof uses integer projective counts critically. We do not claim the full integer hull. A multiple of three for $d$ alone is insufficient for weight divisibility, as the direct sum of repetition codes of lengths 3 and 4 shows.

### Weight modulo three and the two kinds of rank tests

For a code of dimension $h$ with row generator $G$, let $H=GG^\top$ over $\mathbb F_3$ (here $H$ is a matrix) and $Q(x)=x^\top Hx$. Squares of nonzero trits are 1, so $Q$ is the weight of $x^\top G$ modulo three. The radical represents the hull, of dimension at most $n-h$. Thus $r=\operatorname{rank}H\ge\max(0,2h-n)$. Diagonalization is elementary. If the form is nonzero there is a nonzero norm by polarization, so split off its line and take its orthogonal complement. Every nonzero diagonal unit $s$ is 1 or 2.

Start with $(1,0,0)$. For each of $r$ units replace $R_a$ simultaneously by $R_a+2R_{a-s}$, taking subscripts modulo 3. Multiply by $3^{h-r}$ after adjoining the radical. This enumerates a superset of all possible triples $R$ of residue counts. For rank zero all weights are multiples of three. For rank one with $R_1=0$, the form is $2\ell^2$ for a nonzero linear functional. When $d\equiv2\pmod3$, the minimum allowed words have $\ell\ne0$, so the extended code has parameters $[n+1,k,d+1]$. This argument does not require that weight $d$ occurs.

* **Primal and Extend.** Set $h=k$. For each histogram the verifier finds a polynomial $P(i)=p_{i\bmod3}+\sum_{j\ge1}w_j K_j(i)$ nonnegative on allowed positive weights. The stored $w_j$ are nonpositive unless the corresponding dual frequency has been proved zero. Its aggregate is at most $p\cdot R$. The rank-one exception in Extend is handled by the independently certified child. A primal row stores $[p,w,P(0)]$.
* **Gauss.** Use $G$ for $D=C^\perp$, now of dimension $h=n-k$. For $1\le i<d$ the sum of $K_i(j)$ over $D$ is exactly zero. Therefore $P(j)=p_{j\bmod3}+\sum_{i=1}^{d-1} w_i K_i(j)$ has aggregate $p\cdot R$ for arbitrary signed $w_i$. Its nonzero columns must be nonnegative. Reject a histogram when $P(0)>p\cdot R$. The two vectors and $P(0)$ are in [gauss.json](certificates/gauss.json).

Different rays may dispose of different branches. For example $[52,38,9]$ has ordinary optimum $449602626341384283989781/332519>3^{38}$. The two residue rays together handle 29 dual histograms. Dropping the second leaves the rank-two histogram $(531441,2125764,2125764)$ uncovered by the first.

### Shifted moments and the Johnson refinement

Here $G$ still generates $D=C^\perp$, $T=3^h$, $L=\operatorname{im}(GG^\top)$, and $R$ is the histogram on $D$. For $1\le i<d$ and residue $a$, define
$$
 Z_{i,a}=\sum_{j=0}^n B_j\big(3[j\equiv a\pmod3]-1\big)K_i(j).
$$
We bound $uZ_{i,a}$ for either sign $u\in\{-1,1\}$. The proof can be read entirely as integer counting.

For fixed $x$ and all $e$ of weight $i$, count how often $x^\top Ge$ is 0, 1 or 2. The last two counts are equal. The first minus the second is $K_i(j)$ where $j=\mathrm{wt}(x^\top G)$. Indeed a coordinate outside the support contributes the factor $1+2z$, and one in the support contributes $1-z$ to this difference, by convolution of the three counts. Thus summing $3[Q(x)+x^\top Ge=a]-1$ first over these $e$ and then over $x$ gives $Z_{i,a}$.

Reverse the sums. When $Ge\notin L$, a vector in $\ker H$ pairs nontrivially with $Ge$ because $H$ is symmetric. Translating by this vector cycles the residues evenly, giving zero. When $Ge=2Hz$, completing the square gives $Q(x)+x^\top Ge=Q(x+z)-Q(z)$. This contributes $3R_{a+Q(z)}-T$. Let $C_i$ upper-bound the number of weight-$i$ vectors mapping into $L$. The maximum below is nonnegative because the three arguments sum to zero. We obtain
$$
 u Z_{i,a}\le C_i\max_{s=0,1,2}u(3R_s-T).
$$

No weight-$i$ vector maps to zero since $\ker G=C$ has distance at least $d$. For **Fourier**, use $2i<d$, making the map injective on that sphere by the triangle inequality. Hence $C_i\le\min(2^i{n\choose i},3^r-1)$. Also, if $(r+1)i<d$, any $r+1$ independent contributing vectors would give a nonzero relation in $C$ by dependence of their images, with weight at most $(r+1)i$. They therefore span dimension at most $r$ and a basis covers at most $ri$ coordinates. Take the further minimum with $2^i{ri\choose i}$.

For **Johnson**, allow all $1\le i<d$. Each fiber is a constant-weight code of mutual distance at least $d$. Put $J(N,w)=1$ for $2w<d$ and otherwise
$$
 J(N,w)=\left\lfloor 2N J(N-1,w-1)/w\right\rfloor.
$$
Among the $2N$ signed nonzero coordinate choices some choice occurs on at least $w/(2N)$ of the words. Keeping those words and deleting that common coordinate proves the recursion. Use $C_i\le\min(2^i{n\choose i},(3^r-1)J(n,i))$. When $(r+1)i<d$, project the span above injectively to systematic positions. Weight cannot increase, so also take the minimum with $\sum_{j=1}^i2^j{r\choose j}$.

The [Fourier](certificates/fourier.json) and [Johnson](certificates/johnson.json) rays store $[p,w,E,P(0)]$. For every tuple $(i,a,u,c)\in E$ add $cu(3[j\equiv a]-1)K_i(j)$ to the Gauss polynomial with $c>0$. Add $c C_i\max_s u(3R_s-T)$ to the aggregate upper bound $p\cdot R$. Every ray is checked on all nonzero columns, including columns absent from a solver basis. Every rank and type must have a strictly separating ray. The Fourier argument applies to the auxiliary nodes of kind `four` as well.

## A finite residual leaf from projective caps

There is no ternary $[n,k,d]$ with $n\ge21$, $n-k\le5$ and $d\ge4$. In a parity-check matrix, any set of at most three columns must be independent. Pad with zero rows to five rows if needed. Any 21 columns would define 21 distinct points of $\mathrm{PG}(4,3)$ with no three collinear, called a cap. We exclude such a set by the following small finite computation, reproduced by `verify_cap()`. In particular it proves the exclusions $[22,17,4]$ and $[28,23,4]$.

**A large hyperplane section is forced.** For each hyperplane let $i$ denote its intersection size with a hypothetical 21-cap. Write $i^{\underline j}$ for the falling factorial. For $0\le j\le3$, each ordered $j$-tuple of distinct points is independent and lies in $(3^{5-j}-1)/2$ hyperplanes. Counting the incidences gives
$$
\sum i^{\underline j}=21^{\underline j}(3^{5-j}-1)/2.
$$
The four sums are $121,840,5460,31920$. The cubic
$$
(8-i)(i-3)(i-4)=96-54i+12i^{\underline2}-i^{\underline3}
$$
is nonnegative at all integers from 0 to 8 but its sum is $-144$. Hence some hyperplane meets the cap in at least nine points.

**The checker enumerates all possible sections.** Take the chosen hyperplane as the hyperplane at infinity. A cap in a projective plane has at most five points, since there are four lines through one point and each contains at most one more cap point. Thus the section spans its hyperplane. Choose four independent representatives as coordinate basis vectors of $\mathbb F_3^4$. Normalize each additional vector by making its first nonzero entry 1. Of the 40 projective points, discard the basis and all other points on lines between basis points. Recursively add points in increasing order, discarding the two remaining points of each newly formed line. For independent representatives $u,v$, these are $[u+v]$ and $[u-v]$. Prune only when the chosen points and all remaining candidates together cannot reach nine. This yields 144 sections of size nine, 24 of size ten and none larger. Acting with all signed coordinate permutations partitions these sections into two orbits of size-nine sections and one orbit of size-ten sections. Each transformation extends to the ambient projective space by fixing the fifth coordinate.

**No affine extension completes a 21-cap.** For each of the three representatives $H$, the remaining points have unique affine representatives $(x,1)$ with $x\in\mathbb F_3^4$. Translation fixes all points at infinity and makes one affine point the origin. Two distinct affine points $x,y$ are admissible together only when $[x-y]\notin H$. The only other affine point on their line is $-x-y$. The checker starts with the origin and tries the remaining points in increasing order, removing inadmissible differences and the third points from every newly formed pair. It prunes only if the current size plus all remaining candidates cannot reach $21-|H|$. This covers every affine completion because each completion has an increasing ordering. In 348,449 recursive calls across the three cases none reaches the required size. The incidence contradiction and both enumerations use integer arithmetic.

## A projective-line certificate for the length-79 table gap

At length 79, the pinned ternary table gives distances 52, 50–51 and 49 at dimensions 5, 6 and 7, respectively. We prove that $k_3(79,51)\le5$. Together with the table's lower bound this gives equality. **This is a table correction with published precedent.** Hamada and Watamori's [1998 article, Theorem 1.2](https://www.sciencedirect.com/science/article/abs/pii/S0378375898000408) already proves the nonexistence result. The abstract and theorem statement were checked in the publisher preview. The local Crossref and OpenAlex receipts preserve bibliographic metadata. The following argument is self-contained and does not rely on the article or the table for a nonexistence premise.

### The linear inequalities

Write $[n,k,d]$ for a ternary linear code of dimension $k$ and minimum distance at least $d$. Work with projective messages, so each pair $\{c,-c\}$ contributes once and $a_i=A_i/2$ is an integer for $i>0$. A generator matrix is projective here if each column is nonzero and any two columns are independent. In that case the zeroth, first and second weight sums are
$$
T_k=(3^k-1)/2,\qquad U=n3^{k-1},\qquad Z=U+2n(n-1)3^{k-2}.
$$
A fixed coordinate is nonzero on $3^{k-1}$ projective messages. Two specified coordinates are both nonzero on $2\cdot3^{k-2}$. These are the first two MacWilliams moments for $B_1=B_2=0$. Put $E=U-dT_k$ and $V=Z-2dU+d^2T_k$. Thus $E$ and $V$ sum the excess $i-d$ and its square.

Fix a projective codeword $[c]$ of weight $w$. The lines through it partition all the other projective messages into $T_{k-1}$ triples, with weights $a,b,e$ on a typical triple. Each line corresponds to a projective message modulo the span of $c$. Write $t$ for the weight of that message restricted to the $N=n-w$ coordinates where $c$ vanishes. On the support of $c$, two of the three representatives $z,z+c,z-c$ are nonzero at each position. Consequently
$$
a+b+e=2w+3t,\qquad 0\le t\le N.
$$
The $N$ column functionals descend to the quotient, still nonzero and pairwise independent. Thus the sums of $1,t,t^2$ over the triples have the same formulas $T_{k-1},U',Z'$ with parameters $(N,k-1)$. This holds even if the projected code has a kernel, since the count is over messages. Only when $2w<3d$ do we invoke the usual dimension-$k-1$ residual lemma. Indeed every independent $z$ has $3t\ge3d-2w>0$ by the displayed identity.

For $F=(a-d)^2+(b-d)^2+(e-d)^2$, the required sum is $V-(w-d)^2$. A polynomial $P(t)=p_0+p_1t+p_2t^2$ majorizing $F$ for each admissible triple gives the LP dual inequality
$$
V-(w-d)^2\le p_0T_{k-1}+p_1U'+p_2Z'.
$$
Equivalently, take the nonnegative triple counts as primal variables and the four equality rows $1,t,t^2,F$. The multipliers $(p_0,p_1,p_2,-1)$ give nonnegative column evaluations. A negative evaluation on the required moments is a Farkas contradiction. The universal majorant $P(t)=(3t+2w-3d)^2$ follows by squaring the sum of three nonnegative excesses.

### Two prior impossibilities

* A $[77,5,51]$ must be projective. A zero column would give length 76 with $g_3(5,51)=77$. A dependent pair would yield a shortened code of length 75 and dimension at least 4, while $g_3(4,51)=76$. Its moments are $E=66,V=792$. For each weight $51\le w\le76$ impose $77-w\ge g_3(4,51-\lfloor2w/3\rfloor)$. Only $51,54,63$ survive. For $w=77$ the line majorant gives $792-26^2=116\le40$, impossible. On the remaining weights $(i-51)^2\le12(i-51)$, with equality only at 51 and 63. Since $V=12E$, only these two weights can occur. Then $12a_{63}=66$, contradicting integrality.
* A $[13,5,7]$ must have a word of weight 7 since $g_3(5,8)=14$. Its residual would be $[6,4,3]$. Disjoint radius-one balls require $3^4(1+2\cdot6)\le3^6$, which fails.

### The final exclusion

In a putative $[79,6,51]$, any dependent column pair, including a pair containing a zero, would yield a $[77,5,51]$ by shortening and taking a subcode. Hence $E=633,V=6111$. The single-step residuals at weights $61,62,67$ have $(N,d')=(18,11),(17,10),(12,7)$, respectively. The required dimension-5 Griesmer lengths are $19,18,13$. Weights $64,65,66$ would yield $[15,5,9],[14,5,8],[13,5,7]$ respectively, each puncturable to $[13,5,7]$ without losing dimension.

For $68\le w\le79$ use the universal majorant. The separation is
$$
6111-(w-51)^2-\big[9\cdot27N(1+2N)+6(2w-153)81N+121(2w-153)^2\big]\ge256.
$$
The minimum occurs at 68. This leaves 63 as the largest possible weight.

For $w=63$ the residual has parameters $[16,5,9]$. It cannot have weight $t=13$ because a second residual would be $[3,4,1]$. Put $x=t-9\in\{0,1,2,3,5,6,7\}$. The three excesses lie between 0 and 12 and sum to $3x$. Moving mass towards the largest excess until it reaches 12 can only increase their sum of squares. Thus $F\le9x^2$ for $x\le3$ and $F\le144+9(x-4)^2$ for $x\ge5$. Evaluating the seven integers gives the common majorant
$$
F\le(9x^2+108x)/5=(9t^2-54t-243)/5.
$$
The projected moments are $\sum x=207$ and $\sum x^2=729$. The majorant sums to $28917/5$, strictly below the required $6111-12^2=5967$ by $918/5$. This excludes weight 63. All remaining weights are at most 60, so $(i-51)^2\le9(i-51)$ and $V\le9E$. The strict contradiction is $6111-9\cdot633=414>0$.

The decisive step is excluding $t=13$. At $x=4$ a triple of excesses $(12,0,0)$ would need a majorant of at least 144, while the refined polynomial gives $576/5$. The secondary Griesmer exclusion removes precisely that obstruction. All proof inputs precede their use. The complementary lower bound is also checked directly from a generator matrix.

## Why the bounds change

[Mechanisms for every row](verification/mechanisms.csv) names the excluded dimension, the ordinary optimum, each residual child, the Krawtchouk orders used and the columns where a stored polynomial would fail if the zeros were restored. For the ordinary and restricted LPs it records the positive primal support. At those weights complementarity forces equality in the chosen polynomial. For the rank tests it records the number of rays and any shifted orders or extension child. A failed column refers to that particular certificate. It need not be necessary for every possible proof.

1. **Which old bounds already follow from the continuous LP?** The plain real optimum crosses the dimension threshold in 368 cells, matching the MinT improvements. Both sides of the optimum were reconstructed for every open cell. More precision alone cannot turn a matching feasible witness above threshold into a smaller optimum.
2. **What does the residual step add?** In 161 cells at least one weight is certified absent. In 72 the optimum strictly falls. The restricted LP excludes the tested dimension in 28 of those 161, including 11 already excluded by the ordinary LP. This gives **17 additional** cells. In the table below every listed bad weight has positive value under the stored $H$, while all restored weights not listed have nonpositive value. This identifies a sufficient subset of the excluded weights for each selected LP dual.

| Lengths | $d$ | Bad columns | Reason at the next level |
|---|---:|---|---|
| 39–41 | 15 | 19 | Residual distance 3, disjoint balls at redundancy 3 |
| 46 | 24 | 28, 29 | The two children $[18,11,6]$ and $[17,11,5]$ fail the shifted moment tests |
| 49 | 15 | 16 | Ordinary LP excludes $[33,26,5]$ |
| 50–53 | 18 | 22 | Redundancy 5 and distance 4 force a nonexistent cap |
| 59–60 | 21 | 25 | Sphere packing at distance 5 |
| 59–63 | 23 | 28 | At 59 the child is $[31,24,5]$. At 60 it is $[32,25,5]$. Both fail the shifted tests. Length 61 uses the ordinary LP on $[33,26,5]$ and 62–63 use packing |
| 76 | 25 | 25 | The child $[51,37,9]$ fails the shifted test |

3. **Why does the minimum-weight exclusion matter at length 76?** With $A_{25}=0$, a code would need distance at least 26. The LP on that support already rules out $3^{38}$ words. The auxiliary theorem at length 51 is available before the parent is tested. At length 59 and distance 23 the decisive word is heavier than the minimum. The proof of the auxiliary $[31,24,5]$ exclusion has minimum normalized separation $3424777914854593/223181360784821062$. This outside-rectangle result is not counted among the 485.
4. **What if the ordinary LP is still feasible?** Its frequencies may have impossible residue totals. On the dual side, fixing those totals resolves 13 cells. In 54 more the proof uses the restrictions on low-weight shifts landing in the Gram image. In three further cells the Johnson recursion permits higher orders. For example the $[105,73,19]$ certificate uses shifted orders up to 12, beyond the injective range $i\le9$. Its consequence $[106,73,20]$ would puncture to the excluded triple. The other selected puncturing consequence is $[74,49,16]\to[73,49,15]$. Puncturing loses at most one unit of distance and no dimension when the starting distance is at least two.
5. **Why test the primal side separately?** At small dimension its norm histograms are especially restrictive. The 19 Primal and eight Extend rows include 25 N1 results. The reduced cubic proofs show that at 99, 108 and 111 the listed residuals can even be omitted. At length 57 the forbidden 43 really is a sign obstruction to the displayed cubic. A surviving rank-one histogram can carry its own obstruction at length $n+1$. For the remaining exceptional case at 79, line moments and parity resolve a forced two-weight equality.
6. **Where is the next barrier?** Among unchanged cells the smallest ratios of the archived restricted optimum to the old threshold occur at $[115,50,41]$, $[111,45,42]$ and $[96,55,26]$. For another example, the ratio exceeds one by exactly $20526207848673031/3978992762136901953$ at both $[99,28,46]$ and $[100,29,46]$. A natural next test would couple the counts of shifts in the same Gram image across different orders. The proof here bounds those counts separately. No code existence is inferred from relaxed feasibility.

### Discovery scope and numerical pitfalls

The [search](search/discover.py) used SciPy HiGHS to propose bases and candidate separating directions. With $N_i=2^i{n\choose i}$ it scales the kernel by $\sqrt{N_i/N_j}/3^{n/2}$ at entry $(j,i)$, and can switch to the inverse transform and minimize dual size. The two directions are related by the involution of the MacWilliams transform up to $3^n$. For a square active basis it solves the corresponding integer matrix and its transpose over the rationals with python-flint. Degenerate supports require basis completion, and small coefficients can disappear numerically. Several first attempts returned mismatched basis sizes, missing solutions or invalid signs. Support retries are only discovery aids. For rank rays the search rounds scaled coefficients, then recomputes each residue intercept as a maximum over integer columns. All reported inequalities, optimum equalities, signs and gaps are rederived with Python integers and fractions.

The exhaustive part is the ordinary LP sweep and its two-sided certificates, plus the explicitly specified residual restrictions in the archive. Each weight $d\le w\le n$ with $2w<3d$ is eligible for the recursive search. Hamming, Griesmer and cap checks come first. A tabulated lower construction may skip an unpromising subproblem. Otherwise the search tries a plain LP, shorter residuals and selected shifted tests. Supporting proofs are stored only for exclusions used. No external failure of existence is accepted as a premise.

The stronger searches are selective. For each open cell the dual-side search targets the lowest prior table ceiling $m$. In order, it tries residue rays for $d\le24,n-m\le45$, shifted rays for $d\le32,n-m\le48$ and ordinary optimum at most $8\cdot3^m/5$, then the Johnson variant for $d\le26,n-m\le44$ and optimum at most $3\cdot3^m/2$. The primal search focuses on $k\le\min(42,\lfloor n/2\rfloor)$ near threshold, with the exact filters in `rebuild`. These are search choices, not hypotheses in the proofs. The archive gives no completeness guarantee for all possible recursive exclusions, mod-3 cuts, split enumerators, integer cuts or geometrical methods.

## Prior work and source control

The Grassl table lists distance intervals at fixed length and dimension. The verifier parses all 29,646 entries. For each endpoint it takes the largest dimension whose endpoint reaches the requested distance. One parser reads the link parameters, another reads the cell titles. A strict row satisfies $k_{\rm lower}\le k_{\rm proved}<k_{\rm upper}$. The updates page and complete response body are saved alongside their HTTP headers. The comparison is to this retrieval, without assuming future table contents.

The [supplementary audit](prior_art/literature/FINDINGS.md) gives source-by-source results. [MinT](http://mint.sbg.ac.at/table.php?i=c) covers all 5,088 pairs and already improves 368 of them. Its [LP notes](http://mint.sbg.ac.at/desc_CBoundLP.html) document prior ordinary LP computations. [Sambale's table](https://sambale.be/codebounds/q3.html) supplies 15 other differences through length 64. Its [overview](https://sambale.be/codebounds/) questions one Brouwer bound and 41 consequences. We neither assume the disputed entry nor treat the dispute as a counterexample. [Maruta's dimension-six table](https://mars39.lomo.jp/opu/bound3_6.htm) supplies six additional limits. Of those six this portfolio independently reproves the length-79 case. Five prior differences at $(75,48),(77,49),(78,50),(102,66),(104,67)$ are outside the proved list. [Sawashima and Maruta](https://omu.repo.nii.ac.jp/record/2000609/files/2023000523.pdf) discuss the small-dimension results.

Seven grouped OpenAlex searches covered the 101 further in-range triples and the auxiliary $[31,24,5]$. One result mattered directly. [Guritman, Hoogweg and Simonis](https://doi.org/10.1016/S0166-218X(00)00346-2) had excluded $[74,10,44]$ despite the four table comparisons. The [archived review](prior_art/literature/degree_mardi.html) confirms this, so that case is N0. Publisher downloads for this article and the 1998 length-79 paper were limited. Their public metadata and the relevant review or table evidence are pinned. The remaining 100 cells are leads for independent priority review. Exact-string searches can miss notation variants, paywalled work, conference results, stronger theorems and unindexed tables.

The residue method has precedents in [van Eupen, chapter 8](https://pure.tue.nl/ws/files/1447906/462074.pdf) and [Guritman, Proposition 9 and Theorems 12–15](https://journal.ipb.ac.id/jmap/article/download/20234/13969). The latter also uses residuals and LP. The recent checks included [Griesmer divisibility](https://arxiv.org/abs/2506.07846), [the announced general result on Ward's conjecture](https://arxiv.org/abs/2610.29275), [ternary LCD codes and quadratic functions](https://www.aimsciences.org/article/doi/10.3934/amc.2025018), [three-weight codes](https://arxiv.org/abs/2403.11775), [LCD embeddings](https://arxiv.org/abs/2601.20600) and [trace-punctured ternary codes](https://arxiv.org/abs/2612.21407). The prior-art file distinguishes bibliographic and abstract checks from full-text checks. No version of Ward's theorem is needed by the verifier.

[Table differences](prior_art/literature/differences.csv) · [Grouped targets](prior_art/literature/targets.csv) · [18 supplementary HTTP receipts](prior_art/literature/receipts.jsonl) · [Hamada–Watamori metadata](prior_art/hamada/receipts.jsonl) · [Comparison output](verification/prior.log)

### Grassl receipts

The linked URLs give the exact requests. UTC timestamps record completion of each download. The [main receipts](prior_art/grassl/receipts.jsonl) and [individual entries](prior_art/details/receipts.jsonl) give sizes and local filenames as well.

| Request | UTC | SHA-256 |
|---|---|---|
| [index.html](https://www.codetables.de/BKLC/index.html) | 2026-12-29T17:28:43.635270Z | `56561145901e1a7146e1eccf10dd767f2280d6d7931bcf6b28df9776ea553966` |
| [updates.html](https://www.codetables.de/updates.html) | 2026-12-29T17:28:44.325704Z | `eb771743cc8b6ae3d0654e5ee4bd3f2b3aab57c0c3099e1b79537355f467b90a` |
| [gf3.html](https://www.codetables.de/BKLC/Tables_color.php?q=3&n0=1&n1=243&k0=1&k1=243) | 2026-12-29T17:28:53.085048Z | `1e7bdb0dff6e02516a19c7800ce9001aa1425b48e91ee9b29af8661089568dd5` |
| [57_6.html](https://www.codetables.de/BKLC/BKLC.php?q=3&n=57&k=6) | 2026-12-29T17:51:07.628459Z | `d73794615e1e8dc56b9d9f726b5c462dd0eb1ac60932dfe48cf54aa7998f1a99` |
| [79_5.html](https://www.codetables.de/BKLC/BKLC.php?q=3&n=79&k=5) | 2026-12-29T17:51:08.471529Z | `758f49dbc02a21e6483b10f433460246adcd295404b30a8fe13d884dfc79f54b` |
| [99_7.html](https://www.codetables.de/BKLC/BKLC.php?q=3&n=99&k=7) | 2026-12-29T17:51:09.302086Z | `cf8a79b8e950f5413db091381750d5fcf8812fd390cc308059c77af18bb45e9b` |
| [108_7.html](https://www.codetables.de/BKLC/BKLC.php?q=3&n=108&k=7) | 2026-12-29T17:51:10.169765Z | `6041f65fb3c7d70c0e469b57352dc9facd03bd52b03087b2d8c33b540b1a5d63` |
| [111_7.html](https://www.codetables.de/BKLC/BKLC.php?q=3&n=111&k=7) | 2026-12-29T17:51:11.018776Z | `2b9d2d284fad53d78136b0f42007698bf36a572f460e978270a9944985507be8` |
| [57_7.html](https://www.codetables.de/BKLC/BKLC.php?q=3&n=57&k=7) | 2026-12-29T17:51:11.930272Z | `e6eb982a7ce56552f5b3ed774b73624e13ebf08188a2116b8baea5859460d464` |
| [79_6.html](https://www.codetables.de/BKLC/BKLC.php?q=3&n=79&k=6) | 2026-12-29T17:51:12.809736Z | `512f1ff298c77d8ecf4790245a981b8d86ea3bec13408c0a3492a789612371e8` |
| [99_8.html](https://www.codetables.de/BKLC/BKLC.php?q=3&n=99&k=8) | 2026-12-29T17:51:13.648144Z | `c53ed678f6af700e32b0eb5c526e60e71d0d02aa4cfcc4f65d069df1f5ee14df` |
| [108_8.html](https://www.codetables.de/BKLC/BKLC.php?q=3&n=108&k=8) | 2026-12-29T17:51:14.509702Z | `7dd3eb6ebefa544c28ac00f5bafb31e1bf93f8ff8f8538452a71d1b5587f01be` |
| [111_8.html](https://www.codetables.de/BKLC/BKLC.php?q=3&n=111&k=8) | 2026-12-29T17:51:15.350094Z | `bec33dc20a106465a2883446779ca355a98d8b7238e26505a1a0e712b645de6b` |
| [31_24.html](https://www.codetables.de/BKLC/BKLC.php?q=3&n=31&k=24) | 2026-12-29T17:51:16.215862Z | `06ca44eb19406c53922add6f28f5d083b5bdff51d5e3754d31d5517e9e881e58` |

## Verification and handoff

The offline kernel has no project imports, solver calls, floating-point calculations, bare assertions or network requests. Its Krawtchouk computation uses the binomial expansion and `math.comb`. The generator uses a three-term recurrence. Parsing rejects floating coefficients, duplicate keys and malformed sparse indexes. Every positive gap is an integer or a reduced fraction. The hash check is separate from the mathematical mutation tests. The artifact includes decoded primal and dual data, so trusting the search or reproducing its basis choices is unnecessary.

From this directory, run the following commands. Python 3.14.8 was used for the offline verification.

```sh
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
sha256sum -c SHA256SUMS
python -I -B verify_ternary_duals.py
python -I -O -B verify_ternary_duals.py
python -I -B -W error verify_ternary_duals.py
python -I -B verification/run_checks.py
```

The last command repeats all three modes, including the [prior comparison](prior_art/literature/compare.py), [Gauss audit](audit/check_gauss.py), [shifted-moment audit](audit/check_fourier.py), [primal, Johnson and dependency audit](audit/check_extra.py), and the mechanism index. The Gauss audit uses counts of zero subsets. The Fourier audit convolves actual dot-product counts. The extra audit recomputes Krawtchouk values by changing the argument one position at a time and relies on the separate finite cap check for that lemma. These are additional independent checks on top of the standalone verifier.

**R4 passed 3/3.** [Isolated](verification/base.log), [optimized](verification/optimized.log) and [warnings-as-errors](verification/warnings.log) outputs are byte-identical, with SHA-256 `a8087c9dc8bf9f3008ebc06f80b2a75eddaa38e1b75f306cad3a0833d34ac2af`.

```text
Snapshot PASS 34 HTTP receipts, 29646 Grassl entries, 5088 cells, 3588 open
PG(4,3) cap <= 20 PASS, 168 basis-containing sections, 3 orbits, 348449 affine nodes
special [79,6,51] PASS, line gaps 76, >=256 and 918/5, terminal gap 414
Exact optima PASS 3588 ordinary, B1=B2=0 on all supplied ordinary witnesses, 161 with residual zeros, 72 strict LP drops
Rounding PASS 7 cells with additional A zeros, 2161 with B zeros
DAG PASS 59 auxiliary nodes, max auxiliary depth 3
gauss PASS 13 cases, 491 rank histograms, 35 rays
fourier PASS 54 cases, 2430 rank histograms, 237 rays
johnson PASS 3 cases, 187 rank histograms, 15 rays
Methods {'Extend': 8, 'Fourier': 54, 'Gauss': 13, 'Johnson': 3, 'LP': 368, 'Lines': 1, 'Primal': 19, 'Puncture': 2, 'Res': 17}
Strict Grassl improvements 485 {'N0': 385, 'N1': 100}
Exact vs table lower [(57, 35, 6), (79, 51, 5), (99, 62, 7), (108, 68, 7), (111, 70, 7)]
Cubic PASS 57 7 35 min branch gap 32688 extension bound 76626/37
Cubic PASS 99 8 62 min branch gap 115614 extension bound 124173/23
Cubic PASS 108 8 68 min branch gap 136872 extension bound 5451
Cubic PASS 111 8 70 min branch gap 13122 extension bound -
Enumerated generator matrices PASS [(57, 6, 36), (79, 5, 52), (99, 7, 62), (108, 7, 69), (111, 7, 71)]
REJECT unit change in multiplier - dual constant
REJECT remove essential A16 exclusion - dual column (49, 27, 15, 16)
REJECT forward reference to [33,26,5] - unproved or forward reference (33, 26, 5)
REJECT residual at boundary - residual hypothesis
REJECT omit a rank separator - rank branch open (52, 38, 9, 2, (531441, 2125764, 2125764))
REJECT negative Fourier multiplier - invalid multiplier
REJECT duplicate DAG entry - duplicate dependency
PASS arithmetic and seven semantic mutation tests
SHA256SUMS PASS
```

[SHA256SUMS](SHA256SUMS) seals the report, certificates, scripts, source receipts, raw responses and audit logs. Paths are relative to the report directory. This establishes integrity against the supplied digest list. A trusted external copy of the manifest is needed to authenticate a later download. The dynamic workspace activity log is excluded.

**Discovery replay.** The optional producer used CPython 3.13.18 with scipy 1.18.1, numpy 2.6.0 and python-flint 0.9.0, CPU only. Run `python search/discover.py replay` with a fresh output directory and then `python search/build_lower.py replay`. Compare those eight files to the same filenames under `certificates/`. [The replay matched byte for byte](verification/discovery.log). The CSV indexes are derived by the verifier. Its explicit `--write-indexes` mode rewrites the two indexes after mathematical checking and skips the seal check, so use normal mode for acceptance. No GPU or Lean build was used. During exploration a HiGHS process created eight threads despite the BLAS and OpenMP limits. The observed CPU-time sample showed one active thread. I stopped that run, set HiGHS itself to one thread and replayed discovery with single-core affinity. The original exploratory process exceeded the requested thread-count limit.

**Format.** [frontier.jsonl.gz](certificates/frontier.jsonl.gz) holds one $[n,k,d,\text{LP witness}]$ per open cell. [residual.json](certificates/residual.json) adds a weight list followed by a replacement witness, with null meaning reuse of the ordinary optimum. [dependencies.json](certificates/dependencies.json) uses $[n,k,d,\text{kind},X_0,\text{proof}]$ with $X_0$ the excluded weights. [primal.json](certificates/primal.json) uses $[n,k,d,X_0,b,\text{mode},\text{rays}]$, with $b$ the verified zero prefix of the dual. All selected primal cases use $b=0$. The specialized line proof and reduced cubic proofs are finite data embedded in the checker. The CSVs are regenerated in memory and compared byte for byte.

## Complete results

Each row is a strict change in $k_3(n,d)$ relative to the pinned table. The table is grouped by novelty, then length and distance. Depth counts the longest chain of proof references from that certificate to a direct proof or elementary leaf, starting at zero. Auxiliary LP and shifted-moment certificates with no children are direct. For Lines we count the nested residuals as two steps and group the elementary puncturing reductions with their residual step. The zeros column shows the main certificate's direct residual exclusions. Further children and extension hypotheses are in [mechanisms.csv](verification/mechanisms.csv) and the [DAG](certificates/dependencies.json).

The **gap** column uses these exact conventions.

* LP and Res use $3^{u+1}-t/D$, where $u$ is the new ceiling. Res uses the old dimension as the excluded threshold.
* For Gauss, Fourier, Johnson and Primal, each branch takes the maximum of $(P(0)-U_P)/\max(1,|P(0)|)$ over its stored rays, with $U_P$ the corresponding aggregate upper bound. The column reports the minimum of those best branch separations. Extend includes the normalized gap $(3^k-t/D)/3^k$ for its extension child in that minimum. These positive Farkas margins have different units from cardinality gaps.
* Puncture inherits the cited parent's margin. Lines uses the terminal moment gap 414 after the separately checked line inequalities. A dash means no direct residual zeros are required in the listed certificate.

### N1 · Lengths 20–64 (21 cells)

| n | d | Old upper | New upper | Proof | Exact gap | Residual zeros | Depth | Tag |
|---:|---:|---:|---:|---|---|---|---:|---|
| 39 | 9 | 26 | 25 | Fourier | 2024196030707777/288354117109121585 | - | 0 | N1 |
| 49 | 18 | 23 | 22 | Primal | 7326541129269043276288538/103333980070946681720096647 | 22 | 1 | N1 |
| 50 | 8 | 38 | 37 | Fourier | 10387087142085073/17944282964481501160 | - | 0 | N1 |
| 51 | 8 | 39 | 38 | Gauss | 56156455/2306041738 | - | 0 | N1 |
| 51 | 9 | 37 | 36 | Fourier | 15097622900904017542/297918138323449093879 | - | 0 | N1 |
| 52 | 9 | 38 | 37 | Gauss | 293148970/21592496761 | - | 0 | N1 |
| 54 | 11 | 37 | 36 | Fourier | 3960761576094693607/106921547247438268816 | - | 0 | N1 |
| 55 | 11 | 38 | 37 | Fourier | 318642483010460312182/3591313226298896479141 | - | 0 | N1 |
| 55 | 12 | 37 | 36 | Fourier | 26445903698605800176/3607899074798461091477 | - | 0 | N1 |
| 56 | 12 | 38 | 37 | Fourier | 37559486237364325279/4078748951336636863777 | - | 0 | N1 |
| 57 | 35 | 7 | 6 | Extend | 53/999 | 43 49 52 | 2 | N1 |
| 58 | 13 | 38 | 37 | Fourier | 5613576043819992103/185492111594326617691 | - | 0 | N1 |
| 59 | 13 | 39 | 38 | Fourier | 158335998980436825865/1717267470969152628583 | - | 0 | N1 |
| 59 | 14 | 38 | 37 | Fourier | 631259044813635912508/69076973279425512672931 | - | 0 | N1 |
| 59 | 23 | 25 | 24 | Res | 128589314534010819453586239638893199106/479316159888971669958306271 | 28 | 1 | N1 |
| 60 | 14 | 39 | 38 | Fourier | 372942809389779536261/2984803759497184136858 | - | 0 | N1 |
| 60 | 23 | 26 | 25 | Res | 3199382379834877542719135632726088640/2700042471452503247045897 | 25 28 | 1 | N1 |
| 62 | 15 | 39 | 38 | Fourier | 382386277038279749974/28266089669466377042527 | - | 0 | N1 |
| 63 | 15 | 40 | 39 | Fourier | 2828834650474414802639/162797314785674023199798 | - | 0 | N1 |
| 64 | 15 | 41 | 40 | Fourier | 1867084621868854391932/54907326062708945249395 | - | 0 | N1 |
| 64 | 35 | 13 | 12 | Extend | 9420833/37311192 | 43 46 49 | 2 | N1 |

### N1 · Lengths 65–89 (34 cells)

| n | d | Old upper | New upper | Proof | Exact gap | Residual zeros | Depth | Tag |
|---:|---:|---:|---:|---|---|---|---:|---|
| 67 | 9 | 52 | 51 | Fourier | 1079141336577406405/47982865007998200277 | - | 0 | N1 |
| 67 | 36 | 14 | 13 | Primal | 3324219172814/164964280966009 | - | 0 | N1 |
| 68 | 9 | 53 | 52 | Gauss | 38947217/2469087500 | - | 0 | N1 |
| 68 | 11 | 50 | 49 | Fourier | 135309976192490924144/3145318518722432692961 | - | 0 | N1 |
| 68 | 36 | 15 | 14 | Primal | 3577844484874/69618684580829 | - | 0 | N1 |
| 69 | 12 | 50 | 49 | Fourier | 58255592712083443276/1120285109853075158413 | - | 0 | N1 |
| 70 | 13 | 49 | 48 | Fourier | 33081992722567430239/44932984091585919647941 | - | 0 | N1 |
| 71 | 14 | 49 | 48 | Fourier | 2515951551524838421896667331906/87465100342637695545173584507145 | - | 0 | N1 |
| 73 | 8 | 60 | 59 | Fourier | 518595737996889833/52395559503086052464 | - | 0 | N1 |
| 73 | 15 | 49 | 48 | Fourier | 6636074831913755938/2224457499973966843621 | - | 0 | N1 |
| 73 | 44 | 9 | 8 | Extend | 14523689855/89318556223 | 52 61 | 3 | N1 |
| 74 | 8 | 61 | 60 | Gauss | 2440769629/288187420864 | - | 0 | N1 |
| 74 | 15 | 50 | 49 | Fourier | 5578120562625654989666/100376066407933433193611 | - | 0 | N1 |
| 74 | 16 | 49 | 48 | Puncture | 6636074831913755938/2224457499973966843621 | - | 1 | N1 |
| 75 | 16 | 50 | 49 | Fourier | 59343105827766167750716398807934/1034009521320736595955553136155939 | - | 0 | N1 |
| 76 | 25 | 38 | 37 | Res | 2784408382270546834462280272568811606575442225691724739092978842800496788753945870809540276142712128/2649307570748298383377342971145744864435924315894157402468904791874191720132932639 | 25 | 1 | N1 |
| 76 | 41 | 15 | 14 | Primal | 9564628007366/313621099100317 | - | 0 | N1 |
| 77 | 41 | 16 | 15 | Primal | 855795373420/40849067393717 | - | 0 | N1 |
| 78 | 40 | 18 | 17 | Primal | 154801287436303894843349/4248768606318448254097885 | - | 0 | N1 |
| 79 | 40 | 19 | 18 | Primal | 9014123163022/710350091821181 | - | 0 | N1 |
| 84 | 11 | 65 | 64 | Fourier | 11349668392196696404/1557303450654381565237 | - | 0 | N1 |
| 84 | 13 | 62 | 61 | Fourier | 5117979770605442553182/269862585493576759628669 | - | 0 | N1 |
| 85 | 11 | 66 | 65 | Gauss | 8605235172983/243331103596757 | - | 0 | N1 |
| 85 | 12 | 65 | 64 | Fourier | 27944504697687700006/19866471180322662328123 | - | 0 | N1 |
| 85 | 13 | 63 | 62 | Gauss | 2724912762286418/1115160383443273973 | - | 0 | N1 |
| 85 | 14 | 62 | 61 | Fourier | 344234455810270294721/69868795612621242304508 | - | 0 | N1 |
| 86 | 12 | 66 | 65 | Gauss | 305583433894321201694/8391784131134278275863 | - | 0 | N1 |
| 86 | 14 | 63 | 62 | Fourier | 79526438840556996584164585269842/4306376101895230707986110286999933 | - | 0 | N1 |
| 86 | 15 | 61 | 60 | Fourier | 4626624403322863436881/405778200111850239432712 | - | 0 | N1 |
| 87 | 15 | 62 | 61 | Fourier | 195280508795156132178458/2906009921930692377005453 | - | 0 | N1 |
| 87 | 16 | 61 | 60 | Fourier | 8279637659939502170916329597961124/657211465953226773117761333961752209 | - | 0 | N1 |
| 88 | 16 | 62 | 61 | Fourier | 21320328992692754454292514973220901/340137882594941718840391194980621228 | - | 0 | N1 |
| 89 | 9 | 73 | 72 | Fourier | 229801871369550502/10706208593406126895 | - | 0 | N1 |
| 89 | 17 | 61 | 60 | Fourier | 144217820109512465388475/6692374950030676641097447 | - | 0 | N1 |

### N1 · Lengths 90–104 (19 cells)

| n | d | Old upper | New upper | Proof | Exact gap | Residual zeros | Depth | Tag |
|---:|---:|---:|---:|---|---|---|---:|---|
| 90 | 10 | 73 | 72 | Fourier | 46425436846239308197/1190973015887672390557 | - | 0 | N1 |
| 90 | 17 | 62 | 61 | Fourier | 364311652756138689793618/9065553067039671723773179 | - | 0 | N1 |
| 90 | 18 | 61 | 60 | Fourier | 78864068828415382719628/4259169309226891913487427 | - | 0 | N1 |
| 90 | 56 | 8 | 7 | Extend | 1269788503/18771201905 | 79 | 4 | N1 |
| 91 | 18 | 62 | 61 | Johnson | 22906254740274388924471565662878711082/437970274626712345683299070352057747657 | - | 0 | N1 |
| 93 | 39 | 33 | 32 | Primal | 177265958505128778649837975809717403/493362465697536665394922377037837270406 | - | 0 | N1 |
| 94 | 45 | 25 | 24 | Primal | 6837219936258978601081372/1051361446651729744710387515 | - | 0 | N1 |
| 95 | 45 | 26 | 25 | Primal | 20335095725975610071264158/7639522842970173073444192985 | - | 0 | N1 |
| 99 | 57 | 14 | 13 | Primal | 13228778862553272420382/1413843843698386609056959 | - | 0 | N1 |
| 99 | 62 | 8 | 7 | Extend | 4391363822/27549612337 | 88 | 1 | N1 |
| 101 | 13 | 78 | 77 | Fourier | 203052490613547451684/91089541202194572794935 | - | 0 | N1 |
| 101 | 15 | 75 | 74 | Fourier | 6247403829099913316818/245686599236523850372255 | - | 0 | N1 |
| 102 | 14 | 78 | 77 | Fourier | 121891729647549437705746947115202/13374477781869780625702847113671539 | - | 0 | N1 |
| 102 | 16 | 75 | 74 | Fourier | 47970488105967394623540802366841356/1004956726652669751091399579206141163 | - | 0 | N1 |
| 102 | 17 | 73 | 72 | Fourier | 307884166894452199090972769173640644/29364769970456050044358378016594270299 | - | 0 | N1 |
| 102 | 50 | 25 | 24 | Primal | 42480250544770140586819471/2518764392845403168271854105 | - | 0 | N1 |
| 103 | 17 | 74 | 73 | Fourier | 226906480237977136593486781789961042/9308222608362035140311547942901051423 | - | 0 | N1 |
| 103 | 18 | 73 | 72 | Fourier | 13653719951976264757126817169551439746/2224586153102333337596324742886695055607 | - | 0 | N1 |
| 104 | 18 | 74 | 73 | Fourier | 2256397514159877571832927250050222936/31913390478623904611715806239252119155 | - | 0 | N1 |

### N1 · Lengths 105–114 (16 cells)

| n | d | Old upper | New upper | Proof | Exact gap | Residual zeros | Depth | Tag |
|---:|---:|---:|---:|---|---|---|---:|---|
| 105 | 11 | 85 | 84 | Fourier | 1234312883649425094854/42532086766947316626083 | - | 0 | N1 |
| 105 | 19 | 73 | 72 | Johnson | 111911773493977540699690890500415916246/3150727613094701171459809297971650439349 | - | 0 | N1 |
| 106 | 8 | 92 | 91 | Gauss | 1768584680/3554452492721 | - | 0 | N1 |
| 106 | 11 | 86 | 85 | Fourier | 2290137872414798236732/44004094672847605636795 | - | 0 | N1 |
| 106 | 12 | 85 | 84 | Fourier | 159687500696550269576/5118183120393992361995 | - | 0 | N1 |
| 106 | 20 | 73 | 72 | Puncture | 111911773493977540699690890500415916246/3150727613094701171459809297971650439349 | - | 1 | N1 |
| 106 | 54 | 23 | 22 | Primal | 2246063010977949449749726/411632073936733808223931829 | - | 0 | N1 |
| 106 | 66 | 9 | 8 | Primal | 36280485254/253014432055 | 85 94 | 2 | N1 |
| 107 | 8 | 93 | 92 | Gauss | 11893561757/2109602721626 | - | 0 | N1 |
| 107 | 12 | 86 | 85 | Fourier | 2269750812778208550982/75739506449900622902401 | - | 0 | N1 |
| 107 | 54 | 24 | 23 | Primal | 2192032739065954039326334/813473588787816633696623609 | - | 0 | N1 |
| 108 | 56 | 22 | 21 | Primal | 2815739422821296006253506/582958578489421471664126869 | - | 0 | N1 |
| 108 | 68 | 8 | 7 | Extend | 370/2187 | 97 | 1 | N1 |
| 111 | 70 | 8 | 7 | Primal | 2/1521 | 100 | 1 | N1 |
| 112 | 66 | 13 | 12 | Primal | 940252203434/51333681596857 | - | 0 | N1 |
| 113 | 57 | 25 | 24 | Primal | 34229155001255383599876140/3230773755927190202531134063 | - | 0 | N1 |

### N1 · Lengths 115–120 (10 cells)

| n | d | Old upper | New upper | Proof | Exact gap | Residual zeros | Depth | Tag |
|---:|---:|---:|---:|---|---|---|---:|---|
| 117 | 9 | 100 | 99 | Fourier | 79147837173601522/10969376173546678093 | - | 0 | N1 |
| 117 | 17 | 87 | 86 | Fourier | 68603725968643549398570272018568605/3892229304436514374684591563557490593 | - | 0 | N1 |
| 118 | 9 | 101 | 100 | Gauss | 1119196443648286/205967921221683775 | - | 0 | N1 |
| 118 | 10 | 100 | 99 | Fourier | 3214315613197309319/399374505340700777792 | - | 0 | N1 |
| 118 | 15 | 91 | 90 | Fourier | 13183755550969171311127/12258496242778394460977245 | - | 0 | N1 |
| 118 | 17 | 88 | 87 | Gauss | 5851995887830505834958966341/446454072463329087203151301805 | - | 0 | N1 |
| 118 | 18 | 87 | 86 | Johnson | 289881811878327516808040406424159439795/7899005354574727106634835243774081910732 | - | 0 | N1 |
| 119 | 10 | 101 | 100 | Gauss | 876703927191027382/235979775911276612425 | - | 0 | N1 |
| 119 | 16 | 91 | 90 | Fourier | 159870799860034073453116/70500792070852662550175827 | - | 0 | N1 |
| 119 | 18 | 88 | 87 | Gauss | 10176516917455844017726259304224/1313206638508602350372192683033145 | - | 0 | N1 |

### N0 · Lengths 20–64 (15 cells)

| n | d | Old upper | New upper | Proof | Exact gap | Residual zeros | Depth | Tag |
|---:|---:|---:|---:|---|---|---|---:|---|
| 39 | 15 | 18 | 17 | Res | 12576702429928284259401/4235299324483759 | 16 17 19 | 1 | N0 |
| 40 | 15 | 19 | 18 | Res | 332208454063247736378821190/2719058308906966423 | 16 17 19 | 1 | N0 |
| 41 | 15 | 20 | 19 | Res | 143154336706065755165505865950/185732986992581762873 | 16 17 19 | 1 | N0 |
| 46 | 24 | 12 | 11 | Res | 55860354/19079 | 28 29 31 32 | 1 | N0 |
| 49 | 15 | 27 | 26 | Res | 4109614007177010277718753355289440/4474838015309480901731 | 16 | 1 | N0 |
| 50 | 18 | 24 | 23 | Res | 150615575447703466393390337381176065/3891065164601068572536071 | 22 | 1 | N0 |
| 51 | 18 | 25 | 24 | Res | 405474129366953612645622727309366355820774084/2521467618729316223301086981700499 | 19 20 22 | 1 | N0 |
| 52 | 18 | 26 | 25 | Res | 9159161136428108442185015799413786782014191746156680/11588662868886626647128222033970164561271 | 19 20 22 | 1 | N0 |
| 53 | 18 | 27 | 26 | Res | 1125688024934799071734430100553113521770687659/391465960113322793761290375809080 | 19 20 22 | 1 | N0 |
| 58 | 35 | 8 | 7 | Extend | 457/2349 | 43 46 47 49 52 | 2 | N0 |
| 59 | 21 | 28 | 27 | Res | 161551603317266052394095698235666832459221761935949526/449425591478340995726692516813754230139533 | 22 25 | 1 | N0 |
| 60 | 21 | 29 | 28 | Res | 474344301062023012625201720530165722091600131326675552137995745074/44397924815004708154290205557815391732502531766693669 | 22 25 | 1 | N0 |
| 61 | 23 | 27 | 26 | Res | 2201211676936854141001700223701118101675549267722644/577411843475002763576895623981426694131 | 25 28 | 1 | N0 |
| 62 | 23 | 28 | 27 | Res | 29819886959915867432552435399451439777531614048/2365164264265933627706107956255257 | 25 28 | 1 | N0 |
| 63 | 23 | 29 | 28 | Res | 795929028035663951633115799692283243726056126/18684039259572971111161774454921 | 25 28 | 1 | N0 |

### N0 · Lengths 65–89 (15 cells)

| n | d | Old upper | New upper | Proof | Exact gap | Residual zeros | Depth | Tag |
|---:|---:|---:|---:|---|---|---|---:|---|
| 74 | 44 | 10 | 9 | Extend | 84850714922/727034142199 | 52 61 | 2 | N0 |
| 77 | 19 | 47 | 46 | LP | 7286629150626307075149729686756020320631598868133941/7670839768207434634809538081600 | - | 0 | N0 |
| 79 | 51 | 6 | 5 | Lines | 414 | 61 62 64 65 66 67 | 2 | N0 |
| 84 | 23 | 48 | 47 | LP | 8095863064563087013260416658383831282113136815878676622019769368134911647/1202157293135352823351727743305705355622589254531180 | - | 0 | N0 |
| 85 | 23 | 49 | 48 | LP | 73102982568057914488597951378280361437958230524888523325087237779409927125370552/1758580968998787050337237638554291469905475141243900157415 | - | 0 | N0 |
| 86 | 11 | 67 | 66 | LP | 95666246056073742803938130497706851191/36244780 | - | 0 | N0 |
| 86 | 23 | 50 | 49 | LP | 2549947328997336261630767138056404745562694085025262174133814409771242948423100974728833/12024136419371955405196874350861275194171826858020791452431659340 | - | 0 | N0 |
| 86 | 25 | 47 | 46 | LP | 85528100601856032715765419137631747350183368747896622724878355305891031208082778851922580117993/24618923296824448561635463410885429939631371667748219221206435456825354880 | - | 0 | N0 |
| 87 | 12 | 67 | 66 | LP | 95666246056073742803938130497706851191/36244780 | - | 0 | N0 |
| 87 | 23 | 51 | 50 | LP | 2207336399805452936324406567827938939351144514528576402757145565536949247/2789439328812886633563250229280794569962863693824 | - | 0 | N0 |
| 87 | 25 | 48 | 47 | LP | 14653515521854943597270965617870988974158114834237531855960364309662159099840205421396624042820733/891674606245981796790263567745741020150041855548621742863373149619386852320 | - | 0 | N0 |
| 88 | 23 | 52 | 51 | LP | 1234619576518668941325432578462695917611393698772481929575937369260361342172795/430346577032238676698833713880119318144620840537346048 | - | 0 | N0 |
| 88 | 25 | 49 | 48 | LP | 140216647996197409225588496278580934525620899583007493551937504058105586057270097192970214905896897051023/1882011211992239000490476895000881489637161497029891659752234761023761289680629512 | - | 0 | N0 |
| 89 | 23 | 53 | 52 | LP | 4872773518368420110055893425704509151484258905668157097043193197514467716623/515049162320710111303998884504645381237728563200000 | - | 0 | N0 |
| 89 | 25 | 50 | 49 | LP | 373330480978743842320504039547569301901129301838752770421068291834970358722892404852385090664361421019/1441903196384692316374766124107693495042848063343902465398376370022230506506500 | - | 0 | N0 |

### N0 · Lengths 90–104 (114 cells)

| n | d | Old upper | New upper | Proof | Exact gap | Residual zeros | Depth | Tag |
|---:|---:|---:|---:|---|---|---|---:|---|
| 90 | 9 | 74 | 73 | LP | 74944753669758707793205971291900774589239/45345286 | - | 0 | N0 |
| 90 | 23 | 54 | 53 | LP | 517371822764808426161211299346175263031830784852707550326311384808/16145058298804019449399538984683633866005 | - | 0 | N0 |
| 90 | 25 | 51 | 50 | LP | 180104408544474717374492026717109780657719181498457492653107317591277478450756602331654262911404554519/205450689871659845012809020944662071069616135182565559241151310196420592896560 | - | 0 | N0 |
| 91 | 10 | 74 | 73 | LP | 74944753669758707793205971291900774589239/45345286 | - | 0 | N0 |
| 91 | 21 | 57 | 56 | LP | 4539937996614873707419314220760078203607817987429/46505950494637146952192 | - | 0 | N0 |
| 91 | 22 | 56 | 55 | LP | 10214331441428814065983549089466661649892939672707/5429415251942818768486400 | - | 0 | N0 |
| 91 | 23 | 55 | 54 | LP | 2324861049955724065917766775249750634378925469733266260541697723536523714258/22195279443600376890875928542534737295441546970133 | - | 0 | N0 |
| 91 | 25 | 52 | 51 | LP | 2284851231528534537561948019251507668228035134293480322573942066614044509266895149607942666872130212409/747371419535885854482013333830110686736265380878140722286280269437656565720000 | - | 0 | N0 |
| 92 | 19 | 61 | 60 | LP | 7798519612984805138647496914908274165123451786067/1072038791681000000000 | - | 0 | N0 |
| 92 | 21 | 58 | 57 | LP | 45066628485297964101856682515325338640208935771082/57748255926713931265841 | - | 0 | N0 |
| 92 | 22 | 57 | 56 | LP | 58961150608639754280035989828852134518858531013/393364827136036241408 | - | 0 | N0 |
| 92 | 23 | 56 | 55 | LP | 270051887921136002252741097976567158240484257987225632102158939914968754108/805400387492576992282814699353769015042438627375 | - | 0 | N0 |
| 92 | 25 | 53 | 52 | LP | 737481779565315830722957510726811783664020198897229553329456571878636587385964702477621419957529083501/74091703930082045060678443583045501059860976953869665220554430079270398877500 | - | 0 | N0 |
| 92 | 31 | 44 | 43 | LP | 10854792876751319592732317864729008834773371974999041432202093589054400981804710576748873442813054435161756040667617503739318923104147371623774/647926645061319769703701616061910859660788936449879904132016748541165120737414159381805523215561047527804722340702892961679 | - | 0 | N0 |
| 93 | 19 | 62 | 61 | LP | 870943607613640871612326000985712295418681101803/20473334580441538250 | - | 0 | N0 |
| 93 | 20 | 61 | 60 | LP | 26837310001182202603655364840528447663640082667/3487042863509920000 | - | 0 | N0 |
| 93 | 21 | 59 | 58 | LP | 2089583425809932114904271820328097814853925115863398/749842288334882777153119 | - | 0 | N0 |
| 93 | 22 | 58 | 57 | LP | 46928339870253420469951418754178455211087033715551989/58961776471583548289759032 | - | 0 | N0 |
| 93 | 23 | 57 | 55 | LP | 2203332628994553970461212334655718887331966657997376726644508722659397/155523979618568497957157667945322067783680000 | - | 0 | N0 |
| 93 | 25 | 54 | 53 | LP | 6782362070431784636788105888544235600417293715292703762573516600950010371469411121865333396590378609/213105780702344158435409924440520464594768151021063941021913492914481829400 | - | 0 | N0 |
| 94 | 19 | 63 | 62 | LP | 60606612288716225548666357880515519166570161351023702/377739878220041059836575 | - | 0 | N0 |
| 94 | 20 | 62 | 61 | LP | 63012275881078915128369043601555896238381232866784/1388044185333526657937 | - | 0 | N0 |
| 94 | 21 | 60 | 59 | LP | 466780706279512957219433217454610685440466949679679/37601002344875874953125 | - | 0 | N0 |
| 94 | 22 | 59 | 58 | LP | 6216257205143320209975837631938107258102143894590/1914855507401888370319 | - | 0 | N0 |
| 94 | 23 | 57 | 56 | LP | 64385458404827140997265223868907625441267622062467763281448163948067/303114585947744348724146209735235827466240 | - | 0 | N0 |
| 94 | 24 | 56 | 55 | LP | 897751734210949177353618329317452154912451212062066678271958370306271878531/43117521474430774852078673977473247379578217574400 | - | 0 | N0 |
| 95 | 20 | 63 | 62 | LP | 14456587619593118252440607960858062930261317985716/83900014166121123295 | - | 0 | N0 |
| 95 | 21 | 61 | 60 | LP | 20505510965144098828258611209545837483514856201415857/466691663719186048000000 | - | 0 | N0 |
| 95 | 22 | 60 | 59 | LP | 1908147767666174470413708653436614471033491000685976/142782696971449667006875 | - | 0 | N0 |
| 95 | 23 | 58 | 57 | LP | 3219532889655079284458610840379433418651539110456806208773/3369321709536970181570189565952 | - | 0 | N0 |
| 95 | 24 | 57 | 56 | LP | 615232430842154849860721388461606178249933839956466465803912044276681373329/2661981834079143519257833540609499514285201326080 | - | 0 | N0 |
| 96 | 21 | 62 | 61 | LP | 407278580017655125244193147552565030649866361173773/2705909579981608000000 | - | 0 | N0 |
| 96 | 22 | 61 | 60 | LP | 347786215927300754134039806268357758708576756017834679/7856998172483070208000000 | - | 0 | N0 |
| 96 | 23 | 59 | 58 | LP | 15453846519259206821222757720906454172051619001352212218/3688162512331525870806261097 | - | 0 | N0 |
| 96 | 24 | 58 | 57 | LP | 39867524726086450880136863279324223555131570644447088471970326075456157/38123294714952708983441656383431552703815680 | - | 0 | N0 |
| 96 | 28 | 52 | 51 | LP | 8591661164972144764820285412209561236437180205768691649966512200659323271907732206529768403348557967580206580265591414313623550723754992901378854847/196929234803713974439397688554561654922327589201553251852040442633302123246661189882907942785247702334076018578816365273280560 | - | 0 | N0 |
| 97 | 21 | 63 | 62 | LP | 990890781611432390351264992151846377981366271211305997/1940156850535040842883750 | - | 0 | N0 |
| 97 | 22 | 62 | 61 | LP | 3244506539360075404020638002913850657612436500175437/20845397486143360000000 | - | 0 | N0 |
| 97 | 23 | 60 | 59 | LP | 281358632919452313777965435147766308190704436288081264/18076492734904343589474625 | - | 0 | N0 |
| 97 | 24 | 59 | 58 | LP | 66056016326129456678862488788693324848228319617418655303408614735557891997930134285944492592/14678129491935741066327577356649583448695726519760319237571824085 | - | 0 | N0 |
| 97 | 25 | 57 | 56 | LP | 14003280335715273536422484149329932885874351838136754742932695675616337732195075167429/98393041364196762200264895322629506010448458009866098892800 | - | 0 | N0 |
| 97 | 26 | 56 | 55 | LP | 22862490145464352096014150694087652329739743403027778309324991403158093310250863797957786709588299533/548546117912189291957465486802323464798870419570979668083057280502857175000 | - | 0 | N0 |
| 97 | 28 | 53 | 52 | LP | 60141450738838114236492997783656548023653838066881066922822490656321880110614178498304185596373798106029147428521457646751001/52601897161667111236543113284649784200616801105213772540546073525959268209019880527630220552642516000 | - | 0 | N0 |
| 98 | 21 | 64 | 63 | LP | 10721848447690439760442741433207197292314839383627999916144/6628709222561561467488972751 | - | 0 | N0 |
| 98 | 22 | 63 | 62 | LP | 49189135356730888193486956505065610150302578312798573873/93569927153771285584307200 | - | 0 | N0 |
| 98 | 23 | 61 | 60 | LP | 81757982789183112912367775783966585270899269599627439/1620422923799921612800000 | - | 0 | N0 |
| 98 | 24 | 60 | 59 | LP | 14757172080369058367881301387943080284883871292799875426296900219583499529666672/942649817878892674396348216045367853964217218071925 | - | 0 | N0 |
| 98 | 25 | 58 | 57 | LP | 20570386903945065039382326362391478773143157148176585941125412064127637975877397732710789/27262987064216359644587223132848661782479211573275007103533056 | - | 0 | N0 |
| 98 | 26 | 57 | 56 | LP | 9137472009310462965098949059443906985171273266346015990094865168748291021865193706802735779341247668137/31323079008094217082586971356999164272545898556121355375963529031351243786240 | - | 0 | N0 |
| 98 | 27 | 55 | 54 | LP | 7041775423762779047238756384851066700582952873557085560640996329928872246109049633345058086329513669771411734308398825698/384849651508048646852064885706825419852935839909720265949396609603061634602607896798135907154125 | - | 0 | N0 |
| 98 | 28 | 54 | 53 | LP | 5280060266494464149518392873239389857831031174393329835155152826424012000519392865665059461237982416921777677093605874694204283023248/543501400698026503681519226118972134846322582913020772753575748648281349824945968744126838019004838413897975 | - | 0 | N0 |
| 98 | 30 | 51 | 50 | LP | 3249834715771399801110965579401411486644205683774531467628012820338237585219288517526127052965285562701369557035503432560382853235466696152604531520422644959673186979/17558463338703277193453065711443612769926680075022535855981218895259697978945312871571731999018437730709589633309036933436781501663412581537480 | - | 0 | N0 |
| 98 | 32 | 48 | 47 | LP | 1493186255726149243890952877781511093442270341157803125595526263251914617893839555962791812662766864042744924578156419040027887467846767868767355313512402745165169808450724/777590121719124192065573112396568919101722573945113016031376661842972125887226789769047149621920930961897773168897786959619382313758764668767393572629 | - | 0 | N0 |
| 99 | 22 | 64 | 63 | LP | 154322676912181057934259005935097315700048283565358717204/92399944949773615085125051 | - | 0 | N0 |
| 99 | 23 | 62 | 61 | LP | 205250176374643006410376497211187572884604598643970505259/1116425169837378099200000000 | - | 0 | N0 |
| 99 | 24 | 61 | 60 | LP | 33876479852009377871379863532843717713462547421233875448/617880798351251239174459375 | - | 0 | N0 |
| 99 | 25 | 59 | 58 | LP | 2844186805545880350327628218806465771760476868856048623050548558970909826207/726805419962483111691642104286471174997730179360 | - | 0 | N0 |
| 99 | 26 | 58 | 57 | LP | 78307432391385441790592160092204075724231133823164671889868070035248937207128254604839679329718115295896057765007/67097797725702594998123351608653262462387277358945864138235663371284464507846090588160 | - | 0 | N0 |
| 99 | 27 | 56 | 55 | LP | 3808513590565359209014267518193777585548373064277727930470676591389337894094166538106325106485293163839887682215487136/39551866136410951287565732228038048983402813344070158574774400365724722259130972924950619375 | - | 0 | N0 |
| 99 | 28 | 55 | 54 | LP | 3518819068183553784848039054216979206721079385075480039316759753657306205781863012371487605949640693787602265977796098975839859901918/83317838230640811881122728845404030577166286951149282574562692214338552132380875969003223403750378266052675 | - | 0 | N0 |
| 99 | 30 | 52 | 51 | LP | 158376879617581412745670037474627819829100901730213262588173376157326097401669013891487827453695883095394424367434834177295490713401055094444156931060129413663008517658/148198456773257426509577731345091956168802485198453414706012403870179393310509986755989414133170185813013360981305901370722600272403742518832625 | - | 0 | N0 |
| 99 | 32 | 49 | 48 | LP | 635544148689951766370024696864343293095112557233677018098229697681598393524860004282207410053047980087070116923919413513417317922191615029363442178546539310524306311548272324/29413127350554807868964742715731104657920676158314688275457050520539515575057475057995054882827895852131925711829523625521383689428501399692977250938189 | - | 0 | N0 |
| 100 | 23 | 63 | 62 | LP | 81384151556475177962345465863015624270385304183449630349/136571440306882793716940800 | - | 0 | N0 |
| 100 | 24 | 62 | 61 | LP | 614736852089492819708455826076161827440159039585952127643771796954249729436388711/3208140838146276407092679558982634499039539609600000 | - | 0 | N0 |
| 100 | 25 | 60 | 59 | LP | 3680245392170512908326077558203771093081343897331133061093751590769928828126751159693488/257947805723971834525426285462555045389456898436318874143603 | - | 0 | N0 |
| 100 | 26 | 59 | 58 | LP | 718550595473708519628798793519394849377365549593922423514410118623800738725803739310542310100617265/155300234585034492898218185740321722512366714864115130302320822714109952 | - | 0 | N0 |
| 100 | 27 | 57 | 56 | LP | 1877017296687326900118988036338213301271133779175253486182941925233914553703498903633024660531184000391379/4925889144747224450969647636674963630275751415838312277415464686807374803616975 | - | 0 | N0 |
| 100 | 28 | 56 | 55 | LP | 164830713426329728062789881690297237914770312688056004360986064916366434803143368347855143479975475815305125449473445008/1028202785433089946247432510883543192868873632203880897951200936719033787549721536020035037925 | - | 0 | N0 |
| 100 | 30 | 53 | 52 | LP | 32433566598871601482476284200413035270486646833798283682749608550470064100756344041100233887767688001972216929061381848668772877398713206956325630492165937/6825102921711261412837840421857611300850356648696815143670201830316008290048072592204635285824430536164549596249767092953565536193 | - | 0 | N0 |
| 100 | 32 | 50 | 49 | LP | 129618138509605366163466313234434255864348376608603712378004990891807772734058253803531250988573697638890163130190752070855129418647513068605286128706985517027091228570861456148913517/1046808018056288018543112884676004017831775831751674095061418253587484280529385372545468084514141872650304479678899993992085244691537751533674489586914217186584 | - | 0 | N0 |
| 101 | 23 | 64 | 63 | LP | 16171404140556448112982035207775729701082221075112073722/8229968493492712083318175 | - | 0 | N0 |
| 101 | 24 | 63 | 62 | LP | 31964392441471191600907005888865388675567911996326156855603/53582939010769716266149150720 | - | 0 | N0 |
| 101 | 25 | 61 | 60 | LP | 37319019720690314261912722872828084831851993685387350158764386986784411783912466/690186360146701375181837827058960269783594042488125 | - | 0 | N0 |
| 101 | 26 | 60 | 59 | LP | 26822456402822803227337209815633576170013431596432498197120307267008895811109231058851848968896672424/1720423341536545250043640155409440188987225564181707885179300769859385405 | - | 0 | N0 |
| 101 | 27 | 58 | 57 | LP | 47399346855957197840599060807256255219365262582646107149996488947288173555757316049873378712781576941955036845961/31393562025260653669661391558812129036670245232301225789283984224540455167620300082432 | - | 0 | N0 |
| 101 | 28 | 57 | 56 | LP | 15098047645053587267584472897328334257697228611260678466840561647504420868323364790211772985780294184105796945077640773861872300083/26211813671003793693985596491443061398606537879171287935427185742407495544699739713096217352620057654400 | - | 0 | N0 |
| 101 | 29 | 55 | 54 | LP | 82561324529166891726935070136532502346994959751359012118849104804436912007041417578110386832109796526435410903990940785388400138100030262/10030675091727446039395991640881149536135710047339722928319586697704872588394210990945614788196122482251559766925 | - | 0 | N0 |
| 101 | 30 | 54 | 53 | LP | 157421878847981128661750061637384969281362617522287838751678604783488810793222174465413207267940353031522010565536726956735550244081729519254508989122214188664977525666290343/8810351799697268925545328992001685036411134743769472056338726270889159148054528018103257527837457383482447948408338233930130971863860075439376900704 | - | 0 | N0 |
| 101 | 32 | 51 | 50 | LP | 2791388482068653011287572929291556070630559785839222646904843004594314217360013708648751365521692874125625286083942259019560419928450775388626383525240650682452155613783278703792240211/5169308944288513700696809967868428880645027447603722500593000837951358116547725212679812416804719440898973276914614853548204151053712617502591570889226861733124 | - | 0 | N0 |
| 102 | 13 | 79 | 78 | LP | 2336117852911229215660524216314745560126984362758/37657005098713 | - | 0 | N0 |
| 102 | 15 | 76 | 75 | LP | 4496044477080250770580603805693397192615784740624/117706379878325 | - | 0 | N0 |
| 102 | 23 | 65 | 64 | LP | 627804591248755904230596030094098324977210753443914539003742/100855409368808004788046264095 | - | 0 | N0 |
| 102 | 24 | 64 | 63 | LP | 430173345277398753865843443105739751018915532809091204634179/216212117386030488326208051200 | - | 0 | N0 |
| 102 | 25 | 62 | 61 | LP | 25639881495848718141889739472510312258358438773683822258099216430011589406069718558388027/139028253162921979224530187124808776981497847162008795545600 | - | 0 | N0 |
| 102 | 26 | 61 | 60 | LP | 14651154454891962284248579195714411418457527157824182690407391402238548293478432805954118/264853317616206813522686506229729625349447434327786306026875 | - | 0 | N0 |
| 102 | 27 | 59 | 58 | LP | 16657926604732886723238448150397262328169252260604546117026488149248165921177209673073249941539528488536557/3104260961359223738245839286182310219863993158933225665594640369362932390760448 | - | 0 | N0 |
| 102 | 28 | 58 | 57 | LP | 11989952744664117688042588554079070266855227708826796931373189262377228451048584214021703664989896223325327613121330759489490269282915/6061115712946738963098263545550266276519550528834817716104548424761707925685184561537739434235977251703296 | - | 0 | N0 |
| 102 | 29 | 56 | 55 | LP | 18219346383395995916169753114228996013233790664674031916306729425690531482754549584047322154942494740765705651504074255121032831062104597216/184970500830214194883904381363219733584590514083075594427336065747847770539770412288222899338554207414446668428085 | - | 0 | N0 |
| 102 | 30 | 55 | 54 | LP | 113919744982554781473871836068069544654069330312574610404847079760721455592282450573559787959987438719867641495897853180976552094631612280823514588145603361240179/1858746147302284228713266895187855040017512168699409178029900788155887261374920556084537905505973920487494308605627670005204654624372000 | - | 0 | N0 |
| 102 | 32 | 52 | 51 | LP | 45528402312064607697879039130220205075011512603977988118365793327186887646275815395760857718990342576700735006463575728164231277920872074052502393938790282886818275027715126861703/24373904753663127259810476793148083019543629356390065353373738898012610064269458719452807261887397641002095955260502296497656710764296478249209146494776816 | - | 0 | N0 |
| 103 | 14 | 79 | 78 | LP | 2336117852911229215660524216314745560126984362758/37657005098713 | - | 0 | N0 |
| 103 | 16 | 76 | 75 | LP | 4496044477080250770580603805693397192615784740624/117706379878325 | - | 0 | N0 |
| 103 | 23 | 66 | 65 | LP | 16613111519960168519222949050530402932296217980997911232393/840382860947111879634267667 | - | 0 | N0 |
| 103 | 24 | 65 | 64 | LP | 320521586109289312726982017315802824010229940649951296140/50344448751627726680170459 | - | 0 | N0 |
| 103 | 25 | 63 | 62 | LP | 157092787050085429535285956902394634602322227826099958053861709/268275272415684945995034880000000 | - | 0 | N0 |
| 103 | 26 | 62 | 61 | LP | 39333297990410723359480724975918028376252213133115863516287057814136052755113031/212379321599714325607084024699034954330729021440000 | - | 0 | N0 |
| 103 | 27 | 60 | 59 | LP | 25936671026751454766500896139450566385637806344094235260493293150699387948624083937521302402434698052941774566655/1433892118573986561672593226506331492734702217075269138910282418817840495780299021568 | - | 0 | N0 |
| 103 | 28 | 59 | 58 | LP | 710190202516108787540934459906783781202479527572983383276174310590631490125419502163566866305768863394406896689615872215840072202531/109014960263790993017078598747408727881430094456787886113722422129625624884401261909674318696809744792768 | - | 0 | N0 |
| 103 | 29 | 57 | 56 | LP | 11804227376863976598721199869264960670117461575695727436660316075256561714232885757334544979195032959561412949770460637814064519625171987623345544080553/26752642861323096077367002615763026712220272940403044225292530925278089905302079607096408176071141168622549812102902795897500 | - | 0 | N0 |
| 103 | 30 | 56 | 55 | LP | 2174914289371540810823460748464727860502292798097455306150796341590713150230931679134204001613999117672745857741098336755460684426928930867317746099548337341328288/9736792711018135036683753875482549168281465012757948300694516606884700379801960402460664461078346522269243551728887660100514622943681875 | - | 0 | N0 |
| 103 | 32 | 53 | 52 | LP | 14555267838101676499399198478496581026429026796573332204258582072681179685462231791016899978500653052501095595467713374300850198950465120701565604077359063099345378420770502259139322/2017094982601186340139392851687178128710467121510210713864182803504868977018404642040707588459621138706528705433407080111216191381606365497049725110318707749 | - | 0 | N0 |
| 103 | 37 | 45 | 44 | LP | 3898472156242530658124973805487155123682136995066725269123008295143335475620433040567028992276376485554985564294439139008618983/450852221913962619865599914228204729350624187395758710425163267392539883558090300466179360372015877897064221 | - | 0 | N0 |
| 104 | 23 | 66 | 65 | LP | 37739997575140363543747561067045741057384509718301638559/30491475289948749463639504 | - | 0 | N0 |
| 104 | 24 | 66 | 65 | LP | 15572422561357081762736831102272488854712218522697463437571724862/768780552031675838563227651873073 | - | 0 | N0 |
| 104 | 25 | 64 | 63 | LP | 3029825926859254028864202244269627707928981387577999485714965041505071643638696437/1492054212603680876407032872277050822142536908390400 | - | 0 | N0 |
| 104 | 26 | 63 | 62 | LP | 19633580586680488933033138788712246420949959958167848699949959/32955237039376538958988083200000 | - | 0 | N0 |
| 104 | 27 | 61 | 60 | LP | 478525772528648431032282003592226032330548954997357433223383753344866718260193913684365977766061093989492145994/7900023116243578754930893208204302414152114252924310398670623093980512139888744125 | - | 0 | N0 |
| 104 | 28 | 60 | 59 | LP | 147793558997062000464487548705756704074595577216245202299317188837895091864857073828146933863691248878787275565/7039807036348192081069649523339949666254982366085587532183845787484612172145411098 | - | 0 | N0 |
| 104 | 29 | 58 | 57 | LP | 1988001129149273248151782719649943780756558650496010597448173951677865900260152804632745822869444577710469399323699320644870333952487057/1144236246795541234851186818180402351381960949911082007437010423630732158612635741619008689488521840113312000 | - | 0 | N0 |
| 104 | 30 | 57 | 56 | LP | 1171125155298570245839989616685036041324766109987623134139267037053898536806498989425186539841663258014091072974163751296218009470025003141441094805005106321249558/1601199435741841460336056558390787164261644241566212481341514203971400663245440086537856975031727361298895421341043455910533557767596875 | - | 0 | N0 |
| 104 | 31 | 55 | 54 | LP | 89702267417962114167454580518308928495020496058872264853799129240556681433368427146682702856772998916992189078266107600712033188022885528108852684332842430884/6951576871951001127039151625343949421339598898149923434495629875305834648154024461561816037817557671282378113990820719174928354095629 | - | 0 | N0 |
| 104 | 32 | 54 | 53 | LP | 18526054740418731369702527809969580250504986640498835730587971671159604244789583662820115866036418163511880236034531132226098946221278503985244966759217282101691562803904247710088871878887089593/767877916348913280502046032420398746343776560253346715478053118988259129447517368969962540748486971031919233403750190288501377316765322335758092677756831500685384615676 | - | 0 | N0 |
| 104 | 35 | 49 | 48 | LP | 18811176574323206482142914599749695782519668056008081796463942999199667571782199793988561464867392747658003469100564571242434525333188827016070512623829875672928165/5076698932282906567390259901021125183089485029774084730537245052000924324841136535859262776478251842517289175093583029471048508318698799043899 | - | 0 | N0 |
| 104 | 37 | 46 | 45 | LP | 1253592414126076032084153736209084057971393022853975325812933794379634808235167016975228513173442007365993268320789092723745639197/1039306574103452066007970086240925596921697048092344474393583681938624565109720482394166123237775262234600543 | - | 0 | N0 |

### N0 · Lengths 105–114 (144 cells)

| n | d | Old upper | New upper | Proof | Exact gap | Residual zeros | Depth | Tag |
|---:|---:|---:|---:|---|---|---|---:|---|
| 105 | 21 | 70 | 69 | LP | 412861476336494115066184884797001381868110597329567864109/3040608008212320603085600 | - | 0 | N0 |
| 105 | 22 | 69 | 68 | LP | 22985225122246922544308176291651019768634318993714/20919569554599340625 | - | 0 | N0 |
| 105 | 23 | 67 | 66 | LP | 534412957709030828246943759697346024605874886236210397/66592558149309660406400 | - | 0 | N0 |
| 105 | 24 | 66 | 65 | LP | 1152395079810963904681798107414272470622024031738954139383/837738898831622951842859488 | - | 0 | N0 |
| 105 | 25 | 65 | 64 | LP | 55800744574092053846481546758488769704882366233163421223315989650430383050/8796137949391905733394480573744005811353121 | - | 0 | N0 |
| 105 | 26 | 64 | 63 | LP | 2388531079258370360303005244200765041109603086021723272606366674980052637846988133941/1163875782668849990060543910392976149972281119132467200 | - | 0 | N0 |
| 105 | 27 | 62 | 61 | LP | 4057379116526730687458134286298410817830368783307731912718050741129109722320865301088020188466689775246278211343/21267208780415613444471277456301823537936208179162569112735613440512811602133346625 | - | 0 | N0 |
| 105 | 28 | 61 | 60 | LP | 3345475517442053800089838286047962925823663688876861548456028588016366729794447099190900424446962308708428325226574012398666/48719899945826210728844831710279419901044456522855962485243316111379988756086663856997228499029 | - | 0 | N0 |
| 105 | 29 | 59 | 58 | LP | 45208883660708101958468949751741635140030584920123460941844073043141054126176848238418179024035582300673786586536920238379857971026956849779460007/7370973326053684341746477442962179589537755091721616694743860489550166471887343382290862282215963764254159429675123584 | - | 0 | N0 |
| 105 | 30 | 58 | 57 | LP | 94700815867652345676787367862668851818915074393172782421625346513587907509308905502763630300475268093148900016961639843585876088254102697360042003227/38777593806604649520932132348195985889820154065589823364920298363581955836796683656843158200397825582891189674231316346880 | - | 0 | N0 |
| 105 | 31 | 56 | 55 | LP | 3325926809761761379601204884729710721617084146450547311502365797669961258483498034637658659984422668827398341356918582518746208794531906776068448254552181209012/34190781169327132975468994573697284651201517658461686602143394790774807497291378945629542667559524778620911472272347674579041013050695 | - | 0 | N0 |
| 105 | 32 | 55 | 54 | LP | 86137028571524741265644673083209119161524124685211496683228318232102689253387597426500744749809164408508538998005176126876172979972485081546786858655693251082999225196810129253460514188772771/1022157410972249328504813425383290046000801797653731836642351427622907622775929755843081776654968315485727669526145910120669150364127316340889595246384769003085396602 | - | 0 | N0 |
| 105 | 33 | 53 | 52 | LP | 1596284647680981913180909719870537569257557483670551714132930799430430034848592145527879599306943594227161213913539272691356420409313709648544195942334429323911939162630489242183847188086848318287/1103103929199827071798987612911138770306393004302486026871348570962852222660109849415983354678247019150270462350501186370615667598598460147339881817341158676354645753235258 | - | 0 | N0 |
| 105 | 35 | 50 | 49 | LP | 476244484618140430828681379808940938092836932487199473503682216105539044549592755750908391287852892917428964071569147271820015893209366174356751095546963785937289054656131/6019154880143591781401180201234666016666145695295989692260888861306655170570074711964844788775800546047627519755770882946703560251925658198305538914 | - | 0 | N0 |
| 106 | 19 | 74 | 73 | LP | 12161773810039099383945501451436323779785853729993567/8415942275600234375 | - | 0 | N0 |
| 106 | 21 | 71 | 70 | LP | 144697848542580307346623116373909552334262426522343473/161686949057602342352 | - | 0 | N0 |
| 106 | 22 | 70 | 69 | LP | 25093326610676690080782445153692495798453908564280989486904/159988009325552914239385795 | - | 0 | N0 |
| 106 | 23 | 68 | 67 | LP | 1822883646935019955649010908615527913856522319665039474609/34680030789747287288093750 | - | 0 | N0 |
| 106 | 24 | 67 | 66 | LP | 42216647647244548943472930053375276587189155093736939601001/3698314942163450178108621824 | - | 0 | N0 |
| 106 | 25 | 66 | 65 | LP | 7978247388756475670580661283493456656447135825004256119969288/391497598697446870527711060235 | - | 0 | N0 |
| 106 | 26 | 65 | 64 | LP | 13468406047224841532569989719806210052253437283454715546904456093097695197822708814690/2119469363620411274819411755722336331187590893976769573 | - | 0 | N0 |
| 106 | 27 | 63 | 62 | LP | 3751114852207958715358876518276136497341176197985948899732923897428997956627480273174601011779/5960678672803724365416155553908026529168964242271200969256140800 | - | 0 | N0 |
| 106 | 28 | 62 | 61 | LP | 18296436530248918751730562379631464925345227091791914969424656819448594624920112126454714152688130338748937367336436732563135743691/85310720676741755353861989927720343991772231111217743837290827568703896141656601327456157425594324375 | - | 0 | N0 |
| 106 | 29 | 60 | 59 | LP | 481638233507270190102641260581444376552451987063511871957998671292666555726898011473590855959299615204810184937713164705745935882361027747/22930870268745075473753814608213320307556090657680068799476371741853570536364718261560206004463851250777303800 | - | 0 | N0 |
| 106 | 30 | 59 | 58 | LP | 242831945064641180222351326561616610331287051903413800424222204973726544133789684602461060695357056439842560271703259738309352812296368910977109191996093153023/30221888401870567142749604621271082876766608784690263136438778680272458792118140435052378569583146830776944576900385129527446384192 | - | 0 | N0 |
| 106 | 31 | 57 | 56 | LP | 20776547216101796466979174786924748259426447350379942513079834282464969630377258850771594719423967524104311526172707922554159269675135544960100855964725226031093051644570985638/57723041166572931292452322164508027926570417886452591564941165708576619250602139155638181161391926051740199676991308398783925040598976705075143346835 | - | 0 | N0 |
| 106 | 32 | 56 | 55 | LP | 239509630668214971913697324029408378558308481687808609887774958740134939495426683563326701418253836360715701287683524237098891243842839197138111283915041541911835105096608191083633/875193951261218144748550118903164862626877065118779291392995448460633825868837328334397564010202212119146136458829003999193527480606867087688516774274100 | - | 0 | N0 |
| 106 | 33 | 54 | 53 | LP | 2304298083191604732480604788289428602485884732651198566709896630475425560585246802046099544930765520036547629783710989594362731384679879758803656062671014555205216464652293839569581687650452781132710508492022499/282263128951034549731009170211243780093016653712646895586043933511273856572480031939833369044459171362435494437650369618370230089908316349360125845176988197301840346943400418304699585315 | - | 0 | N0 |
| 106 | 35 | 51 | 50 | LP | 8850198835871331009911305312204482111735852474931088395187285177577658059675775417360966330108241462899436052699092829910461311585363906526552063210903177095071712973313575/27279955122863640484976987849098555565810731360971594854760862160966454067382727682055938611636617041833284586228106312199161333630913017176212328937 | - | 0 | N0 |
| 107 | 20 | 74 | 73 | LP | 350644785337961402234315799184967835617428408480000083/91373087563659687500 | - | 0 | N0 |
| 107 | 21 | 72 | 71 | LP | 5374470474849499686121187262286698516474849761450635656765/1493624038999173305358904 | - | 0 | N0 |
| 107 | 22 | 71 | 70 | LP | 44379217464725607145895094010784756240732084108330012961/47791575879417861881984 | - | 0 | N0 |
| 107 | 23 | 69 | 68 | LP | 112743517846895283020947072448844009871009206379387824012426546/550617644818174095745629921875 | - | 0 | N0 |
| 107 | 24 | 68 | 67 | LP | 538303395720594836482611982290804690792465043673936020241223/8910678966953091363299264000 | - | 0 | N0 |
| 107 | 25 | 67 | 65 | LP | 44344728767204479413854234380319274199715376626117398543652109/20708236432133938527057031314970 | - | 0 | N0 |
| 107 | 26 | 66 | 65 | LP | 5359693684584772394361978625201430969272112667738236597251070169574846660820796223656/262407201652230091655646513259949583994797609203856565 | - | 0 | N0 |
| 107 | 27 | 64 | 63 | LP | 465881461580104660612763334231088567817587917375196800904310596065054500908301762890014853921740526859454672667437/235636249035988492265710907538076474073385496611231267925490213893526003703774789632 | - | 0 | N0 |
| 107 | 28 | 63 | 62 | LP | 43398983717641631822404658395467412290199951642623429677541123466809366904836173912852091138431361737614461/63209561412982139272471982838892130826015267588975933816739674089447345440000 | - | 0 | N0 |
| 107 | 29 | 61 | 60 | LP | 438351143722977441872546159853987795059673560201282356568851862534333954251910920905185166295664084206455752761980456294528343400015295/6215626103357235151320905377520095349906398405857011103802104003213323625338193886298755368249657336025088 | - | 0 | N0 |
| 107 | 30 | 60 | 59 | LP | 3635650091736696351702882046256280102100924148419494958791179476894974253595041089374535857928617712178479444741670674037517802599316497576249240012481/141717150187857045486801582776729306770043889503599148285599088382953242529080558081074704543723570986170786854851505309120 | - | 0 | N0 |
| 107 | 31 | 58 | 57 | LP | 36333919631112717500518375705237339585753772970824318523618028066749823851087699750339429557846629291563694381610293200233959410008061427596413946279/25380226843706821734549203368791815856896723286652697640760994894650203964982026585301990801764305423930102868464238203392 | - | 0 | N0 |
| 107 | 32 | 57 | 56 | LP | 261650737334923434991008900211106705560674885229184908138945496937603852294005089539531545700169571157396071422012665566624431898079369252173791588530564725929552331932745456318508669589917/294646086957457572258295610292119237890514247779533672345634609521907198331092940385956586944811954160662125400294927722902478620866913404909438038196113392865896 | - | 0 | N0 |
| 107 | 33 | 55 | 54 | LP | 123556862672284797289346785228119964309044072389681741175363902460936935176169123007280781766468825782799379489114957489225213080818761351379262605379825089796241708926997873158660671504575515266913/3293032860246156762349534907379979844208525963023255055064192053194685423606946039187901271354674421577670429029598997970760332328901708861423799919495226414195728622507360 | - | 0 | N0 |
| 107 | 35 | 52 | 51 | LP | 709439527248713881445446555131323481685872442600349973434686500247285166398479761315742485476734915656833772768195175997184900235796974006699335797003779421200737974974271383104124531/472557525058678605041917206510925001346356845225806415195851063784062901632921508413494291842305723883956109427321412094705879307640685175061790773403282736501 | - | 0 | N0 |
| 108 | 21 | 73 | 72 | LP | 1841541583638851555368818411655541874316492849623329234145/124675307030106520006937 | - | 0 | N0 |
| 108 | 22 | 72 | 71 | LP | 15931683943347716017665183094480146084551136410604440223405/4423324986594054910016368 | - | 0 | N0 |
| 108 | 23 | 70 | 69 | LP | 310885605337483957108027495549697606836409109646684298930532/396687354122782173385065625 | - | 0 | N0 |
| 108 | 24 | 69 | 68 | LP | 143546198898497593693688339271568333717236033167960968630024137/648915570950354514140566375000 | - | 0 | N0 |
| 108 | 25 | 67 | 66 | LP | 200411508164836766783593903658979042971518596048428297060519527533/11990306122070792633294844977938432 | - | 0 | N0 |
| 108 | 26 | 67 | 65 | LP | 1273873102448774629938125491226040207414097769854153407325756191009604258055322/433910598459477920262502576224206710422580826405 | - | 0 | N0 |
| 108 | 27 | 65 | 64 | LP | 2821653749159288256141095810753873778430459025501452365269965993812280406065869329899292102645766324890478771/459933605882337018015810205359136954767579441419558671301439250477522276430848 | - | 0 | N0 |
| 108 | 28 | 64 | 63 | LP | 129613417719410844233994330087557068027171053862825629417516135283757139218211730943696719541043667226824616275996077999668696079/60750465199891459891616899207749849062444605727724079150329226548651728234134514513773265457025600 | - | 0 | N0 |
| 108 | 29 | 62 | 61 | LP | 6510638999640206345215185149684328426820570577259500598112539820091640548308821226910574573817730855453984835176555077730225525969904/27927325671815938636611456235543541558237751233760458005857740351458426038010854988640348395407975763025 | - | 0 | N0 |
| 108 | 30 | 61 | 60 | LP | 1488324617998739146602647416212731786070775445375799994136929412865127837522917987236695435346934189599615507267337766052137395359901071666384722947015709116513/18400608684962074043582340699292411535033890333575896578897564555763909230419880514822144996819270995436926789425151575573770239264 | - | 0 | N0 |
| 108 | 31 | 59 | 58 | LP | 102129787850219679127863993127007378272301134991411063827624570736704858918445191651379369735980535915238155096220548387023092896720044917604165410584023396519057389/18590032337243926774870571819376818862174486449565082028964806964995469837218049495735870300929859101079422030403666599055934521829692320 | - | 0 | N0 |
| 108 | 32 | 58 | 57 | LP | 482761861667181810554951479981964797044742181348213315089569586520471425158567654491827849442949218003303163978975629160767575302593530935495626813321156230659689453115561882802253078628352742916/167927531458959153437053501068641399562672350389618920980871884641579003563821689115562053942687857088095594448443802023771102101927783198715672909662902900792823810283 | - | 0 | N0 |
| 108 | 33 | 56 | 55 | LP | 11539450606652202968825327258675266485772689833273022204807189902113688934516125670913926673773162200984722730351531873376002986957081816417826199932240777889618540380646695313312261/74171457013916714274378625335679791770733556525273354811066837035656666148415206216500027279349913409582419752297848782535959921526811600205885279706822355 | - | 0 | N0 |
| 108 | 35 | 53 | 52 | LP | 774257113037078294971863798157402323206313440237556532399055074164651564839501524090792134418651066854892355049116494187549618688055107833641983402476184050510042232112036860/134259309839014843161407277661652302496468071791861468258899522426142849408034006719049580576579855614714323663806003719129420528984114422398880352783 | - | 0 | N0 |
| 109 | 21 | 74 | 73 | LP | 185916596205881914106506449968260500150304582169541037822855449/3516392172603557320588937500 | - | 0 | N0 |
| 109 | 22 | 73 | 72 | LP | 21896367750920347052152551383315483557839747766172002044681/1478907090288160099392632 | - | 0 | N0 |
| 109 | 23 | 71 | 70 | LP | 53074118400313682203714885164145214220700139204920540351005543/19190371511343312947509089520 | - | 0 | N0 |
| 109 | 24 | 70 | 69 | LP | 356369514078895951127305032340379003299406939144351167036896/424858362226247879664109375 | - | 0 | N0 |
| 109 | 25 | 68 | 67 | LP | 6217928253746344656742890023263606242776960619465585605934183/85777035760124422025996992000 | - | 0 | N0 |
| 109 | 26 | 67 | 66 | LP | 23813678849038082376553417584019346776589241746052123154488693/1287054623473252148656163520512 | - | 0 | N0 |
| 109 | 27 | 66 | 65 | LP | 78374925918113550528862509296881348831811331843360753421589474677100077850712828431784/3912504800375512429153533077484580809633637484916980539 | - | 0 | N0 |
| 109 | 28 | 65 | 64 | LP | 13948690166363412265466704037837965208472531449385814313746096640909845278069812422227611790117844898214917772846168606573/2063795310802733615695065126498559712901558401889212529123072619659980624828644433428480000 | - | 0 | N0 |
| 109 | 29 | 63 | 62 | LP | 236623614463892021582485186997928576660049062790998126925787067031568224586098608640430859383621151510770132099563997450669743734121883010651/321252283490113331854604856323236274232223707911923107455476481454320911007207996736089662846279268908603361920 | - | 0 | N0 |
| 109 | 30 | 62 | 60 | LP | 14255846805063716157440331008289733918824565170289996911890185590946187083191465833722891783990421473475955952967293774036131294227921746370653416538434/2681678099220997065556508144147696787133335193602786182428718654451975351822277876287272393301345108400499233294931857066225 | - | 0 | N0 |
| 109 | 31 | 60 | 59 | LP | 75735127001599713754998779654381066303285857759481529819477028744568139070275190459648554091441291381283442216858255862481520510515747484210902852351562357029511/3943350972887535254873336209279408604853813753314016557968852734165946742527183667957026622733022388014037126619009964348649810569600 | - | 0 | N0 |
| 109 | 32 | 59 | 58 | LP | 1635312270119158870398421571222722244123844736491514526697551967926495245055405667225705693235488139042199082905757924220347650521300352861966490526763518473431450416034608233531/180939256265080300156634612648667923551440195733057965237646086060317865548537714230869046298586125040543115696667557888111419990381144272318152259440 | - | 0 | N0 |
| 109 | 33 | 57 | 56 | LP | 9018538167320634463855979073689818799575702147903154028743489100209577256015899614050933841451348244149659868439277710038514683745249061018701775036182080960132934751402043252579655399639679190563586180066/16009729621930330020628862880450107306228413090940533445442729350484301477308155495720786527476277880414615204039572392663678980595823668578709850515138993710867654995186303005025 | - | 0 | N0 |
| 109 | 35 | 54 | 53 | LP | 1747106610260125577897433091896254294568925891138977993202400153742812055978142212372628003014528693721094385131932895734252103480944065212032930322985030440190786536134226646983745889967526747/85666429781609605011168909110056107705384468615688039989588803647468403056076579172529237145328818191444053815593757641916878206633947137151481827111964287714483776696 | - | 0 | N0 |
| 110 | 22 | 74 | 73 | LP | 1909114850692486744448441114650828037460438721761527279951478951/36108576628283744936335026250 | - | 0 | N0 |
| 110 | 23 | 72 | 71 | LP | 12450815040506634499141113921389732172440712059638562661609642/1319142203282620329476614205 | - | 0 | N0 |
| 110 | 24 | 71 | 70 | LP | 29827046240910070429907246839292384545173425316547870487922792126/10404387883737777164115721115275 | - | 0 | N0 |
| 110 | 25 | 69 | 68 | LP | 94545283148107207474353169744912338867233333712504494753618479029/368343061330037084314161391127875 | - | 0 | N0 |
| 110 | 26 | 68 | 67 | LP | 7020410210170626953428120419731950725550292732736858454722052052053866682913661133731/96377941730140607545958063937851203447769669532236800 | - | 0 | N0 |
| 110 | 27 | 67 | 65 | LP | 1314734072675961653773972827848457049469964680748353560459039745769007722843012157284/1881493115287662332204751410892924112251740234829732067 | - | 0 | N0 |
| 110 | 28 | 66 | 64 | LP | 710798755938007832854872181532747179982363344908352549182563489474872278777338114043853765761273/1008070056165578485787355337927714666931014904230973979541149294640 | - | 0 | N0 |
| 110 | 29 | 64 | 62 | LP | 1015989035714975931013531983809145315454203466986516195649851273156404149579442643857854688112313619198516515963409286299364730131/31900006848129379525835284334987392970781797832092417637420484447321864005013135793669312134088574512 | - | 0 | N0 |
| 110 | 30 | 63 | 61 | LP | 23001461381126265075288369877594104758263930303044392707817663436692450329478791669831404444751193421731346623919749254509035224318025603583/510412719998062704224985753646992407418051362839628926873178266511026244710266397613794787235825367407120360625 | - | 0 | N0 |
| 110 | 31 | 61 | 60 | LP | 339792823285535181809995832700650787263897869356490687614180244620460271297854575216182765757193382046277134223358802368846244079340971461183858226087761/5206252861226206291813525231440955297506873964325366918253849200148943666806355514373402453521142069321905780915268197167424 | - | 0 | N0 |
| 110 | 32 | 60 | 58 | LP | 413678446752121911563619264530242563026611706560400465018563122775064761999678637394108350464397442592915644211450122752019207927305071136998744742531114862842154817560621363146263447798699038889617/743111662072856590397135169674827637768649838268117018209894880658976382824735132633892436797474922029368492031310083449423576526697065613615880192736208553231282492191016 | - | 0 | N0 |
| 110 | 33 | 58 | 57 | LP | 35689951760977865693240195130123416657912279738835973261550049248850872269439971659282745032702547899885613697088715111130644996139867730403660069968219283927271536385345128085090416563648/17665987221254886542400093973072319326188760334280593527872842114130671598706823620640497289656297423809245256632934662908359041719928114199965860394542375265225 | - | 0 | N0 |
| 110 | 35 | 55 | 54 | LP | 853804535740922714712066982631894073892638975103704728938621309958253347257964858952062911337753100068294872412821821046085515736843908114155395992735030648187079886231697112188321166234807169674223105917/11986702268584281936286571909972740965875915443181870486026679566179626920287642435144263469381827421958846054351035586756376645473710664386095739764831036860232943112818361155991 | - | 0 | N0 |
| 111 | 23 | 73 | 72 | LP | 19996695840968576747414004216651305428823469057255402273906/641258140700044604453423 | - | 0 | N0 |
| 111 | 24 | 72 | 71 | LP | 278164312422294384886412504528911228083794112468319452394059447/28483241232398379847114895200 | - | 0 | N0 |
| 111 | 25 | 70 | 69 | LP | 1434749928550223845537776138025984325894587907731544650720632898152/1466883235767335665435068021484375 | - | 0 | N0 |
| 111 | 26 | 69 | 68 | LP | 43632269613377035160368217744723315182751582781434996797899499329/158495105578864322275240462028800 | - | 0 | N0 |
| 111 | 27 | 68 | 66 | LP | 1732096595780208895268624049376693146499733612216645799830379553274860041367426331708061/145003678763362426815913725174075070591503693963746201600 | - | 0 | N0 |
| 111 | 28 | 67 | 65 | LP | 17572930116839932088802930102649771276713241389409463627511433168136999961818010724261848271347770107776363135010764/4740495866477445522201811646847510624557413056606582042250075600066733224596317976779 | - | 0 | N0 |
| 111 | 29 | 65 | 63 | LP | 426071187674219116631707899480396045427532173487531402739276487199471199636645294079197073952821943174556480899066824283725272040113/975620093803185711386505490530470233943183335204368117996219327543510025472149626011020559772764605000 | - | 0 | N0 |
| 111 | 30 | 64 | 62 | LP | 3592990664845426800606761183053791497094338413118638589525438952573139090055235368472525991794016977248934899350509608850112943670614806354689/16253819988137004580166600858410718901173038842518292227737991976350909969950436656060957351744673558905972152500 | - | 0 | N0 |
| 111 | 31 | 62 | 61 | LP | 576741269918649973236945878885580081704787532608989963471814271388175394783267740499602745742238287210673578584415288526512392345170826412381622148048547836202932134/2604132394162435345242878016471636937582604837721386599019788596519872516539176176063551087983948083840010379031635669344704578739396015 | - | 0 | N0 |
| 111 | 32 | 61 | 59 | LP | 20127262676211685943716331129724560826817467260123080787380702819784630686172679359966788548170393866422323967090908601033058436019948240446175784852957348769674131015558785756092011627866122395279/4296512762638555633318351485690568545495946823292341539628492269742918291311506426425367807254421471526938824351263331331118058204859236056119042342407012611327433792560 | - | 0 | N0 |
| 111 | 33 | 59 | 58 | LP | 520511653469414568909299282582756389017827008327831343538465579446560778626646255429287079102526381985798005303580245001832280367612029116331022042976885280440313024585569258420168823219902183454333/77899422420040305311618760897394177895378164305279543679946812453604566296713641774238470299153374963680413738656464312950761180249517230004192460303541503498440823820032 | - | 0 | N0 |
| 111 | 34 | 57 | 56 | LP | 1713662360660912341365002119821117715932183562923115672350337215155994925394349287458568897520219189061205097673195031922029218572090419357269862843542666897986568993975226820758161547173896319603530703972115566074/32280191472142597540185076832334167262339994192980890371760217697860314005827073718535075294970677388309184899333040534083229689134386299980263100335966894635459329581147664966607819703257 | - | 0 | N0 |
| 111 | 35 | 56 | 55 | LP | 2823167271984886965924574101354019289680966316677984529168660181851551194555210460358652022895302478182882114277968761444049419884777007608849659241829184795424363719279060306231093800987939192720539480468290255140/12175185193302798789726662353984874732065476479053790971141783497273452959617959025297400277147293758398306267172341689631804403465852736300022698042442730656441115867165371179807860448159 | - | 0 | N0 |
| 111 | 36 | 54 | 53 | LP | 173827053818509382312348215037014236744022293469403653572548481391405272924951032886535643567088261247619826922266512279558284917992841459085375649052963322710273361839087210624171909312524277022912941047089450669308/98455139537103975641725241693619520712223969267539407678857278226098985445316971509314482218523107376294084088614927427730500346579414401519264333501728813947510635869460930853774327887945291 | - | 0 | N0 |
| 111 | 38 | 51 | 50 | LP | 122344926659820701595043947664381450448649015684331415242654571880438919431147252319040918446904845075359252665894621641217143545493153206706055737162764539169574245270967420505151/611255971699097536057356145880841165883195792622917665436468161792503074138635635177680668005488491966906808314190017060668816502150569129282453864710975973 | - | 0 | N0 |
| 112 | 23 | 74 | 73 | LP | 28205888931954344268550060492633411770132770092530924887688/274501040781002047485011 | - | 0 | N0 |
| 112 | 24 | 73 | 72 | LP | 4537986090958627764464493845343796829487299627545161128757475827/140058087221803466215251600940 | - | 0 | N0 |
| 112 | 25 | 71 | 70 | LP | 604186237871136464156901997877615402400775477881180695746369182/181515679258238032990852587875 | - | 0 | N0 |
| 112 | 26 | 70 | 69 | LP | 3122905541580509250820960367506044372759335213343186469592898/3051814911131727466147296875 | - | 0 | N0 |
| 112 | 27 | 69 | 67 | LP | 8663019965003248717503064484413418318285171126923072986357019571814333073989361464955989/133698603575122528378702637523769805771055089439384320000 | - | 0 | N0 |
| 112 | 28 | 68 | 66 | LP | 15823104990638309376323851031027175662017199044732307897182534578330123627191535004669197919677552844800894030173631/770780483609790652459969310456971036966695815308155002493737127753762506514342608000 | - | 0 | N0 |
| 112 | 29 | 66 | 64 | LP | 2147588230059799936569789218862985286832505148588689243738525988776433009635488089022373216777716013920265344506640079207698318/1071002634073330523188453265332399677566526910281647743457748980752783954084233389343717492973987 | - | 0 | N0 |
| 112 | 30 | 65 | 63 | LP | 64861113116123982092940222161673212559191954626246525430306121541172714228266875269196295493331445361407168785977334042024089747599556168054427239358843/70289525443928450604135238939331108582450621266646085554403905449566954188693670532992536442294510382199577204434288162000 | - | 0 | N0 |
| 112 | 31 | 63 | 62 | LP | 9552004500460321359878462861186535819220125368986472159642989237250160029366455175819218782772383028857063316209514960719868421080400253397042143804/13177726437670536539131159588921703687273133236253113023874534924483321790176576243899477785368579846525299109597291375 | - | 0 | N0 |
| 112 | 32 | 62 | 60 | LP | 150035413711678647206132364589718891716969924535088441818376624153830337322746730048707221011256115221234747755949415990057726975822879259196190738414491195126183849935772485257267108601292799/6714204203852145921770292195483289515748582519223303206294333304163495056221184276614565170919967935409553547091205667113956719304754536952186625884630077679465595 | - | 0 | N0 |
| 112 | 33 | 60 | 59 | LP | 1208105224412694431145901843406573780749574506349632532215892760848645122688262030203045492162312234286468797037826979274645019726511718409899165429308237431139376782737384954918123738707/53684718072855896441080269328901940422802130069510968751734375738990735100843137247977987572225324518219676258410587781112279048690545294835242417856662842014 | - | 0 | N0 |
| 112 | 34 | 58 | 57 | LP | 820855098621929470413137400051966556990669636032645233601678515810826694016153160482664974398499574210522481268576393966306740293409104930951394478388795226722019923396871833716384558325417322096433678725256049205176/1297254226491137920100504794943999282328371578824613407664163219155315120812660365093217556574581129666940229059978231621926401825825238070683846886238975524838589455642668257994344243725397 | - | 0 | N0 |
| 112 | 35 | 57 | 56 | LP | 343562333643679381425181790969945044658028201514273477540436941379686933761054538196098068822794186521260769663473339131530437478652459823190456169889528132802453912305237148283359516075208156127771845897364678/430850150165400421643547754439042798429652120811915820844330678442954924463138871582120452978022287694963432897745591945814845213224181345768018782369543331570822064480287590092458331 | - | 0 | N0 |
| 112 | 36 | 55 | 54 | LP | 13350684590428414695084083800904460823162551296121175254432879052619913703074357509556080966169071875049315685747069832105056025687920120521343634883549298934874071951516276747780231402911883387269581019392519186945774027310/557871190654854697089193887386896514568122070507492089590610872611876333136772906739787537799186967091040644489695682231561731391077688958718449079491369226494558790326069851229139267885708438980459 | - | 0 | N0 |
| 112 | 38 | 52 | 51 | LP | 60232845578415557144318584784588519956239505273749992835528689210406147421506181091095245391312994256290422852285896384906138520306088463745311117797657336602137543701718426229470272983814182915700712/50765942186850190807951814338364998514539023767066218219175483992185065010545661281367872804553015748040272758339177670970059959184890135001595588130552508954676826365563852445 | - | 0 | N0 |
| 113 | 23 | 75 | 74 | LP | 373413680819324452614872859961959246859194780173106135937685169/1128747790864369032619242500 | - | 0 | N0 |
| 113 | 24 | 74 | 73 | LP | 2068144032023092035861414313244399182714157772172483997874501/19638775926918114394324274 | - | 0 | N0 |
| 113 | 25 | 72 | 71 | LP | 403135663449586467090450391379733180009211824451592861422336225910601/36042374247299506168505461360400000 | - | 0 | N0 |
| 113 | 26 | 71 | 70 | LP | 22440292710789328477344485475637350619916721026076273182162659926/6582579954703393342117185859375 | - | 0 | N0 |
| 113 | 27 | 69 | 68 | LP | 1132087874207285401313999328075189852644602960616285346017516008134201/4157447656056967169954190034085785600 | - | 0 | N0 |
| 113 | 28 | 69 | 67 | LP | 1353956169665045678832688921495423825834957935443288853488212110457659701490948378450684645950151/17622338555175516705014390022913107834394870993225620440842240000 | - | 0 | N0 |
| 113 | 29 | 67 | 65 | LP | 453068654330054896474788600172522315182517359197616116854153388060902505714946414333679458707445195138672623962892236329144/50902582803850308023348782789073588236820178314524402758709844943897783810755480023298993863 | - | 0 | N0 |
| 113 | 30 | 66 | 64 | LP | 1152020758769985389766697061292943757876178985899379133661310139912410408738079216877254173937587384812089054338146005713828597451498659731280773741/345486404693425483002569276585750748240018101340806002918440581091834510092653828988211200388596411712720981844809728 | - | 0 | N0 |
| 113 | 31 | 64 | 62 | LP | 24626432458004800681463333016498767988354653772100736825734214866421779397225303362075936204710983868723303167909324646670592345802514011593034061179752691261594897/441625226350890027447719017725642346952880450804377631618867734985187845104854724100317977776322173385866575280434905044383539413890000 | - | 0 | N0 |
| 113 | 32 | 63 | 61 | LP | 41904998925652616052349760454624817791408626056253562018012941158880882802016332660232529029268540970244706134331453551908519879354378597240985199919955487441292477494537414963976/450828686294521255682975389172023626728622872224094460458327389011724071503436111239608873897012006889402551853104409902493245081931841747791127532775 | - | 0 | N0 |
| 113 | 33 | 61 | 60 | LP | 60239266245015730842399631778962375775321456210750701224714570010109295069021983729508921241542724348637881999075568469861381238184285335322387341190282603156178770587831285114499955512634/836526189307935457328006766010299347021705092163021058704591506350173121479250680523884797746637337852546876032248950902672520216156476472605400576557878017995 | - | 0 | N0 |
| 113 | 34 | 59 | 58 | LP | 52726436115472406996881807129090631863512011173581217873803639759321402665641115074158339825463850774224481001172239216268398694721088023404415648425163037556646307063195310859014867110891562208309091930374542063552347/17736525455932604626721301073492753632603222526195039921218083599240750334935321515939917398379646721003195636062029325382939113796765493125031133804940811679457671705573663477733011556665344 | - | 0 | N0 |
| 113 | 35 | 58 | 57 | LP | 84885429224257707396725286128026938556499832855556703473987595842437674378444345556788281131851167358667225916743014609662291269085464559174366904869305428912580529349933979421139568855640740054401226410227810285106704256647680/33867740285956446774575819612379135905911668925313959187113705694642216419293674546783551665534397391270195370359075967042898605528867111931154466512811445495790470450897833403411943316563278019016299 | - | 0 | N0 |
| 113 | 36 | 56 | 55 | LP | 723902695813922360210709973420644464404408834110470522991501261871784119114296576900885938812729044076390522781810016303428768644162560338543806966227921633578378345056664163758946854413418539693661009590950663042078378378/7033653502896050279208139096342039611656710340872039387987320638457510959906889303196921881132523675086049582595167076833222954983172996489251413804413060549789230808699564686661391429426474856643 | - | 0 | N0 |
| 113 | 38 | 53 | 52 | LP | 3759138073453968227902735580497555683785786574728414828673276935995424673420424475619796555013255726818022953646922795774783204411800877397996707592245896449362199023745744053179826519/813145875919580683501140300931215592435676052557377021499332826585072189358734955734811822912608121697480270842925675851868231804401244761071430177235032127877 | - | 0 | N0 |
| 114 | 24 | 75 | 74 | LP | 5519599196613848427355001151682974218286752273558302418643657/16399960234579133286571250 | - | 0 | N0 |
| 114 | 25 | 73 | 72 | LP | 142741309426760718992837793246763572152367804809795361716609735416221/3904748087719242743014899687060224 | - | 0 | N0 |
| 114 | 26 | 72 | 71 | LP | 199388155227689922367970189148469467348877256195229391765757836696827/17293883451893454136635066731140000 | - | 0 | N0 |
| 114 | 27 | 70 | 69 | LP | 4190541443523286891175831462122916389876966062125241823043467877844/4356076198203820240806259657178125 | - | 0 | N0 |
| 114 | 28 | 69 | 68 | LP | 560957776899246019647207109586959931380355979207727280815984354102621837643150269535138145400457493/1904374978651580597529842418719220697652997684202714701248267264000 | - | 0 | N0 |
| 114 | 29 | 68 | 66 | LP | 44504931851241428468183751148361544179411012515058519544547625962036196324131530943027756777640044977223637128945750903026/1467481883381659319898899443827198921718438714350090167584144942331511207071769535523243197 | - | 0 | N0 |
| 114 | 30 | 67 | 65 | LP | 15168252172365332161531550940560742628011406035241684139221777393371303782870646067650459535082592581703474329024779227821045314761/1273292642768006808104028127844961137254434121199032904015486635783080294862928528103622955870992822 | - | 0 | N0 |
| 114 | 31 | 65 | 63 | LP | 77008404837754309178983707145957661923294642835184870131957912760888406603339923850574410615866170260964989253210164381342608720652960500444473276292910509/157467639796418573133177115890019293174762404010836649945120280560386875475400688039053937192045036204433035946045516273215625 | - | 0 | N0 |
| 114 | 32 | 64 | 62 | LP | 35732798125136881990356880397639397675371543623728686664733320308028416726418190016502059684450761274519089707288640675613921057578270927271277732555442610816054128994568193533/96593708724136734831065500994153486534422151215638624237710320601921312336876964523792966385009661427771054980016154316210068105931623226862175000 | - | 0 | N0 |
| 114 | 33 | 62 | 61 | LP | 387260820727925104079797493176553384774379417013423823005220833472887405803695888548913322449241127321567113159155186955335241818158666415868463705491640137798444659692552775072298/1671685436842414653957522827128799444447979003025874512048900104913607592940122500161113961636826723256663723667740209581507611504889401668610508598017 | - | 0 | N0 |
| 114 | 34 | 60 | 59 | LP | 1671234977975104242602962485479443546189306090752839183368112529788276648480177199773788389033799058375095302607941091714926754348277345550140003977087251308180106520951485425460994022543768313575262997802492572167339/135036527895631304275552090148368076885495337847410239060843273514856226509142650791436699520567339965921488685487189921149806586727371545330528508866052059870137600297459757815245560112840 | - | 0 | N0 |
| 114 | 35 | 59 | 58 | LP | 152573391549944074318080143793890547248379993159994769818529710272271299341141199588501813230450724253442863364367678288252581681607157228770804781279520675009153467659406224436121309262460425854167925561282459510694360831/18652188290656570025670914495201971798581617889576931277422292987137186898829320861857534260600023665838067442592434950335923796624468068091014645181904568501097143947902306840913186509528663174 | - | 0 | N0 |
| 114 | 36 | 57 | 56 | LP | 3240830626496852623373763399670622496365438666995509382116225348076922028034498968912306468514380961701213270156514082039025274418624341310171906150403868776925106045801224803936131744109880392167282568321/7156024228382405727664090892675969927211379884195151129653974533182275124179367758404638119418217806602082605876367700291582610468529012022042913092111710088500570674688303320597 | - | 0 | N0 |
| 114 | 38 | 54 | 53 | LP | 4781256931325538132155207199538303430579922048614018230908231406924217867885786574092923004096315697115987219128120384010863668842506378110486237010859848004434096429457136000164765049433063086310173496/253614669306511653600494490185337279471405654170466428490301590805645356827393252150678631550134484343269278486894077048387109735561237874157421681733320129421179337906708650539 | - | 0 | N0 |

### N0 · Lengths 115–120 (97 cells)

| n | d | Old upper | New upper | Proof | Exact gap | Residual zeros | Depth | Tag |
|---:|---:|---:|---:|---|---|---|---:|---|
| 115 | 25 | 74 | 73 | LP | 16098466777249206505110213558063216888421574936810631486713466816825/135591080972595597265252461087872 | - | 0 | N0 |
| 115 | 26 | 73 | 72 | LP | 3258872580312640714432619042022698882278959945292464789820679397777/86696972959999331510103923628800 | - | 0 | N0 |
| 115 | 27 | 71 | 70 | LP | 1908795393696209544187811090527987496119974853225479385266110428089635588002657119846/584349118786099786543398718877275805503262129517095 | - | 0 | N0 |
| 115 | 28 | 70 | 69 | LP | 734932458919494009378644572062242634760718838188562757765454958028388076552/742354432972637695215276493373823151390625 | - | 0 | N0 |
| 115 | 29 | 69 | 67 | LP | 2632818627783373433577431750157629745961497031727948622967832172546773828305751837309918006802068573549292206201127957/23915727926946558659768268157366128370624129180825121387454514488912028933207600253150 | - | 0 | N0 |
| 115 | 30 | 68 | 66 | LP | 3559506427184206145045287178594568402253365774033231121983757643999342600693964813561773214894639275135747215902618275232979412038032960545116362/92366144550794418561912317408943844041266236847369815507766126612146655137139755930568766092528138716585111179085 | - | 0 | N0 |
| 115 | 31 | 66 | 64 | LP | 3401724704133801902011075456548748310326662932163998705285592860000987958871058082541126015330148107256327379864994926460489944076099003127252093097184596519/1317047262330309240676659117591103790672206858108581122391615143143649639225469483618260782122755202244116460435421871769600000 | - | 0 | N0 |
| 115 | 32 | 65 | 63 | LP | 18118104066530772454355503881539859595688385323769729771132589711006894463784319020901814669854157478754085722356267075395574880146396568169570708360750519492379844350818359102325487/14435511126883030483193868745572715777208131849317331795767533206672627238062022933115474905798332134255499260816394065483636574306241754012733105390625 | - | 0 | N0 |
| 115 | 33 | 63 | 62 | LP | 8436190552859172329531314654399047649632325162347643278134152326159164414256965954304303463972616162022933924718380314010627071351550529224066372349020664547037677256809563609000935762/11419279745885749974260783897962879093868513595455327258495416180636251176697888092091613302966874748815838317014472971813805883200449088330271258981312297 | - | 0 | N0 |
| 115 | 34 | 61 | 60 | LP | 32528555529106100917660206966042283647536832269096193192487182890301341421037925176233646564900969162745517183640284580910865421641453500377930564861660354570218539452241647603489161302678942616002343/715631624368899736453435018087365602249908330660054196959695321752997318097062393624803553486998966365052873029640479255104520109527530915578555594656688420804360654002180 | - | 0 | N0 |
| 115 | 35 | 60 | 59 | LP | 1491644980389259487568569938973450011745152927197042533055710048026038983107868198237223485276632666206988808051465404042288536865617512255906067408969852267577902004986128221566115880330540146090214118594706707/57002820430393691290153781168600916389114080289858594800801665465818134277977539627391106221802874571149349283314534847331294782258136996013457979615732296203163821722274461781299847 | - | 0 | N0 |
| 115 | 36 | 58 | 57 | LP | 125791831446876698270859112508371355225387077089758432605614161898354052555129991202221052108550944143524649271206961018438098603185613293035304534510569027256706810519320470437768017980954731302971060579983268104918214/80936112414380892050487587737401635966328423594995743697856760982844357581211381676416199431193648827445504557179388980310060019495883413606864496151323464001504666365797494724621457018887559 | - | 0 | N0 |
| 115 | 38 | 55 | 54 | LP | 157199349848398762523763425796641709242817066278312871007768341345420921445960108594663312462522707481443565015303453471626025029937268370947306530861686781394159480723690495828658687474118396462618254/2526096571340440365088282548853612589857568944209347105654204707057171384809462547518086442602400894123968559616698499875025745918729231548433103796781137151210101161425490175 | - | 0 | N0 |
| 116 | 25 | 75 | 74 | LP | 31257005666717609201853978879441261416650472801516623874841532203/82834293650880143209011176821 | - | 0 | N0 |
| 116 | 26 | 74 | 73 | LP | 635583486612588006310767524128019656540119856546912843725207495/5261225580433898841075106538 | - | 0 | N0 |
| 116 | 27 | 72 | 71 | LP | 69319438601286658709861200611472126307449317303557037428212530728527164/6018189933349644002622127692775328125 | - | 0 | N0 |
| 116 | 28 | 71 | 70 | LP | 8679548954024737629878648987485574868057128355422417646946439221049027509505524895806424514/2592023503517661943332999577627148547097392131588034746125 | - | 0 | N0 |
| 116 | 29 | 70 | 68 | LP | 555581495692221226989504197841496018675070921816032783289543402873009461204280753329614555500007/1522385944883271253377854905713341551131544923992411446538489000 | - | 0 | N0 |
| 116 | 30 | 69 | 67 | LP | 801245273223325417087769880717529811715471850452886966449580071120697254689678426130720749588698059698859987952530311241039779472/5963977984109473951653817755826788793826683518863792936785351231091065609270857464954848871015375 | - | 0 | N0 |
| 116 | 31 | 67 | 65 | LP | 594010866847346672445420436887277655670227392479195858146622549533239677703286184444291757000449753813343321166942235571647182308960677503574252850081479/58624477804829938705913107822014841158703276532194978037596558167914523470474290664303552225307804813706605453476249256988 | - | 0 | N0 |
| 116 | 32 | 66 | 64 | LP | 3102794198570189565065188653129611281376308637170544245532276186985825542930458992809964007614799908103172502498626246940302592201819316148550490318135891497277735331963319759489/669615158020381292948350314641902372706736426721006933205301411009576835152498563675103942105581658712002140265840985534479615649086514212787240768 | - | 0 | N0 |
| 116 | 33 | 64 | 62 | LP | 49481516506695479939042644802547151737873390568452185457325788411405939751721711036547386352236165213838722674631379917796024220036363833357376674143875868073930714918130143478548/1558599846026353738590922341826186642767240395535154138295638357389510702951484313300858713541454404437098343423332946627187791910250799437564016057067 | - | 0 | N0 |
| 116 | 34 | 62 | 61 | LP | 30630548737773852543600131994876716950975540159838887144344819904926046838281760420276603605368919487271035469532179743642512948626417051182759286753221906153624310983090449497346154512752209592/193349412423585208393342484142963352709975548912438705965004688663331852398981873997527098043078938051955975703727030175043371180808264003020746956145830640566719015 | - | 0 | N0 |
| 116 | 35 | 61 | 60 | LP | 140245733028747921340067543933545276545304030240133104317060205015721544990374148899424028024351122057648671123731325014273691090904170758590198230798775627124474238329141896959523458981486640212865727070447392618606959/1722666887386419442083319109658308143348960067512803764821420681403750082023484266880632332351686451031125583837881621900340957024209836356018737900701604933634881489661616383953512859155320 | - | 0 | N0 |
| 116 | 36 | 59 | 58 | LP | 4623423333141423335329109418882463246639560199643920523582208795332814331048763401443719499832126331125355914619268656855322227140843125037853624306564370824944715286164459885595296615330669493960172168961961511254125857648318149588683124/846755485924388450760514615774059673980059649472939994673742692855647883050190791204490549987969315791766664593386172343871565932608355811328214636350811818779945284923635250309504488496016152904249312735048939 | - | 0 | N0 |
| 116 | 38 | 56 | 55 | LP | 7841901945148144098123299171397287975556666144394810744049751504582853078272296358308194489550101091559577157358821740111066732805218906283294396816021505649601781094323906014073280320723082974590761780616369622/36208598446258368432472076645420705121059445892643416018684673793046578932868780006517628084579073578246509100547349654058112792700580524336986285638708776484633958314515701112273999199 | - | 0 | N0 |
| 116 | 39 | 54 | 53 | LP | 3385726652424351790577070436815204262118598005136520506244387919338252450666996781657598619093944594988919793854188997729568508523411756076408038407337218299783859755828451853372993477961321584932719369035829384/1140095456891529239923254044087908249091410778459921624634610856523739075703409762553415146045195115205986953044317816943441910271523929636458696223213187791469683944040035802369306608709 | - | 0 | N0 |
| 117 | 25 | 76 | 75 | LP | 9757593484739313427328488537546884974176600813153489348391751/8187672452122375540900000 | - | 0 | N0 |
| 117 | 26 | 75 | 74 | LP | 376563957324227568593792797995078700851845650015470776809735623/979575610484956693372093048 | - | 0 | N0 |
| 117 | 27 | 73 | 72 | LP | 18751564702344905082051599042839512776089669412554985851453479521542977/499685099461868664230175690854252800 | - | 0 | N0 |
| 117 | 28 | 72 | 71 | LP | 25907998956384811934946663656648867171527993691274766150736732363301/2239048696701339598263069658830625 | - | 0 | N0 |
| 117 | 29 | 71 | 69 | LP | 60270093748244070925210617290006066701033521152636597830485278186542463739749373486403687762990564826219589636288583496001/50995581921897504864854519916130780899320898711649109290083679823825038665421807427146535 | - | 0 | N0 |
| 117 | 30 | 70 | 68 | LP | 31697810698743963320252936030237790516202169661122788337226993267553321191060043073619913814025566803131895377/74742331118433952252180623029861441758092503835330903946290723673120672635200 | - | 0 | N0 |
| 117 | 31 | 68 | 66 | LP | 90352758804518251946868833328640300916640933659795431189084570659086392126897113754328901514937889517468413474444265532780051566451113786851546/2404183517187351467105879278858810798625124749171246102246225198103779175179506674269189485973404838454543451141 | - | 0 | N0 |
| 117 | 32 | 67 | 65 | LP | 1502954047949190653705843212633832490287229424061977837787185983367678910230008519374564767453949508353334066179137142409746287199080680331967818784291342251819885704867921/98863727384854559093561529218834526323352065412007082392546348515088837851702393605070497256460765887423155788448426318633030425876161596032 | - | 0 | N0 |
| 117 | 33 | 65 | 63 | LP | 6483494974843495972648791991166562951349810345077129095783002661469933937858572006144791666975526330595905815867872405819186808066012902036215128495036737477065625635406306522256380023/21592304118181151544598619844880936027403402164346428040190283361742552900819873854426183604021565385568764717893433717029068046529107125786977090487063296 | - | 0 | N0 |
| 117 | 34 | 63 | 62 | LP | 1454549732621524259674022025298051531384934334928347979099764663724014003548260415977819537435851221029050044776975900014977151480769424852148805377624037872127165645768308488916877341384776853420244481379331938/2691509535147309276576072655003765294226421285941392653111438627570302002560599118486512381674192138412696799761606316706313892635294048903823680107904979158458548059444489043025265 | - | 0 | N0 |
| 117 | 35 | 62 | 60 | LP | 23157644525536702651192887534104338538281117040318481099514533767323175127617378666092482831653708686845480727631515152300028128240426178825819201173333581914465152306626487121427108372063193610063057809223968288017290120684197/9154774805082460249006799284706809829605261977030311290534721668105765297276697389504039748573150445728249682975228487280175166645583191098533675342725311347664460937814817156978933223095956024706027 | - | 0 | N0 |
| 117 | 36 | 60 | 59 | LP | 360084159171465366294676224956183308280711330189971364713677688567763761957992862804697092200435067942439097730441287996788669786674380414740083443369656916854352168268990101126307963432725295199927759376286877431905183757452414852383030012575311/18693981012820931462854054812328186793098753594538291632972166259863199312875365119218017761936529393593694062540395452989239197025956460271465996052389823255555543805473853205982651963442327724595668885031618797635612 | - | 0 | N0 |
| 117 | 37 | 58 | 57 | LP | 222085069479046576170831525036126557756207147347850511217978300752915813222096908141915456152952199345437449661897404198593380300811664626378911824655754571422833042765421372881594351318171419984426976221375021806950918806503/912920480083903268406024448096953608302509136518414158411718089468270518473304494203575120085558885095682840168992939711396778377252308748000705470500187206319128669617013210597758953618242642094028 | - | 0 | N0 |
| 117 | 38 | 57 | 56 | LP | 3743627287890798161017720180698015024207587912193532531122044809817476486656351914130524566967506625356614003504924801314755806182137906200107755193166323275261091496800075840079261400990559639572110704628848767300836/5131257018940309309343305669768007277532091922700436738966845062390457946588924973883579669416174450441726158990472743490254546245104444423766542547867463939644278944254695639483404370150487 | - | 0 | N0 |
| 117 | 39 | 55 | 54 | LP | 83066925600916405849298373607571454426297296533986522139593009983222207474747783986695690799246538085672947777213537290167151988158703776822417823777615171570539514218687790627160446361835960274430994880210490523776/4226178048645114237274477352385575709627893702744121957575363329102166450911805307165538202897915097727505794909169528893222636313518395081523478136398796425324596575654917992071397904714125 | - | 0 | N0 |
| 117 | 43 | 49 | 48 | LP | 192678402043777362600432014085074602359970145638855033053647554404062569089534311657847800296157212862462657319887563876315371/9829904179681878807428138358364206742404674297352430725374737964052525634498873118940436094660620702087 | - | 0 | N0 |
| 118 | 23 | 79 | 78 | LP | 700676832659431745683903112863592086084219068094358015932870887018/273867161151239030893968515065 | - | 0 | N0 |
| 118 | 24 | 78 | 77 | LP | 134968710665996497724244030231201245206904431384948927301844669/941899362426062752634842150 | - | 0 | N0 |
| 118 | 25 | 76 | 75 | LP | 120961949373316953940717944079212298588913380406075118469614861/1526422264864884452065000000 | - | 0 | N0 |
| 118 | 26 | 76 | 74 | LP | 1144257505514699619017281778621682289798921068299038034022/343212391038200165070875 | - | 0 | N0 |
| 118 | 27 | 74 | 73 | LP | 3053369573129451542964110441458544829398854385148647045854945666962483/25123746999332972095079189067040000 | - | 0 | N0 |
| 118 | 28 | 73 | 72 | LP | 7351412624743191591686468701552171025440577476869793049465421/195262991720889471451072000 | - | 0 | N0 |
| 118 | 29 | 71 | 70 | LP | 1729972667581335715744684168604497549799650376638444944271632033182159924014695102702804363701254117050558422389752705895536/444036343342875073983361522706727304793381392581436069883871567676919848733542761724514375 | - | 0 | N0 |
| 118 | 30 | 71 | 69 | LP | 345174287869203592002716423107894275099442125193180483550208066083115992295134760063193419549004704880302109451855360228145813/252839332470832055163663083445192847466806220853664434814904633314022511245203473815730380416 | - | 0 | N0 |
| 118 | 31 | 68 | 67 | LP | 53039049372547088475823619871102160598676205280770311868181639029456209367466213603186544901192246138964675970992245456597780069887874641255648/396333276640976389808218024336133940230206738025500499915604736578305679572433076454087401829048598875679729125 | - | 0 | N0 |
| 118 | 32 | 68 | 66 | LP | 730368782880622571069014175398331803783098355169264195549136315958219077104460125443499014163995373714924312735479142826780560477997555199736303993173852887119958/14668787791271696407925023137914858706258919214402102690220197956468999122386180762562585324855524410077585826757024673047287154287 | - | 0 | N0 |
| 118 | 33 | 66 | 64 | LP | 231684646255292768267224200571102078548303374156856094789404268754741552013130050266376351707442922713876559036504432496600220829369936422553774874514144406732815634947867166766859/121673164346946094807858577395810700587116434441086662825763495589266535931955845279723923020307667957546993304955856479722031270386847698366497996800 | - | 0 | N0 |
| 118 | 34 | 64 | 63 | LP | 3141006756947419437755237731735539322566068546594793053658885270926369080462807861925085534381809959225099499060390725898292228615383571436234597730061966972293590729929320564177348614316384915582762806913811/1783093401906026637289244921946625380081982216918940054574565770784092908488608535973556645364744425635445769727440099963994200296654543407937203873093762793138686464501661761375 | - | 0 | N0 |
| 118 | 35 | 63 | 61 | LP | 6210006444024859987183315499328746979730744006866205679069115494262917191116984386886106130486138664524919470466605572127086317684055763542133580984560713924842365510479573654878105653111800564352876465677210296981007260360/129474333583306185347964107439464119235575993910095330656163985947497248430138559758171553400680338772974946897794891998729502604915647871197833614237980573142613641996630345701616901476219577851 | - | 0 | N0 |
| 118 | 36 | 61 | 60 | LP | 70016588741541596134484257649806050797563826295286164843187285352709478393954089264437582884852509051871413591988900587590471852413694230970721545474721806634366904222547699010761836947958805508188028509773561326646172096080535744584457285723302101/1137833607702830861657343374327177605573286298500606016639074359096574517119590689942279796926995064678649629847067027463752150671334141884376666991392114807183147761376806300598995053887054775818533850667539582586149800 | - | 0 | N0 |
| 118 | 37 | 59 | 58 | LP | 3678181438860679048093585396799482230381672601998592193572427997848620865718610885172511239515684435651431783247961483176524917179279130406926542413612318897864402448831727192031912288680068335904007404912979382356903245446982355661321183780487968696/2282206190891770613741706053489922871256260904139346064386496097794272445097971715218684747897355908750151027018418397819743733503883688636782373853319728231391600485663716790909590147128088344135244269488956225278946726487 | - | 0 | N0 |
| 118 | 38 | 58 | 57 | LP | 718165713679259241345758472511628972328777291371245232947081073120923417080304333173160401221520107040306519158241423403538236617646714561975279448034395177774472548278450756700229890553097678381024042583854730327793373953069376331118894093/301206965536291465276275098396556037009213289434911543090480152544761969382251138509258427030231928358360965895699927386194071853752607808020253446682158272994595603013942862379396156338873646020732470488724821287 | - | 0 | N0 |
| 118 | 39 | 56 | 55 | LP | 24517312081988747406930996591238844485387673868731580610365765541284690752391849492358793170628146666626850182300577060267929391003874917435693412632374559996719627402811554325345304884431098680512/250454630191758571583824096534250283139564024546941296083227953095925714838866830471026012970096984779076282114729414791232244062584738309288886959713971159583673605699099 | - | 0 | N0 |
| 118 | 43 | 50 | 49 | LP | 16937689775603859301413819318016427733280027124437922675349399356553410480134827561476319630026864870896375033115779918433856608583/122717708791396358312967169444625558750720805235346610816638657643741140045038910861172743974746164250609067 | - | 0 | N0 |
| 119 | 15 | 92 | 91 | LP | 254073384806465476590014089275745646957560264459130137776/340093533424645 | - | 0 | N0 |
| 119 | 23 | 80 | 79 | LP | 1821859718556725926680161804663396926231086606550095115690272/113957180813301186521875 | - | 0 | N0 |
| 119 | 24 | 79 | 78 | LP | 100265976112331190400654248341067151251005149167543989426249912547/34333661747460950358579275180 | - | 0 | N0 |
| 119 | 25 | 77 | 76 | LP | 100447053926302439388838749298774144363370859472468213168082727/129391429459429069240000000 | - | 0 | N0 |
| 119 | 26 | 76 | 75 | LP | 318059230200122515209143805867752316064589301337442551221465702/2014621318885844665011640625 | - | 0 | N0 |
| 119 | 27 | 75 | 74 | LP | 5414419701364044903422650836715241699231317775090702315294922645119606289/13921894648401234748315045315585217888 | - | 0 | N0 |
| 119 | 28 | 74 | 73 | LP | 30028827812937570075675879440690719661669817360807133315127042229093/246289456225517639738972822240000 | - | 0 | N0 |
| 119 | 29 | 72 | 71 | LP | 4990983621683579761099070427157432364747439846989492854448852833864250101852527463725551382633504/408725861655870967653801197968308689998902940056609421205106241 | - | 0 | N0 |
| 119 | 30 | 71 | 70 | LP | 4888273452918053744628591169368305610277341051204792959643836604384905756993954310497860896881007593676955030257269524108978302617271/1117966993010345670474362829966240344197583946756693867846791807257125946334306923659951911832632375 | - | 0 | N0 |
| 119 | 31 | 69 | 68 | LP | 935085728805451629665610763355375685165999339025486190961395013690468789826184541292147957891088511770168970127507425744994986/2142611648136026735701430845866689731535274839710505673063506499179097249163350922971192430525 | - | 0 | N0 |
| 119 | 32 | 68 | 67 | LP | 17782492749257833583142371064323103646553246624366832162282439789315840324875413410795938707304719741072551269192828139554453054636415916331949799241249472587018636342072/110156434946726708219241762482338298224464006631967276707761708307509421156863006981205347647900849348924039914702282962512055938447498075 | - | 0 | N0 |
| 119 | 33 | 67 | 65 | LP | 347179701711024893994102727762311916580833751346897056088758978681984449165961012810557727340983784494085343036967394672121005743612731907171938492262661606362684432355165/41767044719740383570492485186893629430271787656222437510321900504524416553898637071353682779577537514894253033320296483717462206858549154816 | - | 0 | N0 |
| 119 | 34 | 65 | 64 | LP | 161546417898469478407013042745752448820009760055957531885749501023538466252664293464933660684038452360512936031301883996942266277152534008561612191718073186006539300914099224894621943255334539209916549120451/28730136216577683820521900285980427002683410200419029448154167061308241858786265834643240014503565648138190854650527000209191001133168434702152751328372858141867699379244996580 | - | 0 | N0 |
| 119 | 35 | 64 | 62 | LP | 20440800522659347584466709902689376753718901136766813670516400990162081650468838481568019564559092541236889292823838816157526379922378220146578717731502948156095444676995500853211326025802203365552715724602008789944859765793176002/82040671183064949650347788118017819941659096505628396524022996038857312675138058447831806675377365392384858150774620873492963083434998758460815570868357516230617516461219663622343171394016249180893325 | - | 0 | N0 |
| 119 | 36 | 62 | 61 | LP | 12642422982516440929843862574829794037311711548518752589673897306938231124011551142810411707536131990422853740535737241698772967057202384167334657583473956080075695005296269680434615788454033503301573036825509150262684570170205075858792745271/62127726694393405879405839412822687692942484939505922117397342867424475498473345825908600936809409633197673262341771969290491948386461224290816587186913138126680081297819564570678941057994852487798488714448083967 | - | 0 | N0 |
| 119 | 37 | 60 | 59 | LP | 19730740757949275443928907570639185990543275220615557620765008802068558055038679126062110664264125708618881657567235775566541289132248906699097413420509898639871301540093842920401386659512309383221282298052091364625466634580453651772037/2128993906651777172624931045593289345008096365590828157961795818835217767573773489407799739184725659950419607080475921500434124102944725186251195221679093580734152920467650587010533235368747702343001631131021 | - | 0 | N0 |
| 119 | 38 | 59 | 58 | LP | 195487159664973883272901604822516450969335263218572750935402335058158455904497756525708007114313389541299079964229783711322054244620153305091984390824081351593488086920970080122114771712622831111013209662015690161746304311740220874201/25255819715739566499445967341596210315978488209086071843018375159640617041739694914543699156595760695746180788420115167356887683526784690288303216720724156624969676077592029838568917178714908074543807684063 | - | 0 | N0 |
| 119 | 39 | 57 | 56 | LP | 3659922854814593846061507726074828680948760289862180300922599655002917266425333085297365214399887376380106294720549068768814080917057135632524480706993543187171168268660117802046399064860926676875720438633531357376615019803/8930432000680637329932379341475222256945622490878007369639525908498229751495776522464888641435617619262649361795315749882756011430305271826633186812674223169391550833343659568054545091872551831621 | - | 0 | N0 |
| 120 | 16 | 92 | 91 | LP | 254073384806465476590014089275745646957560264459130137776/340093533424645 | - | 0 | N0 |
| 120 | 23 | 81 | 80 | LP | 457980747124586486199064149780392621003206275493188661857925179699/5943176758034166958260328960 | - | 0 | N0 |
| 120 | 24 | 80 | 79 | LP | 38981125191291651148102430033788063366950289127812327722206050464/1998703833054544976467982875 | - | 0 | N0 |
| 120 | 25 | 78 | 77 | LP | 1137775196076089452763414101968276013816281603312828937172199691296/330928566487596136923754199375 | - | 0 | N0 |
| 120 | 26 | 77 | 76 | LP | 34327595037953042538160705995650580200491782620292066516702381/37842511938188773169921875 | - | 0 | N0 |
| 120 | 27 | 76 | 74 | LP | 51968954384243000154886059004103020916204769742234754592691018350454278/3192287519447815333971337658796728315 | - | 0 | N0 |
| 120 | 28 | 75 | 74 | LP | 644559405700531394619341224076916335150690204416130754269213115622737/1644292330941089847470599183913984 | - | 0 | N0 |
| 120 | 29 | 73 | 72 | LP | 3647140835418279453154930355550158216064876916359098385295453392488242400046486459106176977083216116/93936822850999159934949484021632899797975411062466467501454294375 | - | 0 | N0 |
| 120 | 30 | 72 | 71 | LP | 569746642494479028792595446272961916341497209911451529792523202301476801047369423333225339821831149384663859612221609477442028984/42450411201970749479686968029010039760375323552632901833436007419588862400617208521956624426695 | - | 0 | N0 |
| 120 | 31 | 70 | 69 | LP | 4436014827849477636024681539617308636453292694548313681024611313203121991931154148119816887441348331274708521232512409744249/3055579689772197597126596221312921792247719835624935755185292156381938632316626991213320625 | - | 0 | N0 |
| 120 | 32 | 69 | 68 | LP | 2128531000572841345900744726003545405347116516218454930430495710646809718659888954125807429097002458750339487851776181776196948068300272571043310422013304821454471295006832878238927/4122385303124587271520233470337512021897450321299420285313509046615468798001821227582619259345119847593954623503781222455590709927229767432376632980 | - | 0 | N0 |
| 120 | 33 | 68 | 66 | LP | 9882381271571660861817089725204857008880715178104287498189241174163510207238626693677061158106799364619057516698157936839125953253811789992145057866103548433470/309114569182807495497142660243267010028214080053203537246780002378264759968315264545433196972625623692452438952331581602667609803 | - | 0 | N0 |
| 120 | 34 | 66 | 65 | LP | 801607853356099855566767365858135660238106251088745887284203667516564894475200113820588964140535063641894426156353646272362361156409054391937551235326823789591671215776107265610288967484667527397777841543141/44395033374687406048892603199206532186756394690706067827735520904100688968244883035138663145694053035282040325053762857330826901755348009270551437059746490777256311230609576400 | - | 0 | N0 |
| 120 | 35 | 65 | 63 | LP | 14879947822934445177024830302064262150431730739136817632910697582379302639478625691113601540946929479951130174850437427363374480549698605291811416319755132002985193698885122255129862967286271821536/15315269664882519826304334292653993681349649521842031707814769741113757847513707392776908084655548498549028203415400689816251778405456984538850226352962778857467390755 | - | 0 | N0 |
| 120 | 36 | 63 | 62 | LP | 30947290412588786200496272049828467021551583593853871905826331651761721961448206187798389474140963599916334024213793368809104582475876145828286874087080793481601058854066713809767131089273681934705789874831124389303073349947650658/47094578315143664839734624926387413034808822786773213757974082139795579179110021554727055509189041839308417999871377435809650326613043367728528903240026386574262085144062446666560636403514112422793965 | - | 0 | N0 |
| 120 | 37 | 61 | 60 | LP | 566507284151387796091794280090164654350533033405649844030742054088013870568108203774668373625422229821464174543518043404369440193544345210799734597248026252342621656903898216556497764295110143851914284451617266044885171805777563787629201433/17632335386525604688907526566658780769244983818161326213077317748559505150473424765599849289074506524178878280056256305022100272383631622474139002265048297084229333572752463348420074770467728351972277946112322102 | - | 0 | N0 |
| 120 | 38 | 60 | 59 | LP | 43401242422516508842723406786873574035262901854013283747492431111969352622531713326816742453447605177669769807847681351225471361058908975896751541612511690830378379832361507424171639615912346386986525111024804326589459194902/1793657045410059146493827764011210570908232664206675259508530472783777566842384029940397897104067942360055565897763132443771721181864902528159797202062188117856016242669208374212560460143794045253 | - | 0 | N0 |
| 120 | 39 | 58 | 57 | LP | 925977756888962789740132013765533006246080138619074058606627787205671065006861712458223369744671356118411544127280923660068296162917983653354529002190485548031804277748388861545077977891791717101876921245291512531205248366734534952/648002383454633900004825230748251047790366730046586509557477238313150035791547336810749148140672980729260048667390066876258753994345143786332486746378829063940077107888940777993477356875492231593043517725 | - | 0 | N0 |

