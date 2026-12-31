# Exact upper bounds for binary, quaternary and quinary linear codes

**3,095 strict dimension reductions against Grassl.** The comparison identifies earlier bounds for 2,938 of them. The other **157** improve on all sources located in this audit. Fourteen open intervals close by explicit constructions. **Six of these equalities are N1 candidates**, including at least one over each field. Publication priority remains open.

[All claims](certificates/claims.csv) · [Offline verifier](verify_gfq_duals.py) · [Explicit generators](witnesses/core.json) · [Binary and quaternary audit](prior_art/FINDINGS.md) · [Quinary audit](prior_art/five/FINDINGS.md) · [Reproduction](#reproduction) · [Layout](README.md)

## Scorecard

Here $k_q(n,d)$ is the largest dimension of a linear subspace of $\mathbb F_q^n$ with minimum Hamming distance at least $d$. In this report $[n,k,d]_q$ likewise permits a larger true distance. A higher-dimensional code would contain a subcode of dimension $k$, so excluding dimension $k$ proves the ceiling $k-1$. Zero coordinates are permitted.

| Field | Search length | All $(n,d)$ | Open | Strict | N0 | N1 | Equalities | N1 equalities |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| GF(4) | 1–130 | 8,515 | 5,340 | 551 | 502 | 49 | 9 | 3 |
| GF(5) | 1–130 | 8,515 | 5,911 | 2,454 | 2,430 | 24 | 3 | 1 |
| GF(2) | 1–128 | 8,256 | 2,980 | 90 | 6 | 84 | 2 | 2 |
| **Total** | | **25,286** | **14,231** | **3,095** | **2,938** | **157** | **14** | **6** |

We examined all distances $1\le d\le n$ within each search range. The reductions remove 4,046 dimension steps. There are 2,213 drops by one, 813 by two and 69 by three. Each N1 row is one dimension stronger than the prior comparison. The 157 N1 rows use 107 distinct exclusions as proof roots. Some roots themselves have simple implications for others. Counting rows measures table coverage. The headline closes Grassl's upper-distance endpoints under subcode monotonicity: at fixed n, replace U(n,k) by min_{j≤k} U(n,j) before inversion. Eight N0 quinary rows in the original raw comparison no longer improve the ceiling: (87,32), (87,33), (87,34), (88,34), (88,35), (90,34), (90,35), (90,36). They remain in the certificate archive, with its historical raw count of 3,103 rows and 4,055 steps; the corrected count and step histogram are replayable with `python3 -I -B verification/monotone_counts.py`. No N1 row or certified optimum is affected.

The 11,136 remaining open rows have no improvement claimed here.

### Exact values

Each old interval is the inverted Grassl dimension interval. The last column counts words at the specified minimum of the supplied generator. All 14 minima equal the requested distances.

| $q$ | $n$ | $d$ | Old interval | $k_q(n,d)$ | Tag | Words at $d$ |
|---:|---:|---:|---:|---:|---|---:|
| 2 | 124 | 5 | 110–111 | **110** | N1 | 14,308 |
| 2 | 125 | 6 | 110–111 | **110** | N1 | 297,838 |
| 4 | 59 | 5 | 51–52 | **51** | N1 | 7,941 |
| 4 | 81 | 58 | 5–6 | **5** | N1 | 342 |
| 4 | 119 | 5 | 110–111 | **110** | N1 | 173,100 |
| 5 | 59 | 44 | 5–6 | **5** | N1 | 1,060 |
| 4 | 28 | 5 | 21–22 | 21 | N0 | 1,602 |
| 4 | 29 | 5 | 22–23 | 22 | N0 | 1,953 |
| 4 | 29 | 6 | 21–22 | 21 | N0 | 7,584 |
| 4 | 30 | 6 | 22–23 | 22 | N0 | 9,480 |
| 4 | 116 | 83 | 6–7 | 6 | N0 | 1,428 |
| 4 | 120 | 5 | 111–112 | 111 | N0 | 180,684 |
| 5 | 98 | 5 | 90–91 | 90 | N0 | 108,304 |
| 5 | 123 | 94 | 6–7 | 6 | N0 | 5,700 |

**Finite geometry consequences.** A Sidon set of 125 points in $\mathbb F_2^{13}$ translates to one containing zero. No nonempty subset of at most four of the other 124 points sums to zero, since a triple would use zero as the fourth point and a quadruple would give two equal pair sums.

Their column matrix therefore has a kernel of dimension at least 111 and distance at least 5, contradicting the binary result. Thus the maximum Sidon size is **at most 124**. [Grauman, Table 1](https://arxiv.org/pdf/2612.35052v1#page=2) lists 86–125. The upper bound here leaves a gap.

Similarly, taking representatives as columns shows that sets with every four independent in $\mathrm{PG}(6,4)$ and $\mathrm{PG}(7,4)$ have size **at most 58 and 118**, respectively. Compare [Pavese, Proposition 3.1](https://arxiv.org/pdf/2305.13838). These consequences do not add rows to the scorecard.

### Which proof earned each row

The table classifies a row by the selected root in [claims.csv](certificates/claims.csv). The `action` column there identifies direct use, binary parity extension or propagation. Some proofs have multiple ingredients.

| Selected method | GF(4) | GF(5) | GF(2) | N0 | N1 |
|---|---:|---:|---:|---:|---:|
| Ordinary LP | 482 | 2,414 | 0 | 2,896 | 0 |
| LP with residual zeros | 7 | 22 | 0 | 27 | 2 |
| Rank and weight residues | 16 | 0 | 14 | 8 | 22 |
| Shifted moments and constant-weight bounds | 35 | 0 | 76 | 12 | 99 |
| Hermitian rank-one extension | 1 | 0 | 0 | 1 | 0 |
| Projective line residues | 0 | 12 | 0 | 1 | 11 |
| Split MacWilliams on projective lines | 9 | 14 | 0 | 1 | 22 |
| Split MacWilliams with rank | 1 | 0 | 0 | 0 | 1 |

### Baseline and priority

We downloaded the [complete Grassl tables](https://www.codetables.de/BKLC/index.html) for [GF(4)](https://www.codetables.de/BKLC/Tables_color.php?q=4&n0=1&n1=256&k0=1&k1=256), [GF(5)](https://www.codetables.de/BKLC/Tables_color.php?q=5&n0=1&n1=130&k0=1&k1=130) and [GF(2)](https://www.codetables.de/BKLC/Tables_color.php?q=2&n0=1&n1=256&k0=1&k1=256) on 2026-12-29 at 18:05:10, 18:05:14 and 18:05:26 UTC, respectively.

Two parsers agreed on the 74,307 distance entries. For each endpoint take the largest $k$ whose endpoint at $(n,k)$ is at least $d$. The [receipts](data/receipts.jsonl) record exact response hashes, sizes, times, URLs and CSV digests. The raw bytes were discarded. The verifier pins the receipts and recomputes the CSV hashes. Comparing raw hashes again requires a fresh identical response.

N0 includes previously reported exclusions, table entries and elementary implications at least as strong as the proved ceiling. N1 requires a strict numerical improvement over the comparison and no matching exclusion in the recorded searches through 29 December 2026.

The comparison includes [MinT](http://mint.sbg.ac.at/table.php?i=c), [Sambale](https://sambale.be/codebounds/) and supplementary files, [Maruta](https://mars39.lomo.jp/opu/griesmer.htm), [Feulner](https://doi.org/10.1007/s10623-012-9700-8), VerifyHash and field-specific sources. We checked implications as well as exact parameters.

For example, six shortenings turn a putative $[28,22,5]_4$ into the $[22,16,5]_4$ excluded by Feulner. The length-28 equality is N0.

The [binary and quaternary searches](prior_art/target_audit.csv) and [quinary targets](prior_art/five/targets.csv) cover all N1 rows. Exact-triple searches missed known controls, including results buried in tables. The DataCite Sidon scan was partial. Different notation, unindexed work and subtler consequences of old results could change tags.

Nothing about publication priority follows from the proof checker. Neither Grassl's upper bounds nor the prior-art ceilings enter the proofs.


## Proof rules shared by the fields

### Weight transforms and exact separation

Let $C$ have dimension $k$, $D=C^\perp$ for the ordinary dot product, and $A_i,B_i$ their word frequencies. The zero frequency is one on both sides. At positive weights each one-dimensional subspace contributes $q-1$ words, giving $q-1\mid A_i,B_i$. Use

$$
 K_j(i;N)=[z^j]\,(1+(q-1)z)^{N-i}(1-z)^i.
$$

Omit $N$ for the ambient length $n$. For the fields here take $\chi(a)=\exp(2\pi\mathrm i\,\operatorname{Tr}(a)/p)$ with characteristic $p$. The trace is the identity on prime fields and $a+a^2$ on GF(4). The latter is onto because a root of $X^2+X+1$ has trace one. The sum of a nontrivial additive character over a finite group is zero by translation.

The linear functional $y\mapsto x\cdot y$ on $D$ is either zero or onto. Thus $\sum_{y\in D}\chi(x\cdot y)$ equals $|D|$ for $x\in C$ and zero otherwise, using $\dim D=n-k$ and $D^\perp=C$. At a nonzero coordinate the sum over nonzero multipliers is $-1$, and at zero it is $q-1$. Multiplication over coordinates and extraction by weight prove

$$
 \sum_i A_i K_j(i)=q^k B_j,\qquad
 \sum_i B_i K_j(i)=q^{n-k} A_j.
$$

The same argument with two indeterminates proves the split version below.

For permitted positive weights $X$, if $H(i)=D_0+\sum_{j>0}v_jK_j(i)$ has $D_0>0$, $v_j\ge0$ and $H(i)\le0$ on $X$, then $D_0 q^k\le\sum_i A_iH(i)\le H(0)$. An `lp` certificate stores $[H(0),D_0,a,\alpha,v]$. The checker also tests the feasible real distribution $A_0=1$, $A_i=a_i/\alpha$ with all transforms nonnegative and total mass $H(0)/D_0$. This proves the exact optimum of that relaxation.

A strict exclusion requires $H(0)<D_0q^k$.

A one-sided `ray` instead proves a contradiction at a specified size $M$. On the primal or dual side, form $P(i)=p+\sum_{j>0}w_jK_j(i)$ with $w_j\le0$, except where the transform is known to vanish. Nonnegative values on all permitted positive weights and $P(0)>pM$ contradict the transform identities. With additional inequalities we use the same sign rule.

If $\sum_i X_i P(i)\le U$, $P$ is nonnegative outside the fixed columns, and the contribution of the fixed columns exceeds $U$, the system is infeasible. This is a rational Farkas certificate. The solver's real-valued proposals have no role in the checker.

### Residual and propagation rules

Fix a word $c$ of weight $w$ and any $z$ outside its span. Let $t$ count nonzero coordinates of $z$ outside the support of $c$. As $\lambda$ varies, exactly one $z+\lambda c$ vanishes at each supported position. Hence

$$
 \sum_{\lambda\in\mathbb F_q}\operatorname{wt}(z+\lambda c)=(q-1)w+qt\ge qd.
$$

For **$(q-1)w<qd$**, this forces $t>0$. Restricting to the complement has kernel precisely $\langle c\rangle$ and yields

$$
 [n-w,k-1,d-\lfloor(q-1)w/q\rfloor]_q.
$$

A proved impossibility at those parameters removes $w$ from $X$. At equality the dimension argument fails. Successive residuals at the actual minima prove Griesmer's bound $n\ge\sum_{i=0}^{k-1}\lceil d/q^i\rceil$ by nesting ceilings. Also disjoint balls give $q^k\sum_{i=0}^{\lfloor(d-1)/2\rfloor}\binom ni(q-1)^i\le q^n$. A child must violate one of these two bounds or have an earlier proof.

The `raise` rule removes $d$ itself and uses the next distance. A separate useful normalization is to zero out $e-d$ supported positions of a true minimum word of weight $e\ge d$. No word loses more than $e-d$, so dimension is unchanged and the new minimum is exactly $d$.

Puncturing fewer than $d$ coordinates preserves dimension and loses at most their number in distance. Shortening at $s$ coordinates imposes at most $s$ independent equations before deletion and preserves the distance. Thus an exclusion $[x,y,z]_q$ implies

$$
 k_q(n,d)\le y-1+\max(0,n-x-(d-z))\qquad(d\ge z).
$$

Puncture any excess length up to the distance slack, then shorten the remainder or pad with zeros. In binary, for odd $d$ the parity coordinate raises distance to $d+1$ at length $n+1$. For even $d\ge2$, puncture one coordinate then append parity. This gives an even code at the original parameters. All binary primal support restrictions in the proof use that normalization.

An even code contains only words orthogonal to the all-ones vector, so $B_n=1$ and translation by that vector gives $B_j=B_{n-j}$.

## Two equalities by a cubic split polynomial

These two arguments use just six coefficients each. Fix $k=6$ and assume a word of weight exactly $d$ after the preceding normalization. Write $x,t$ for the weights on its $d$ positions and the other $n-d$ positions. Each product $K_i(x;d)K_j(t;n-d)$ sums over $C$ to $q^k$ times the number of dual words with split weights $(i,j)$. In particular its sum is nonnegative.

Let $P(x,t)$ be a nonnegative linear combination of those products. The word zero and the $q-1$ nonzero multiples of the chosen word contribute $P(0,0)+(q-1)P(d,0)$. Every nonzero coset of its span contributes $\sum_{a=1}^q P(x_a,t)$ where

$$
0\le x_a\le d,\quad 1\le t\le n-d,\quad
\sum_a x_a=(q-1)d,\quad x_a+t\ge d.
$$

Remove any proved forbidden total weights $x_a+t$ and forbidden residual weights $t$. Write $V$ for the maximum of this sum over the remaining integer tuples. A contradiction follows from

$$
 P(0,0)+(q-1)P(d,0)+(q^{k-1}-1)V<0. \tag{1}
$$

This also follows by grouping the cosets into projective lines. The checker takes deficits $b=d-x$, sets $f_0(0)=0$ and all other initial values to $-\infty$, then maximizes $f_{\ell-1}(s-b)+P(d-b,t)$ over admissible $b$ to obtain $f_\ell(s)$. The desired value is the maximum of $f_q(d)$ over $t$. This tests every order of the $q$ weights without materializing the tuples.

In order $(i,j)=(0,1),(0,2),(0,3),(2,0),(2,1),(3,0)$ use the following rows. The last column is the left side of (1) with its sign.

| Excluded | Coefficients | Forbidden totals used | Forbidden $t$ | Left side |
|---|---|---|---|---:|
| $[81,6,58]_4$ | $(767,102,12,48,5,2)$ | 65, 66 | 17 | −5,376 |
| $[59,6,44]_5$ | $(75,10,1,10,1,1)$ | 51, 52 | none | −315,500 |

* **Quaternary.** Weights 65 and 66 require $[16,5,10]_4$ and $[15,5,9]_4$. Normalize to the indicated minimum and take a residual. In both cases this gives $[6,4,3]_4$, impossible since $1+3\cdot6>4^2$. Weight 58 gives $[23,5,15]_4$ in which weight 17 would give the same impossible $[6,4,3]_4$.

* **Quinary.** Weights 51 and 52 require $[8,5,4]_5$ and $[7,5,3]_5$. The latter fails $1+4\cdot7\le5^2$. For the former, on length eight use $H=120+70K_1+36K_2+15K_3+4K_4+K_7$. Substitution gives $H(i)\le0$ for $4\le i\le8$ and $H(0)=275000<120\cdot5^5$.

This proves $k_4(81,58)\le5$ and $k_5(59,44)\le5$. The [two dimension-five matrices](witnesses/core.json) give equality. In the general `pencil` records the center can also be a larger weight $w$. Replace the first block length by $w$ and the inside sum by $(q-1)w$. The checker eliminates centers in sequence, then checks an independent exclusion for the higher minimum.

In `mix` records one adds $v$ times a weight phase to $P$ and subtracts $v$ times its known aggregate from (1) in each rank branch. At $q=5$ the multiplier is zero.


## Ranks and signed shifted moments

Let $E$ be either $C$ or $D$ with dimension $h$. Its Gram rank $r$ is for the ordinary product over GF(2) and the Hermitian product $x\cdot\bar y$ over GF(4), where $\bar y=y^2$ entrywise. Write $\ell=h-r$ for the dimension of the radical. It is the same on the two sides. For binary codes the common radical is $C\cap D$. In GF(4) the radicals $C\cap\bar D$ and $D\cap\bar C$ are conjugate.

The checker tries every $0\le\ell\le\min(k,n-k)$, subject only to the following proved restrictions.

**Quaternary norm.** Each nonzero symbol has cube one. The Hermitian norm of a word is therefore its weight modulo two. A nonzero Hermitian form has a vector of norm one. If all norms were zero, evaluating on $x+\lambda y$ would force $\operatorname{Tr}(\bar\lambda\,x\cdot\bar y)=0$ for every $\lambda$, forcing every pairing to vanish.

Split off a norm-one vector and repeat on its orthogonal complement. The diagonalized form has $r$ ones. Its signed weight sum and even count, including zero, are

$$
 S_E=\sum_{y\in E}(-1)^{\operatorname{wt}(y)}=(-2)^r4^{h-r},
 \qquad R_{\rm even}=(4^h+S_E)/2.
$$

Each diagonal unit gives one zero input and three nonzero inputs. At primal rank one the norm is the cube of a linear functional. Appending that functional changes every odd weight to an even one, preserving dimension and raising an odd distance threshold by one. The extension branch uses a prior proof of the longer exclusion. This occurs at $[116,7,83]_4$.

**Binary phases.** Parity is linear, so the even count is $2^h$ or $2^{h-1}$. On the normalized even primal code put $f(y)=\mathrm i^{\operatorname{wt}(y)}=(-1)^{\operatorname{wt}(y)/2}$. Its polar sign $f(x+y)/(f(x)f(y))$ is $(-1)^{x\cdot y}$ by support intersection. The restricted dot product is alternating, so its rank $s$ is even.

To see this, split off a pair with pairing one and zero diagonal, an invertible two-dimensional block, and continue on its orthogonal complement.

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

On $R$ the phase is an additive character. There are exactly $q^r$ contributing indices, those inducing its inverse on $R$. They form an affine coset of the annihilator of $R$, of dimension $r$, since a character on a subspace extends by choosing a complementary basis. The squared magnitude there is $q^{2h-r}$. This also proves the binary primal sum formula by using $C$ and the zero shift.

The contributing indices span dimension at most $b=r+\mathbf1_{F(0)=0}$. Orthogonality also gives $\sum_s F(s)=q^h$.

**Quaternary sign counts.** The values are real and the nonzero magnitude is $A=2^{2h-r}$. The zero shift has sign $u=(-1)^r$. Exactly $(4^r+\epsilon 2^r)/2$ indices have sign $\epsilon=\pm1$, by taking the sum and difference of the counts. Use $\phi_i(j)=(-1)^j$ for all orders.

**Binary sign counts.** Set $z=(1+\mathrm i)^n/2^{\lfloor n/2\rfloor}=a+\mathrm i b_0$. At order $i$ use the real projection

$$
 \phi_i(j)=\Re\big(\overline{\mathrm i^{i\bmod2}z}\ \mathrm i^j\big).
$$

This is an integer in $\{-1,0,1\}$. Translating $y$ by the all-ones word of $D$ gives $F(Ge)=(-1)^i\mathrm i^n\overline{F(Ge)}$ for $\operatorname{wt}(e)=i$. Hence $\bar z F$ is real at even shifts and purely imaginary at odd shifts. Since $r=n-2k+s$ has the parity of $n$, the magnitude in the selected projection at contributing indices is $A=2^{h-\lfloor r/2\rfloor}$.

At shift zero the sign agrees with the primal sign $u$, including zero. Indeed the one-coordinate transform at $\mathrm i$ gives

$$
 F(0)=2^{-k}(1+\mathrm i)^n\sum_{x\in C}(-\mathrm i)^{\operatorname{wt}(x)}
     =2^{-k}(1+\mathrm i)^n S_C.
$$

The parity of a shift is well-defined on its index, since the kernel $C$ is even. If $D$ contains an odd word then the all-ones vector is outside $R$, and evaluation at that vector splits the contributing coset evenly. If $D$ is even, $F$ is real, so only shifts with $n+2i\equiv0\pmod4$ can contribute.

Thus the number of contributing indices at parity $i$ is at most $L_i=2^r$ when $4\mid(n+2i)$ and $\lfloor2^r/2\rfloor$ otherwise. Project the sum of all $F$ values onto the selected axis. Opposite-parity shifts project to zero. At most

$$
 \left\lfloor (L_i+\epsilon\,\phi_i(0)2^h/A)/2 \right\rfloor
$$

indices have the projected sign $\epsilon$. In particular the coefficient at odd orders is $-b_0$, which is needed for the length-125 exclusion.

### From indices to a Krawtchouk inequality

For $1\le i<d$ the zero index is absent from the sphere because $\ker G=C$. In the corresponding sign count above subtract one for the zero index if its sign is $\epsilon$ and it belongs to this projection (always in GF(4), even $i$ in binary). Call the result $m$. A negative putative capacity can only belong to an impossible branch and is replaced by zero.

Each fiber of $G$ on the sphere has distance at least $d$. A constant-weight family of weight $w$ and length $N$ has at most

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

### Three short exclusions and the binary parity consequence

For each row below take

$$
 P(j)=p+t\phi_0(j)+\sum_{i=1}^4 w_i K_i(j)
       +\sum_{(i,c)} c\phi_i(j)K_i(j).
$$

On the dual side all ordinary terms here sum to zero since $i<d$. For GF(4) put $Z=P(0)$, and for binary put $Z=P(0)+P(n)$ since $B_n=1$. Each row has $P(j)\ge0$ on every remaining column. In a branch with projected sign $u$ at zero the contradiction is

$$
 Z> p q^h + t u A+\sum_{(i,c)} |c|\, U_{i,\operatorname{sign}(c)}. \tag{3}
$$

| Excluded | $p$ | $t$ | $(w_1,w_2,w_3,w_4)$ | $(i,c)$ | $Z$ |
|---|---:|---:|---|---|---:|
| $[125,111,6]_2$ | 3633 | −220 | (0,113,0,3) | none | 59,907,456 |
| same | 4645 | −223 | (0,168,0,4) | (2,−15), (3,1) | 81,012,736 |
| $[59,52,5]_4$ | 4777 | −372 | (116,121,4,2) | none | 79,129,600 |
| same | 2378 | −27 | (56,50,2,1) | (2,9) | 39,541,496 |
| $[119,111,5]_4$ | 10135 | 526 | (118,108,2,1) | none | 664,864,256 |
| same | 9882 | 275 | (118,120,2,1) | (2,12) | 666,380,288 |

For binary the possible dual ranks are $1,3,\ldots,13$. The first row suffices except for negative sign and ranks $1,3,5,7$. Use the second there with $J(125,2)=1$, $J(125,3)=41$. For length 59 the second row is needed only at rank one. At length 119 it covers ranks zero, two and four. The minimum over branches of the better margin in (3) is respectively **159,104**, **101,376** and **118,272**.

All three pairs are checked by `compact()`. A binary $[124,111,5]$ would extend to the excluded length-125 parameters. The four matching generators give the claimed equalities.

The main `rank` records allow any number of rays and permit combining the two sides by covering a branch on either side. On the primal side the phase is $(-1)^j$ in GF(4) and $\Re(\mathrm i^j)$ in binary. Ordinary coefficients are nonpositive and there are no shifted terms. On the dual side an ordinary coefficient can have either sign at a verified primal zero.

Every rank and sign branch needs at least one strictly positive gap or the proved rank-one extension.


## Quinary residue bounds without a quadratic assumption

A quinary symbol 2 contributes 4 to a sum of squares and one to the Hamming weight. In fact the sum of squares counts $\pm1$ minus $\pm2$ modulo five. The weight is the **sum of fourth powers** modulo five. A rank classification of quadratic forms therefore fails to determine the desired histogram. The following test uses the integer line identity instead.

Take $E=C$ or $D$, with $M=5^{\dim E}$ and dimension at least two. For any nonempty set $S$ of weight residues occurring **among nonzero words**, choose a projective point of residue $b\in S$. The other points partition into $(M/5-1)/4$ groups of five on lines through that point, since every two distinct one-dimensional subspaces span a unique two-dimensional subspace.

The six weights on each line sum to a multiple of five by the residual identity. Thus the other residues $t_1,\ldots,t_5$ belong to $S$ and sum to $-b$ modulo five. If any $b$ has no possible tuple, this set is impossible.

For signed prices $p_0,\ldots,p_4$ write $p(j)=p_{j\bmod5}$. The price over all nonzero words is at least

$$
 L_S=\max_{b\in S}\left(4p_b+(M/5-1)
 \min_{\substack{t\in S^5\\\sum t_i\equiv-b\pmod 5}}\sum_i p_{t_i}\right).
$$

This counts the four multiples of each projective point. Put $Q(j)=\sum_i c_i K_i(j)$ with $c_i\ge0$ unless the corresponding transform is zero. Then the sum of $Q$ over nonzero words is at least $-Q(0)$. A contradiction follows if

$$
 Q(0)+(M-1)(p(j)+Q(j))<L_S
$$

at every allowed positive weight of residue in $S$. The verifier tests all 31 nonempty sets and every ordered tuple. These tests need no assertion that any particular residue occurs.

**Example beyond the located comparisons.** Exclude $[56,47,7]_5$ on the dual side, $M=5^9$. Use the first row below for sets other than $\{0,4\},\{0,2,4\},\{0,3,4\},\{0,2,3,4\}$, and the second for those four. Orders one through six have zero transform. For each feasible set, subtract the largest left side from $L_S$. The minimum gaps within the two groups are 4,722,769,756 and 3,127,155,336.

| $p$ | $(c_1,\ldots,c_6)$ |
|---|---|
| $(0,83831,167661,251492,-83831)$ | $(-114399,-47671,-5106,-1331,-100,-18)$ |
| $(0,240486,180364,120243,60121)$ | $(-51107,-14803,-1907,-406,-36,-5)$ |

Thus $k_5(56,7)\le46$, with a tabulated lower endpoint of 44. Puncturing gives $k_5(57,8)\le46$, which has a prior precedent. This is why the two rows have different tags. The main checker also validates all 16 [quinary line certificates](prior_art/five/qr.jsonl), including five with an alternative split proof selected in the claims.

## Construction checks

The [generator list](witnesses/core.json) contains `[q,n,k,true_minimum,rows]`. The digit strings are field elements, with 2 and 3 in GF(4) representing $X$ and $X+1$ modulo $X^2+X+1$. The checker eliminates over the stated field and tests for a $k$-column identity in the reduced matrix. Projection onto those coordinates distinguishes every one of the $q^k$ input messages.

It proves distinctness without storing $2^{110}$ or $4^{111}$ words.

The checker enumerates **all** coefficient tuples on the smaller side. In the high-rate case an orthogonal basis is obtained by putting an identity on the free positions and the negative transposed free block on the pivots. After enumeration of its span, the exact inverse MacWilliams transform gives the entire primal spectrum.

We check divisibility of the transform, integrality, nonnegativity, unit mass at zero, total size, scalar orbit divisibility, zero counts below the target and a positive count at the claimed distance. Packed binary and quaternary coordinates use exclusive-or. Quinary coordinate sums fit in one byte each before reduction, with a checked bound preventing carries.

The [independent construction script](witnesses/build.py) instead counts projective messages. Its [recipes and source receipts](witnesses/README.md) specify the shifts, shortenings, punctures and field conventions. The explicit matrices suffice offline.

### Reconstructing all six N1 lower bounds from this page

For each of the following three strings, form row $j$ by prepending $j$ zeros and padding at the right to length $n$, for $0\le j<k$. The nonzero leading entry proves full rank. Deleting the final position of the first matrix gives the fourth high-rate witness at length 124.

| $(q,n,k)$ | String |
|---|---|
| $(2,125,110)$ | `1100011111100011` |
| $(4,59,51)$ | `213133111` |
| $(4,119,110)$ | `3030130101` |

The remaining matrices are written one row per line. The first is the punctured Kohnert construction for $[81,5,58]_4$.

```text
100032220033132001210202312232231221301202130220210300312121301221200310323103010
010033013320331023301010111002032120122102322210323232120130220333210100010212111
001011111001111001111000011011111001111001111011111011111001111011111001111111111
000121323231231023220330330333030131312221223220320011201010131010121033033222010
000000000000000112221321321223332000000332331122223331111131121231111122133122332
```

The second gives $[59,5,44]_5$.

```text
10004021210420001220344331240203123101133024121042114424044
01002003323321334420044443001013433332212314213244324344114
00101010310100214103341302234231344420213212331020430441303
00013031024424324043300312410243132113040314433200342021301
00000124314312443124124312431212431312430000024312243123124
```

For a direct finite check of the small matrices, run through the $q^5-1$ nonzero input vectors, multiply by the matrix, and count nonzero entries. For the large matrices the nullspace is especially simple. Start with any $n-k$ symbols. For each row in order solve its orthogonality equation for the last position of its shifted string, whose coefficient is one.

At length 124 use the length-125 recurrence and keep exactly the solutions ending in zero, then delete that zero. Tally the resulting dual weights and apply the transform above. The first positive coefficients are those in the exact-values table. The standalone checker uses elimination for all matrices.

## Why the fields separate

**Why does an exact LP optimum leave room for improvement?** Averaging to the weight distribution retains a two-point statistic. Nonnegativity of its transform allows fractional mass, unrestricted residue totals and no specified structure inside a weight class. Each nonzero scalar orbit contributes $q-1$ copies, on both sides of the transform.

Orbits also give the projective counting units for the pencil and residue constraints. In binary the orbit condition is vacuous. The sign constraints supply information even there.

**Why is the residue operator different?** For a symbol $x$, the nonzero indicator is $x^{q-1}$ in the field. The lowest useful phase is determined by what survives after polarization.

| Field | Weight statistic | Information retained |
|---|---|---|
| GF(2) | Linear parity, then $\mathrm{wt}/2\bmod2$ on the even code | Alternating rank, possible zero bias on the radical, and two rotated axes on the dual |
| GF(3) | $\sum x_i^2\bmod3$ | Quadratic rank and diagonal units 1 or 2, as in the ternary study |
| GF(4) | $\sum x_i\bar x_i\bmod2$ | Hermitian rank alone determines the parity counts |
| GF(5) | $\sum x_i^4\bmod5$ | Projective lines impose a zero residue sum, even with no quadratic histogram |

For the ternary comparison, a nonzero symmetric form has a vector of nonzero norm by polarization in odd characteristic. Splitting it off successively gives diagonal units. Adding one unit $a$ updates a histogram by $R'_j=R_j+2R_{j-a}$ because the two nonzero inputs square to one. A radical coordinate multiplies counts by three. This simple recursion explains the earlier mechanism and its limitation at five.

**Why shift the moment?** A rank fixes the zero-frequency bias. Summing the same character against every vector of one weight turns the bias into a Krawtchouk moment. The radical restricts the number of contributing indices. Their signs and the distances within single fibers then limit the allowable positive contribution.

In binary the odd-order projection would be lost if one kept only the even-order axis. At length 125 the signed orders two and three close the low-rank branches missed by the first polynomial.

**Why also condition on a word?** Removing a forbidden weight deletes a column of the LP. A feasible residual can still impose constraints. All $q$ representatives in a line share one off-support weight and their inside deficits must add to the center weight. At lengths 81 over GF(4) and 59 over GF(5) the split cubic uses precisely this extra information.

The quaternary proof even removes a weight of the residual before maximizing over the line.

**Where does this stop?** A good average over lines does not realize a single compatible incidence geometry. The constraints test necessary conditions, without a classification of possible caps, Baer subgeometries or higher-order intersections. Divisibility of $d$ alone cannot authorize a spectrum restriction. Direct sums of repetition codes of lengths $m$ and $m+1$ witness this.

The [small-code audit](audit/SMALL.md) proves the binary row-intersection test for higher divisibility, discusses quaternary expansion and gives quinary projection congruences. We did not assume universal double or triple evenness. No upper bound in the portfolio needs an external classification theorem.


## Certificates, checks and limits

A certificate file `certificates/gfQ.jsonl.gz` is an ordered list of `[n,k,d,proof]` in field $Q$. The verifier builds the proof graph from the mathematics of the rules. It checks every node once, demands every non-elementary child earlier in that file, then checks reachability and acyclicity from the claimed roots. The three graphs contain 42 binary, 523 quaternary and 2,048 quinary nodes.

They include 2,419 exact primal–dual pairs and 33 one-sided ordinary or restricted rays. The separate quinary residue file is checked too.

| Record | Fields after the type |
|---|---|
| `lp` | residual zero list, `[numerator,denominator,primal,scale,dual]` |
| `ray` | residual zeros, side, constant, sparse coefficients, value at zero |
| `rank` | residual zeros, list of `[side,p,t,coefficients,shifts,Z]`, extension flag |
| `line5` | side, list of `[prices,coefficients]` |
| `pencil` | residual zeros, list of `[center,off_support_zeros,split_terms]`, next distance |
| `mix` | residual zeros, off-support zeros, list of `[split_terms,phase_multiplier,maximum]` |
| `raise` | the forbidden minimum weight |

Side `A` denotes the code and `B` its ordinary dual. Sparse coefficients use positive decimal order keys. Shift entries are `[order,sign,positive_multiplier]`, split entries `[inside_order,outside_order,positive_multiplier]`. The mixed maximum is the left side of (1) including the phase in $P$ before subtracting its known aggregate.

The checker computes the Krawtchouk matrix by dividing successive generating polynomials as formal power series. The search uses a three-term recurrence in the degree. For split tests the search enumerates sorted tuples and the verifier reconstructs maxima by dynamic programming. No solver, search module, auxiliary script or internet access is used in the main verifier.

**Search coverage.** The first pass tried all 14,231 open cells. HiGHS proposed active sets on a scaled primal or dual system and FLINT solved the candidate bases exactly. The first lift returned matching pairs on 2,523 binary parity-normalized, 5,028 quaternary and 5,273 quinary rows. The remaining 1,407 had no such first-pass pair.

Subsequent searches included one-sided reconstruction, shortened supports, targeted residue and split refinements, and implications between cells. We retain selected strict proofs and their dependencies. The initial sweep counts are search diagnostics.

No claim is made to have found the ordinary optimum for every cell, to have tried every refinement everywhere, or to have saturated this proof system. Four one-sided GF(5) proposals had a coefficient of the wrong sign after numerical reconstruction. The checker rejected them. The search now enforces that sign before recomputing a separating constant.

Other certified roots covered the affected cells.

**Checks.** The [exhaustive tests](audit/exhaustive.py) use every subspace through length four over GF(4) and GF(5) and length six over GF(2), including the zero spaces. They cover 5,065 spaces, strict and boundary residual examples, congruences, rank histograms and signed shifts. The [split tests](audit/split.py) check 11,530 admissible code and center pairs.

A further [quinary test](prior_art/five/small_lines.py) covers 39,066 projective point-line incidences. See [the audit log](verification/audit.txt). Small cases can disprove an identity. The proofs above justify use at general length.

**R4.** All three invocations below produced byte-identical [output](verification/r4.txt) with SHA-256 `7f5477ade62b2c9d4b2f655cca5c46852e6fe1ee84687c618db28981af65737a`.

All 20 mutations were rejected for their expected reasons, including negative and perturbed coefficients, changed field, forged residual zeros, equality at the residual boundary, cyclic and forward dependencies, missing rank branches, invalid shift order, damaged split cuts, missing quinary masks, false witness rank or distance, a lost parity step, an overstated bound and malformed numeric inputs.

## Reproduction

Run from the root of this directory. The first three commands require only the Python standard library. The fourth checks the [file manifest](SHA256SUMS).

```sh
python3 -I -B verify_gfq_duals.py
python3 -I -O -B verify_gfq_duals.py
python3 -I -B -W error verify_gfq_duals.py
sha256sum -c SHA256SUMS
```

[verification/check.sh](verification/check.sh) runs all modes, compares them to the recorded output, replays the independent audits, reconstructs the generators, checks the prior tables and verifies hashes. [Search instructions](search/README.md) cover optional discovery and new captures. [README.md](README.md) lists the submission contents. No result has been submitted to a table or published by this run.

