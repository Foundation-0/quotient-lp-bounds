# Exact upper bounds over GF(2), GF(7), GF(8) and GF(9)

**10,637 strict dimension reductions against Grassl, removing 28,045 dimension steps.** Explicit matrices close 97 intervals. Ten of those equalities improve on every numerical ceiling located in the audit. The two binary equalities are
$$
\boxed{k_2(178,5)=k_2(179,6)=163}.
$$

They imply that a Sidon set in $\mathbb F_2^{14}$ has at most **178** elements. A different argument over GF(9) bounds a four-general set in $\mathrm{PG}(5,9)$ by **127** points.

[All reductions](certificates/claims.csv) · [All open cells](certificates/coverage.csv) · [97 equalities](certificates/equalities.csv) · [Generator matrices](witnesses/core.json) · [Prior-art audit](prior_art/FINDINGS.md) · [Independent verifier](verify_grand_slam_duals.py) · [Staging](STAGING.md)

## Executive scorecard

Here $k_q(n,d)$ is the maximum dimension of a linear code of length $n$ over $\mathbb F_q$ with Hamming minimum distance **at least** $d$. Zero columns are allowed. An exclusion of dimension $k$ excludes every larger dimension by taking subspaces. Each row of the scorecard counts distinct $(q,n,d)$, including parity and shortening consequences. Steps sum the old upper endpoint minus the proved upper endpoint.

| Field | Lengths | Pairs | Open | Strict | Steps | N0 | N1 | Exact | N1 exact |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| GF(2) | 129–256 | 24,640 | 11,307 | 5,362 | 21,922 | 2,129 | 3,233 | 8 | 2 |
| GF(7) | 1–100 | 5,050 | 3,627 | 492 | 492 | 484 | 8 | 15 | 3 |
| GF(8) | 1–130 | 8,515 | 6,501 | 2,430 | 2,982 | 2,414 | 16 | 28 | 4 |
| GF(9) | 1–130 | 8,515 | 6,650 | 2,353 | 2,649 | 2,349 | 4 | 46 | 1 |
| **Total** | | **46,720** | **28,085** | **10,637** | **28,045** | **7,376** | **3,261** | **97** | **10** |

**N0** means an earlier bound at least as strong was located. **N1** means the proved ceiling is strictly smaller than the best recorded comparison. Priority is provisional. Of the 3,261 N1 rows, **3,122 come from the classical LP** on binary even codes and **139 beat that first LP or its nonbinary counterpart**.

This distinction matters when assessing originality. The N1 rows draw on 1,653 distinct proof roots and remove 4,569 steps from the comparison ceilings. Earlier literature supplies none of the exclusion premises.

The [Grassl index](https://www.codetables.de/BKLC/index.html) gives maximum lengths 256, 243, 256, 130, 100, 130, 130 in field order 2, 3, 4, 5, 7, 8, 9. See the [index receipt](data/index.json) and [table receipts](data/receipts.jsonl). The four tables were fetched on 2026-12-29 between 18:38:19 and 18:38:41 UTC.

The two parses using link parameters and cell titles agreed on all 54,976 entries, including the auxiliary binary prefix. We saved the distance endpoints, byte counts, URLs, UTC times and SHA-256 digests of both responses and parsed tables. Rechecking a raw digest requires the same response bytes.

For each $1\le d\le n$, take the greatest $k$ with tabulated lower distance at least $d$ and repeat with the upper distance. Unequal results define an open cell. Only binary lengths 129 through 256 and fields 7, 8 and 9 enter this study's claims. An auxiliary binary length of 257 is possible by extending an odd-distance code of length 256. The 17,448 unchanged open cells have no reduction claimed here.

Another 10,540 tightened intervals still have a gap. The largest drop is 12 dimensions, reached 15 times. For example $k_2(256,76)$ has Grassl interval 49–95, comparison ceiling 84 and proved ceiling 83.

### Seven-field Grand Slam

The two earlier studies are [PR #33](https://github.com/Foundation-0/quotient-lp-bounds/pull/33) and [PR #35](https://github.com/Foundation-0/quotient-lp-bounds/pull/35). The sum preserves their historical snapshots and audit labels. It covers all seven fields. The earlier ternary rectangle and quaternary length limit leave parts of those two live tables outside the combined search.

| Field | Included domain | Source | Strict | Steps | N0 | N1 | Exact | N1 exact |
|---|---|---|---:|---:|---:|---:|---:|---:|
| GF(2) | 1–128 and 129–256 | 35, this study | 5,452 | 22,012 | 2,135 | 3,317 | 10 | 4 |
| GF(3) | $20\le n\le120$, $8\le d\le\min(n,70)$ | 33 | 485 | 538 | 385 | 100 | 5 | 4 |
| GF(4) | 1–130 | 35 | 551 | 615 | 502 | 49 | 9 | 3 |
| GF(5) | 1–130 | 35 | 2,462 | 3,350 | 2,438 | 24 | 3 | 1 |
| GF(7) | 1–100 | this study | 492 | 492 | 484 | 8 | 15 | 3 |
| GF(8) | 1–130 | this study | 2,430 | 2,982 | 2,414 | 16 | 28 | 4 |
| GF(9) | 1–130 | this study | 2,353 | 2,649 | 2,349 | 4 | 46 | 1 |
| **Combined** | | | **14,225** | **32,638** | **10,707** | **3,518** | **116** | **20** |

### Which argument proves each reduction?

Each row is credited once, by its selected proof root. There are 7,920 direct uses, 2,698 parity extensions and 19 other implications. The [search notes](search/README.md) describe the search limits. Every open cell has a matched exact rational primal and dual for the ordinary LP after any binary normalization. The more expensive optimizations were targeted.

An unsuccessful search for a separating inequality gives no existence result.

| Selected method | GF(2) | GF(7) | GF(8) | GF(9) | N0 | N1 |
|---|---:|---:|---:|---:|---:|---:|
| Ordinary LP | 5,245 | 461 | 2,406 | 2,315 | 7,305 | 3,122 |
| LP with proved residual zeros | 0 | 14 | 8 | 16 | 38 | 0 |
| Rank and weight residues | 41 | 0 | 0 | 0 | 4 | 37 |
| Rank and shifted Krawtchouk moments | 76 | 0 | 0 | 0 | 2 | 74 |
| Split at a primal minimum | 0 | 9 | 16 | 10 | 9 | 26 |
| Split at every possible dual minimum | 0 | 0 | 0 | 2 | 0 | 2 |
| Projective cap | 0 | 8 | 0 | 0 | 8 | 0 |
| Plane incidence and affine blocking | 0 | 0 | 0 | 8 | 8 | 0 |
| Baer subplanes and plane enumeration | 0 | 0 | 0 | 2 | 2 | 0 |

The ordinary LP alone improves 10,452 Grassl cells. In 25 of these a stronger argument wins the row. Nine additional [projective-line residue proofs](certificates/residues.jsonl) duplicate reductions already found by the split argument. They add no rows.

At each of binary distances 5 and 6, 112 intervals were open and one closed. At each of distances 7 and 8, 128 were open and five improved, all N1. At each of 9 and 10, 128 were open and four improved, three N1. All 20 of these reductions use shifted moments. At the other end, exact dimension 12 is witnessed at $(234,111),(235,111),(235,112),(236,112),(251,119),(252,120)$, all N0.

## The ten N1 equalities

$A_d$ counts words at the true minimum of the supplied generator. The lower constructions use the [documented Grassl ingredients and explicit recipes](witnesses/README.md). The novelty classification concerns upper bounds.

| $q$ | $n$ | $d$ | Old interval | Proved $k_q(n,d)$ | $A_d$ |
|---:|---:|---:|---:|---:|---:|
| 2 | 178 | 5 | 163–164 | **163** | 44,374 |
| 2 | 179 | 6 | 163–164 | **163** | 1,323,966 |
| 7 | 66 | 54 | 4–5 | **4** | 684 |
| 7 | 73 | 60 | 4–5 | **4** | 456 |
| 7 | 80 | 66 | 4–5 | **4** | 768 |
| 8 | 74 | 62 | 4–5 | **4** | 1,519 |
| 8 | 82 | 69 | 4–5 | **4** | 819 |
| 8 | 122 | 104 | 4–5 | **4** | 1,225 |
| 8 | 130 | 111 | 4–5 | **4** | 3,136 |
| 9 | 91 | 78 | 4–5 | **4** | 192 |

### A common identity

Write $K_i(x;N)=[z^i](1+(q-1)z)^{N-x}(1-z)^x$. For a nontrivial additive character $\chi$ of the field, summing $\chi(u\cdot c)$ over $c\in C$ gives $|C|$ on $C^\perp$ and zero elsewhere. A nonzero field-linear functional is onto, and translation by a vector with character different from one forces the latter sum to vanish. One can exponentiate a nonzero prime-field coordinate to obtain $\chi$.

Sum next over words $u$ of weight $i$. A single position gives $q-1$ at a zero symbol and $-1$ at a nonzero symbol when summing over nonzero multipliers. Thus $\sum_{c\in C}K_i(\mathrm{wt}(c);n)$ equals $|C|$ times the number of dual words of weight $i$. Splitting positions into two blocks gives the product identity by the same argument.

### Two short polynomials for the binary exclusion

Appending parity to a putative $[178,164,5]_2$ gives an even $[179,164,6]_2$. Any code at the latter parameters may first be punctured once and then extended by parity. Dimension is preserved because no word has weight one. It therefore suffices to exclude an even code $C$ at length 179.

The dual $D$ has dimension 15 and contains the all-ones word $\mathbf1$. Let $B_j$ be its weight counts and $r$ the rank of its restricted dot product. The radical $R=C\cap D$ is common to both forms. The form on $C$ is alternating, so has even rank by splitting off paired vectors of product one, two at a time. Thus $r=15-\dim R$ is odd, between 1 and 15. Write $K_i=K_i(j;179)$ in the following polynomials.

The sums of $K_2,K_4$ over $D$ are zero by the common identity.

For $i$ even let $\phi_i(j)$ cycle through $(-1,1,1,-1)$ starting at $j=0$. For $i$ odd use $(-1,-1,1,1)$. Set $S=\sum B_j\phi_0(j)$, $M_i=\sum B_j\phi_i(j)K_i(j;179)$, and
$$
 A=2^{15-\lfloor r/2\rfloor},\qquad m_\pm=(2^{r-1}\mp32768/A)/2 .
$$
We need $|S|\le A$, $M_1,M_2\le A m_+$ and $-M_3\le59A m_-$.

To prove these bounds write $F(e)=\sum_{y\in D}\mathrm i^{\mathrm{wt}(y)}(-1)^{e\cdot y}$ for each of the $2^{15}$ characters indexed by $e\bmod C$. In $|F|^2$ group by word difference $v$. The phase of $y+v$ divided by the phases of $y$ and $v$ is $(-1)^{y\cdot v}$ by counting common ones. Summation over $y$ leaves
$$
 |F(e)|^2=2^{15}\sum_{v\in R}\mathrm i^{\mathrm{wt}(v)}(-1)^{e\cdot v}.
$$

On $R$ the phase is a character. Exactly $2^r$ characters extend its inverse, by extending a basis. They give magnitude $2^{15-r/2}$ and all others give zero. Since $\mathbf1$ has odd weight, it is outside $R$, so half the contributing characters have each parity of $e$.

Translation by $\mathbf1$ gives $F(e)=(-1)^{\mathrm{wt}(e)}\mathrm i^{179}\overline{F(e)}$. For $z=-1+\mathrm i$, project by taking the real part after multiplying by $\overline{\mathrm i^{i\bmod 2}z}$. This sends a phase at weight $j$ to $\phi_i(j)$ and sends contributing $F$ of matching parity to $\pm A$, the opposite parity to zero.

The sum of $F$ over all characters is $32768$ by orthogonality, so the projected sum is $-32768$ on each axis. This gives exactly $m_\pm$ signs of each kind. The zero shift gives $S$. Summing the projections over all $e$ of weight $i$ gives $M_i$ by the one-position identity. Vectors with the same character differ by a codeword. For weights one and two each fiber has size at most one.

For weight three their supports must be disjoint, giving at most $\lfloor179/3\rfloor=59$. This proves the needed bounds.

Use the following two functions of $j$.
$$
\begin{aligned}
 P_1 &=2579-104\phi_0+63K_2+K_4,\\
 P_2 &=7424-22\phi_0+160K_2+3K_4
       +6\phi_1K_1+15\phi_0K_2-\phi_1K_3.
\end{aligned}
$$

Each has minimum zero on $1\le j\le178$. The sums of its two endpoint values are respectively 84,726,424 and 254,653,848. One can check all 180 columns by starting at $K_0=1,K_1=179-2j$ and using $(i+1)K_{i+1}=(179-2j)K_i-(180-i)K_{i-1}$ for $i=1,2,3$, obtained by differentiating the generating polynomial. Since $B_0=B_{179}=1$, these endpoint sums are lower bounds for the totals over $D$.

* For $r\ge9$, the $P_1$ total is at most $2579\cdot32768+104\cdot2048=84,721,664$, short by 4,760.
* For $r=1,3,5,7$, the $P_2$ total is at most $7424\cdot32768+A(22+21m_++59m_-)$. In order the bounds are 245,923,840, 246,874,112, 249,315,328 and 254,468,096. Each is strictly too small.

This proves both upper bounds. For the lower bound take $G=[I_{163}\mid T]$ from the appendix. The empty sum, singles and unordered pair sums of the columns of $[T^\mathsf{T}\mid I_{15}]$ give 15,932 distinct binary vectors. Any dependence of size at most four would identify two of these sums. Columns 1, 2, 3, 150 and 164 sum to zero, using one-based indices. Hence the rank-163 code has minimum five.

Extending it by parity gives minimum six.

**Sidon consequence.** Suppose 179 points in $\mathbb F_2^{14}$ have distinct pair sums for unordered pairs of distinct points. Translate to include zero. A dependence among at most four remaining points would give a zero point, a repetition, a triple summing to zero or two equal pair sums. A triple would also give equal pair sums using the origin.

The 178 nonzero columns would have kernel of dimension at least 164 and distance at least five, impossible. The ceiling 178 improves on the 179 in [Czerwinski and Pott, Table 2](https://arxiv.org/pdf/2411.12911#page=14). Attainment at 178 is open in this study.

### Eight cubic proofs of dimension four

Suppose a dimension-five code has minimum $e\ge d$. Set $e-d$ positions of one such word to zero throughout the code. The operation is injective because every nonzero word retains weight at least $d$. Now there is a word $v$ of weight $d$. Split into its support and the other $n-d$ places. In a coset modulo $\langle v\rangle$ other than the zero coset, all $q$ words have the same outside weight $t$.

At each inside coordinate exactly one choice of multiple gives a zero. Thus their inside weights have the form $d-b_a$ with $\sum_a b_a=d$ and $0\le b_a\le t$ by minimum distance.

Let $P(x,t)$ combine $K_i(x;d)K_j(t;n-d)$ with the six coefficients in each row, in order $(0,1),(0,2),(0,3),(2,0),(2,1),(3,0)$. The common identity makes the total over the code nonnegative. The zero coset gives $C_0=P(0,0)+(q-1)P(d,0)$. Bound every other coset by the greatest $V_t$, where $t$ runs from $\lceil d/q\rceil$ through $n-d$ in the printed order.

For a fixed $t$, begin with $F_0(0)=0$ and other entries unavailable. Compute
$$
 F_j(s)=\max_{0\le b\le\min(t,s)}\{F_{j-1}(s-b)+P(d-b,t)\},\qquad V_t=F_q(d).
$$
Omit unavailable terms. Choosing the last deficit proves this recurrence by induction. Every last column below is negative, contradicting nonnegativity.

| $q$ | $n$ | $d$ | Coefficients | $C_0$ | $V_t$ | $C_0+(q^4-1)\max_t V_t$ |
|---:|---:|---:|---|---:|---|---:|
| 7 | 66 | 54 | 199,17,1,17,1,1 | 11273598 | -4830,-4977,-4732,-4732,-4732 | -83202 |
| 7 | 80 | 66 | 273,21,1,21,1,1 | 20261514 | -8561,-8512,-8512,-8904,-8463 | -49686 |
| 7 | 73 | 60 | 220,18,1,17,1,1 | 15154860 | -6426,-6475,-6573,-6328,-6328 | -32340 |
| 8 | 122 | 104 | 1431,44,1,83,3,4 | 389338768 | -99632,-97776,-95472,-95088,-95280,-95472 | -46592 |
| 8 | 82 | 69 | 236,15,1,16,1,1 | 33076848 | -11664,-8592,-8080,-8592,-8080 | -10752 |
| 8 | 74 | 62 | 5131,299,19,399,21,28 | 607517288 | -149912,-148696,-148376,-148376,-148568 | -82432 |
| 8 | 130 | 111 | 1656,53,1,92,3,4 | 473956056 | -116648,-117864,-116008,-116456,-115880,-115816 | -310464 |
| 9 | 91 | 78 | 584,39,2,35,2,2 | 134159688 | -22968,-20457,-26208,-20538,-20457 | -38232 |

For each generator in the appendix run through all $q^4$ messages $a$. Count the nonzero coordinates of $aG$ by field addition and multiplication. In each case there is one message of weight zero, none between 1 and $d-1$ and exactly the displayed $A_d$ messages of weight $d$.

Thus the kernel is trivial, rank is four and the exclusions are tight. [The compact proof check](audit/split_examples.py) recomputes every table entry from the [coefficient tables](audit/SPLIT.md).

### Four-general sets in projective five-space over GF(9)

Choose homogeneous columns for 128 points with every four independent. The kernel has dimension at least 122 and distance at least five. Take a 122-dimensional subcode and split **its dual** of dimension six at a true shortest word of weight $w$. Averaging weights over the $9^6-1$ nonzero dual words gives $w\le113$ since each column contributes at most $8\cdot9^5$.

Projecting outside the support has kernel the span of the chosen word by the deficit argument, now with $d=w$. The orthogonal space of that projection embeds by padding with zeros into the primal code and has distance at least five. Its disjoint balls of radius two require
$$
1+8(128-w)+64\binom{128-w}{2}\le 9^5 ,
$$

giving $w\ge85$. On all 29 branches the sums of split products of positive total degree below five are **zero**, so either coefficient sign is permitted. Use the preceding recurrence with $d=w$, $n=128$ and $9^5-1$ nonzero cosets. The [eleven explicit coefficient rows and their negative maxima](audit/SPLIT.md) give a negative upper bound in every branch, contradicting zero.

Hence $k_9(128,5)\le121$ and by puncturing $k_9(129,6)\le121$. The lower endpoints are 120 and 119. These are upper bounds only. Four-general sets therefore have size at most 127.

For comparison, [Pavese, Proposition 3.1](https://arxiv.org/pdf/2305.13838#page=4) gives $s+8\binom{s}{2}\le66430$, permitting 129, and the [Grassl dimension-122 entry](https://www.codetables.de/BKLC/BKLC.php?q=9&n=128&k=122) permits distance five at length 128.

## Why-Peel

### Which information survives passage to weights?

The ordinary transform sees only the alphabet size and the weight distribution. Two distributions with equal weight counts have the same ordinary moment constraints, whatever multiplication table produced them. Fixing a word restores some structure. On a line of $q+1$ projective words, every position contributes either zero or exactly $q$ nonzeros.

Thus the sum of the weights is zero modulo **$q$**, including for extension fields. The split calculation remembers the outside weight and the whole list of inside deficits. It can separate codes even when the ordinary LP is feasible. The [rank and residue proofs](audit/PROOFS.md) and [split derivation](audit/SPLIT.md) give the details for the two sides of the code.

### Why do the fields differ?

| Field | Algebra visible in a weight | Consequence for the searches |
|---|---|---|
| GF(2) | Parity is linear. On an even subcode the half-weight sign polarizes to the dot product. | The radical controls the magnitude and support of the signed transform. A distance constraint limits the number of low-weight shifts with each sign. This yields 74 N1 rows using shifts and 37 more using rank and residues in the extended range. |
| GF(3) | $x^2$ is the nonzero indicator. Weight modulo three is a quadratic form. | The ternary study used its value counts and shifted moments, including zero and nonzero rank cases. |
| GF(5), GF(7) | The indicator is $x^{p-1}$ with degree four or six. A dot-product rank alone does not determine the weight residue. | Projective lines still impose the integer sum constraint. The earlier quaternary and quinary study had 11 quinary N1 rows from line residues. At seven all eight N1 rows use splits, with three alternative line residue proofs. |
| GF(4) | $x^3=x\bar x$ is both the nonzero indicator and a Hermitian norm into GF(2). | Diagonalizing the Hermitian form yields a signed sum determined by its rank, which supports the earlier quaternary shifts. |
| GF(8) | Three binary trace coordinates give the indicator $1-\prod_{j=1}^3(1-x_j)$ of degree three. | Weight parity has a cubic degree bound. Its represented classes have a support bound, with no automatic quadratic sign formula. All 16 N1 reductions use the line split. |
| GF(9) | The norm $x^4$ takes both nonzero values of GF(3). Its **square** is the indicator. | The weight residue has degree at most four over GF(3). Hermitian rank alone loses the signs of individual norms. Subplanes constrain actual placements of columns, while the four N1 rows arise from two primal and two dual split conclusions. |

For $q=p^m$ in $\{8,9\}$, the indicator of a specified weight residue has degree at most $m(p-1)^2$ in the $mh$ prime-field message coordinates of a dimension-$h$ code. If represented it occurs at least $q^{\max(0,h-p+1)}$ times including zero when appropriate. The [support proof](audit/PROOFS.md#additional-nonbinary-moment-cuts) uses polynomial reduction and the one-variable root count.

We also used products of two Krawtchouk moments to count pairs of errors sharing a syndrome and bounded their fibers by the Johnson recurrence and an average-distance bound. Neither refinement contributed a distinct selected nonbinary N1 row. In particular there is no numerical basis here for attributing the octary successes to a Hermitian rank rule.

### Where the subplane calculation is stronger

There is a concrete separation at $[21,3,18]_9$. In the uncut single-minimum-word split relaxation the following formal counts are feasible.

| Inside weight | Outside weight | Count |
|---:|---:|---:|
| 0 | 0 | 1 |
| 18 | 0 | 8 |
| 16 | 2 | 216 |
| 15 | 3 | 336 |
| 18 | 3 | 168 |

Take 24 cosets with nine inside weights 16 and 56 with six inside weights 15 and three 18. Both types satisfy the deficit sum. The outside projection is consistent with a $[3,2,2]_9$ single-parity-check code. All $19\cdot4=76$ product transforms divided by 729 are nonnegative integers, divisible by eight except for the constant count one. The verifier checks each.

Consequently this single-center relaxation with all split signs cannot give a contradiction.

In the projective plane, however, all lines must contain zero or three selected points. Choose a trisecant at infinity, so three affine directions have exactly two points per line. A Baer subplane has 13 lines, covering each subplane point four times and each other point once. With $s$ selected subplane points the total on these lines is $21+3s\le39$.

Whenever the three points at infinity belong to the subplane, its affine square contains at most three more. [The normalized enumeration](audit/BAER.md) uses this bound and finds no completion. At length 20 the bisecant counts force an extension to 21, closing both intervals at dimension two.

The square bound reduces the tree from 95,556 to 74,751 visited states. Full plane enumeration also succeeds with the square bound disabled. This is a strict gain of the geometric test over the specified split relaxation, plus a speedup from Baer incidences. Both rows are N0. We found no new equality needing the subplane inequality alone.

The [three other plane exclusions](witnesses/PLANE.md) use incidence counts and a polynomial argument for affine blockers.

## Evidence and replay

### Prior art and claim interpretation

The [numerical comparison](prior_art/bounds.csv) includes every open cell. The [audit](prior_art/FINDINGS.md) explains the source ranges and the conversion between length, distance, dimension and projective bounds. It includes Grassl, Brouwer, MinT, Sambale's web and supplementary tables, VerifyHash, Feulner, Maruta, Ball, Edel, the finite Levenshtein formula and binary Sidon results.

It closes the combined bounds under elementary implications. It also records the author searches including Kurz, Landjev, Rousseva, Bouyukliev, Kiermaier and Wassermann, and the 2020–2026 preprint searches. [Query receipts](prior_art/queries.jsonl) cover all final excluded triples in 41 grouped requests and record a positive control. The control missed an existing result.

Indexing gaps, different parameterizations, unpublished computations and untested deductions from general theorems can change N1 tags. Mathematical verification and publication priority are separate questions.

### Proof graph and witnesses

* Each of the 7,958 distinct selected roots excludes a triple $[n,k,d]_q$. Seven auxiliary nodes bring the graph to 7,965 nodes, with 7,868 exact LP pairs, 57 binary rank proofs, 34 primal split proofs, one dual split, one cap, three plane and one Baer proof.

* A residual zero at weight $w$ requires $(q-1)w<qd$ and an exclusion at $[n-w,k-1,d-\lfloor(q-1)w/q\rfloor]_q$. Every dependency must be elementary or earlier in the same field file. A second traversal rejects cycles and unreachable nodes.

* For a root $(a,k,b)$ and normalized target $(N,D)$ with $D\ge b$, puncture up to $D-b$ excess positions, shorten remaining excess positions and pad with zeros if needed. This gives $k_q(N,D)\le k-1+\max(0,N-a-(D-b))$. Puncturing fewer than $D$ places is injective. Shortening costs at most one dimension per position. Binary odd targets first gain one position and one unit of distance by parity.

* [Every generator](witnesses/core.json) is row reduced in its field. The verifier enumerates all messages for 77 low-rate witnesses. For 20 high-rate witnesses it derives a parity check from the reduced generator and tests scaled columns.

* Distinct nonzero singles exclude dependencies of sizes one and two. No pair may equal zero or a single. Pair collisions prove distance four, while uniqueness excludes four. A scaled triple meeting a pair proves distance five after smaller weights have been excluded.

* For distance six all triples must avoid pairs and two distinct triples must collide. Normalizing the first triple coefficient to one preserves the test for a five-term dependence since pairs allow every nonzero scaling. A separate [reconstruction](witnesses/build.py) computes $A_d$ by enumerating projective messages on the smaller side and transforming back when needed.

* [Explicit small-code tests](verification/audit.txt) cover all 3,289 binary subspaces at lengths one through six and 128, 161 and 198 subspaces at lengths one through three over 7, 8 and 9 respectively. The tests include 2,276 binary boundary failures of the residual kernel condition and 981 zero phase sums.

* Additional checks cover split transforms, constant-weight fibers, trace coordinates, norm squares, caps, Baer incidences and plane blockers. The rule derivations and test programs are in [audit](audit/) and [witnesses](witnesses/).

### Independent verification

Run from this directory with Python 3.11 or newer, a POSIX shell, `cmp`, `mktemp` and `sha256sum`.

```sh
python3 -I -B verify_grand_slam_duals.py
sh verification/check.sh
```

The standalone kernel imports no search or witness-building code. It uses Python integers and `fractions.Fraction` for arithmetic, with explicit failures that remain enabled under optimization. It verifies the source pins, all selected and alternative proofs, labels, implications and witnesses.

It rejects all **27/27** adversarial mutations for their expected reasons. [The R4 transcript](verification/r4.txt) is byte-identical in all three modes `-I -B`, `-I -O -B` and `-I -B -W error`. Its SHA-256 is `d6ecf530ec51ff59cf5f5b324382985edfc557b9fee75bc5580a311770164b78`.

The fast check pins the open-cell inventory and verifies every retained exclusion. For the separate full LP check, [compact basis records](certificates/) recover the untrusted rational candidate vectors. [The exact sweep checker](audit/sweep.py) then rechecks both sides and the dimension floor at **every** open cell, including unchanged cells. The [recorded counts](verification/sweep.txt) matched on reconstruction.

See [search and replay](search/README.md) for the optional environment and scope of additional tests. All claims can be verified offline without this optional reconstruction.

## Appendix · Explicit matrices for the ten headline values

Read the 163 hexadecimal integers below as successive rows of $T$, each padded to 15 binary digits, most significant bit first. Use $[I_{163}\mid T]$ at length 178 and append parity at length 179.

```text
1f0d 150e 0d5e 0cdb 012f 1fdf 06b8 183c 00d8 0066 0a0a 1424 13cd 0776 0db3 1877
1e03 1946 0afc 0a59 0113 1cef 0ed6 0470 1ae6 025e 0852 1a61 1de8 17f3 3900 32ea
2ac4 3312 275f 3892 3348 3927 2652 347f 204a 2ce6 2545 3764 31c4 2ea9 304d 2eca
25ea 2265 3a33 30de 379e 3b9b 3df7 5efb 58e9 4ac2 4d27 5fd2 5457 522f 538e 4711
47c6 4097 5b6b 43fd 5db0 4ed8 5674 5aa3 483a 5009 4448 5a00 60a6 6caf 7247 7421
61fb 6614 7e3f 7841 6b89 6d13 6056 67ad 6d7a 7338 72c9 62b9 6808 7bca 7163 68bc
7685 76fd 7af2 71aa 684f 77e2 628f 7186 637f 7120 6e33 6f6b 7b64 70f6 76fa 6e18
6585 6329 6edb 69e6 6391 7b0b 7e0d 6c2a 664f 7f8e 734d 72d3 79ed 7eec 60ba 6be8
667c 7577 7fc0 672e 5d42 44c4 5643 57a6 4582 570f 4f93 4b7c 55f4 4da8 593e 4cfc
4762 46bb 4b23 5848 4137 475d 3bf6 307c 2425 3cd5 231d 25d7 309b 2e67 2f30 37c3
27a1 2dda 21bf
```

The remaining matrices use one digit per field symbol. Use arithmetic modulo seven at GF(7). For GF(8) take the three bits in increasing order as coefficients of $1,X,X^2$ modulo $X^3+X+1$. For GF(9) read $a+3b$ as $a+bu$ with $u^2=-1$ and $0\le a,b<3$.

**GF(7), length 66, minimum 54**

```text
100060202532430133662563332420122540143033516630434262004136356653
010006220253343013366256033242012254314303051663243426600413335665
001060524550064434521411535044523065404463114026351534364100112442
000106052455406443152141453504552306340446611402435153036410211244
```

**GF(7), length 73, minimum 60**

```text
1003143513411522116012540306444532305653151420226004634264366255661065230
0102666413104241545630332234422502431200621632610605111364603536232140440
0015614516554335520534651026664131042415456303300062163261223442250243120
1000240224403155524631365656054016235043036613551142602625446064325211551
```

**GF(7), length 80, minimum 66**

```text
10001424325231116244002503102013441163263216540026620330422315343635646550426106
01003630323446442502406332616233420451262255034066352253231462010014241005536214
00100363432344643250240633261623642045120225503436635225123146200001424140553621
00014241252311132440025631020130411632642165400366203302223153446356465304261065
```

**GF(8), length 74, minimum 62**

```text
01111111111111111111111111111111111111111111111111111111111111110000000000
00000000111111112222222233333333444444445555555566666666777777770111111110
01234567012345670123456701234567012345670123456701234567012345670012345671
01456723117733554747121257754664631463147326376225161625352442531014567230
```

**GF(8), length 82, minimum 69**

```text
1004466220423241302512677162026740741177004434234273113647730606031677311352351442
0107632540055226642164610424502403527453347652710130374517742521361605036002323767
0016723450401174662530542402037474321166330054225147572765375367113232670270714124
0000000001545243131545243137424166717424166717424166717363526757363526757363526752
```

**GF(8), length 122, minimum 104**

```text
11111111111111111111111111111111111111111111111111111111111111110111111111111111111111111111111111111111111111111111111111
00000000111111112222222233333333444444445555555566666666777777770000000001111111122222222333333334444444455555555666666667
01234567012345670123456701234567012345670123456701234567012345670012345670123456701234567012345670123456701234567012345670
01456723117733554747121257754664631463147326376225161625352442531014567231177335547471212577546646314631473263762251616253
```

**GF(8), length 130, minimum 111**

```text
0111111111111111111111111111111111111111111111111111111111111111011111111111111111111111111111111111111111111111111111111111111110
0000000011111111222222223333333344444444555555556666666677777777000000000111111112222222233333333444444445555555566666666777777770
0123456701234567012345670123456701234567012345670123456701234567001234567012345670123456701234567012345670123456701234567012345670
0145672311773355474712125775466463146314732637622516162535244253101456723117733554747121257754664631463147326376225161625352442531
```

**GF(9), length 91, minimum 78**

```text
1000317643830181604676887048424711227736734032665831435763243068323330413606621626702303824
0100722002033874363670356731285536530858756477428232425304752353376113308865217314100485711
0010664586363506735621477637604745738558141618176085716766532266044371256280800144010470764
0001682715106562072825580757378663388128170132245167148213710251311107612022362327001813783
```
