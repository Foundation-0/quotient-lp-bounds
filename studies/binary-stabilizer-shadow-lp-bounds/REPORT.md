# Exact binary stabilizer code bounds through length 256

**137 open cells now have matching upper and lower proofs.** Of these, 46 are candidates for previously unreported exact distances. Two examples are $d_Q(39,30)=3$ and $d_Q(58,44)=4$. At length 58 an explicit rational point satisfies the unsplit shadow LP, yet neither stabilizer parity branch is possible at distance five.

[All changes](certificates/claims.csv) · [Open cells](certificates/open.csv) · [Independent verifier](verify_quantum_codes.py) · [Prior-art audit](prior_art/FINDINGS.md) · [Construction log](construction/README.md) · [Staging](STAGING.md)

## Scorecard

The comparison is with [Markus Grassl’s complete qubit table](https://www.codetables.de/QECC/Tables_color.php?q=4&n0=1&n1=256&k0=0&k1=256), retrieved **2026-12-29 18:26:45 UTC**. Here $q=4$ in the URL selects binary physical systems. The [CSV](data/grassl.csv) contains 33,152 pairs with $1\le n\le256$ and $0\le k\le n$. The href and title parses agreed on every entry.

The 5,547,032-byte response had SHA-256 `26245491ba119789eb338424ade4e6b5a74dd46e12df7cec47dd79845de4b0b6`. The [receipt](data/receipt.json) pins both hashes. HTML is omitted. The offline checker pins the CSV, and a fresh download is needed to compare raw bytes again.

| Outcome | Total | N0 | N1 candidates |
|---|---:|---:|---:|
| Strict upper reductions | 1,430 | 1,363 | 67 |
| Strict constructive increases | 132 | 132 | 0 |
| Exact values closed by a better upper bound | 53 | 7 | 46 |
| Exact values closed by a better construction | 84 | 84 | 0 |
| **Distinct exact closures** | **137** | **91** | **46** |

Of 29,459 open intervals, 29,228 have positive logical dimension and 231 describe states. Both the general and pure screens ran on every open cell. The two [targeted LP passes](search/targets.csv) cover 768 distinct cells at thresholds 4 through 22. The second pass skips already solved triples. Two additional exclusions at (113,73) and (252,216) are subsumed by stronger published rays and counted only there.

The construction searches targeted a separate subset. There were 1,562 distinct changes, 3,456 units of upper reduction and 132 units of lower increase. **29,322 intervals remain open** in this portfolio. An unchanged cell carries no feasibility or optimality claim.

* The discovery search gave **74** strict upper reductions at positive dimension. These include five of [Kim’s results](https://doi.org/10.5281/zenodo.25678338) and two conservative N0 corollaries at lengths 84 and 86. The other 67 passed the recorded prior comparisons.

* The checker independently replays **399 published integer rays** from [Romain Kocupyr](https://doi.org/10.5281/zenodo.25249416) and their 1,355 strict consequences. They account for 3,366 units of upper reduction and no closures. One separate state polynomial recovers the known ceiling 34 at $(99,0)$, down from 50.

* The construction ledger contains 136 matrices, including four ties. Of the 132 strict improvements, 78 have length at most 100. These include both search hits and reproduced public data. Every one has a located precedent, including elementary propagation from earlier codes. There is **no N1 lower-bound claim**.

* All 137 exact values have locally checked proofs on both sides. The 84 endpoints reached from below have additional [general LP certificates](certificates/matches.json) for the existing ceilings. The other 53 have explicit attaining matrices as well as new upper proofs.

N0 includes published papers, public deposits, preprints and immediate consequences. N1 means a strict endpoint change beyond all matching results located in the [audit](prior_art/FINDINGS.md). **Priority is provisional.** The proof of a bound is independent of its priority classification. All upper statements concern additive binary stabilizers, including degenerate ones.

We make no extension to arbitrary nonadditive codes.

## All 46 candidate new exact values

| Length | Logical qubits | Pinned interval | Exact distance | Count |
|---|---|---|---:|---:|
| 39 | 30 | 3–4 | 3 | 1 |
| 69–81 | $n-10$ | 3–4 | 3 | 13 |
| 139–167 | $n-11$ | 3–4 | 3 | 29 |
| 58 | 44 | 4–5 | 4 | 1 |
| 168 | 151 | 4–5 | 4 | 1 |
| 118 | 100 | 5–6 | 5 | 1 |

The 21 further N1 candidates below each reduce the old ceiling by one. Lower endpoints remain strictly smaller.

| New ceiling | $(n,k)$ |
|---:|---|
| 5 | (57,41), (84,67), (117,99), (167,148), (169,150), (238,218), (239,219), (240,220) |
| 6 | (75,54), (121,98), (193,168) |
| 7 | (75,52), (153,127) |
| 8 | (157,126) |
| 9 | (158,125), (223,188) |
| 10 | (221,181) |
| 12 | (55,20) |
| 14 | (87,43) |
| 16 | (191,133) |
| 18 | (177,114) |

## Character identities and the parity correction

Write $r=n-k$, $M=2^r$ and identify a phase-free Pauli with a vector of $n$ pairs over $\mathbb F_2$. Its weight counts nonzero pairs. The symplectic form is $[u,v]=x_u\cdot z_v+z_u\cdot x_v$. A stabilizer is an isotropic binary subspace $C$ of dimension $r$. Write $A,B$ for the absolute weight counts of $C,C^\perp$. At $k>0$ distance at least $d$ means $B_j=A_j$ for $j<d$. This allows low stabilizers. Put

$$
 K_j(i)=[z^j]\,(1+3z)^{n-i}(1-z)^i,\qquad
 MB_j=\sum_i K_j(i)A_i,\qquad
 MS_j=\sum_i(-1)^i K_j(i)A_i.
$$

For fixed $u$, summing $(-1)^{[u,v]}$ over choices of a nonzero letter of $v$ gives 3 at a zero of $u$ and −1 elsewhere. Orthogonality of characters on $C$ gives the first transform. The single-site identity $\mathrm{wt}(u+v)\equiv\mathrm{wt}(u)+\mathrm{wt}(v)+[u,v]\pmod 2$ makes weight parity linear on $C$. The second sum counts the affine coset of solutions of $[u,v]=\mathrm{wt}(u)\bmod 2$ for all $u\in C$.

This proves integrality, nonnegativity and total mass $2^{n+k}$ for $S$, with the stated normalization. See [Rains](https://arxiv.org/abs/quant-ph/9611001).

**The suggested support restriction fails at every positive logical dimension.** Substituting $z=-1$ in the signed transform gives $\sum_j(-1)^{n+j} S_j=2^n$. Thus the mass of parity opposite to $n$ is $(2^{n+k}-2^n)/2$. The even five-qubit code already has $S=B=(1,0,0,30,15,18)$. Shor’s code has $A_2=B_2=S_2=9$. For the even branch $E$ the correct conclusion is $A_{\rm odd}=0$ and $S=B$.

For the mixed branch $M$ both parity classes have size $2^{r-1}$ and $S_0=0$. We use these names to avoid type conventions for non-self-dual codes.

For $k=0$ the table instead uses the minimum nonzero stabilizer weight. Now $C=C^\perp$ and only shadow weights congruent to $n$ are possible. Every set of fewer than $d$ coordinates projects $C$ and its shadow uniformly, since a failed projection would give a nonzero orthogonal word there.

Consequently expectations of weight polynomials of degree below $d$ agree with $X\sim\mathrm{Bin}(n,3/4)$ by expansion in binomial moments. At $n=99$ the degree-34 polynomial $\prod_{j=0}^{33}(99-2j-X)$ is nonnegative on the shadow support. Its binomial expectation is strictly negative, checked by integer summation after multiplication by $4^{99}$.

This excludes $d\ge35$ and matches [CertBounds](prior_art/certbounds.csv).

## Two compact proofs

### A cubic proof for 39 physical qubits

Suppose $[[39,30,d\ge4]]$ exists. Set $f(i)=(39-i)(28-i)(29-i)$. On the integer grid $f\ge0$, and

$$512 f=34320K_0+1488K_1+624K_2+48K_3.$$

Summing with $A_i$ and moving the three low terms to the left leaves budget $34320-f(0)=2652$. The respective costs per word of weight 1, 2 or 3 are 27240, 25350 and 23352. Each exceeds the budget, so the code is pure. Distinct shadow words differ by a nonzero normalizer word of weight at least four. Hence $S_1\le1$ and $S_1=1$ implies $S_2=0$.

For each row let $P(i)=\sum_{j=0}^3 c_jK_j(i)+(-1)^i\sum_{j=0}^2 y_j K_j(i)$. Direct evaluation gives $P(0)=512b$ and $P(i)\ge0$ at every $1\le i\le39$.

| $c$ | $y$ | $b$ |
|---|---|---:|
| (655,43,13,1) | (−60,12,0) | 665 |
| (1887,89,37,3) | (−102,76,2) | 1995 |

Summing the first row gives $655-60S_0+12S_1\ge665$, forcing $S_1=1$. The second requires $1887-102S_0+76S_1+2S_2\ge1995$, whereas the left side is at most 1963. The checker repeats all signs in `short_proof()`. The [projective construction](fixtures/attainment.json) gives the reverse bound.

### A strict separation at 58 physical qubits

Take $r=14,d=5$. The following numerator vector divided by 595 satisfies the entire unsplit real shadow LP, even with purity. Omitted weights have count zero.

| Weight | 0 | 38 | 39 | 40 | 41 | 46 | 47 | 48 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Numerator | 595 | 3024 | 311760 | 3168630 | 1258560 | 2594640 | 1655280 | 755991 |

It has $S_0=23/68$. Let $D_j(i)=K_j(i)-M[ i=j ]$ and $T_j(i)=(-1)^iK_j(i)$. For either actual branch use $P=\sum_{j=1}^4 b_jD_j+\sum_{j=0}^3 s_jT_j$.

| Branch | $b$ | $s$ | $P(0)+(M-1)\max P(i)$ |
|---|---|---|---:|
| Even | (−4096,−1138,−85,−17) | (0,0,0,0) | −7,920,432 |
| Mixed | (−343795,−1048576,−25785,−21487) | (−292226,0,189087,4297) | −1,607,419,520 |

The maxima run over positive even weights for the first row and all positive weights for the second. The $D$ terms sum to zero for either branch, even with degeneracy. In the second row $S_0=0$ and the other shadow multipliers are nonnegative. Thus $\sum A_iP(i)\ge0$ contradicts the last column in both cases.

[The two rational separation witnesses](certificates/gap.json) include the analogous example at $(75,54,d=7)$ with $S_0=813/2888$. The checker recomputes every primal inequality, including those of high order.

## How the remaining certificates work

**Coverage and the general screen.** Each [open-cell row](certificates/open.csv) tests the pinned ceiling $d$. For positive $k$ the pure screen uses a ball of radius $t=\lfloor(d-1)/2\rfloor$ with $f=d-1-2t$ free sites. Pair distances are below $d$, so purity forces distinct syndromes. The general screen takes the ordinary radius-$t$ ball $U$ on all sites.

Write $H(i)=\sum_{j=0}^t K_j(i)$ and $I(i)=|U\cap(U+v)|$ for $\mathrm{wt}(v)=i$. Expanding squared character sums gives

$$\sum_i A_i H(i)^2=M\sum_i B_i I(i)=M\sum_i A_i I(i).$$
The second equality uses $I(i)=0$ for $i>2t$. Nonnegative differences $H(i)^2-MI(i)$ with a strictly positive constant exclude a code. The producer counts intersections and the checker inverts the squared transform. Both screens flagged the same five anomalous cells, including the separate state test. Flags are only for these inexpensive screens.

**Global Farkas rows.** A record in [frontier.json](certificates/frontier.json) contains $[n,r,d,g,E,M]$, where the last two entries are proof trees. In a linear combination $P$, keys `bJ` mean $D_J$ and `sJ` mean $T_J$. Equality rows allow signed multipliers. Every inequality multiplier must be nonnegative.

A general degeneracy branch adds the row $[1\le i<d]-[i=0]$ because a degenerate stabilizer has at least one such nonzero word. A negative bound $P(0)+(M-1)\max_{i\in X} P(i)$ contradicts nonnegativity of the aggregate on the current support $X$. To exclude one weight $w$, reserve one further word there and test $P(0)+P(w)+(M-2)\max_X P$. All columns are checked as integers.

The verifier checks $g$ on **all** nonzero weights before permitting the two pure branches. The checker never equates failure to find a dual with existence.

**Shadow and shortened zeros.** In a pure code, if a shadow word has weight $h<d/2$, it is unique among weights below $d-h$. Two distinct such competitors would give a nonzero word in $C^\perp$ of weight below $d$ by adding the competitor to the specified word. Consequently $S_h=1$ and the other counts below $d-h$ vanish. Alternatively all weights below $d/2$ are absent.

When $d$ is even, supports of distinct weight-$d/2$ shadow words are disjoint, so $S_{d/2}\le\lfloor 2n/d\rfloor$. The mixed branch omits $h=0$. In a branch fixing $S_h=1$ the signed equality row subtracts $M[i=0]$. The verifier covers every case of each of 34 shadow splits.

Fix a nonzero stabilizer word of weight $w$ and $f\le\min(n-w,d-1)$ of its zero sites. Put $N=n-f$, $t=\lfloor(d-1-f)/2\rfloor$. The errors arbitrary on the $f$ sites and of weight at most $t$ elsewhere have pair distances below $d$. In a pure code their syndromes are distinct. The fixed word splits syndrome space into two halves of size $M/2$. The difference of the two occupancies is the corresponding character sum.

Hence
$$
4^f\left(\sum_{j=0}^t 3^j {N\choose j}+\left|\sum_{j=0}^t K_j(w;N)\right|\right)\le M .
$$
A violation removes $w$. For distance four, $f=1$ gives $4(3n-2+|3n-2-4w|)\le M$ at every $w<n$. At $(39,30)$ only 26 through 32 and 39 survive these tests. The full weight must be considered separately.

Equivalently the subspace zero on $f$ chosen positions has size $M/4^f$ by surjectivity. Projecting that kernel to the remaining sites gives a pure stabilizer of parameters $[[n-f,k+f,\ge d-f]]$. Its orthogonal space is the punctured old normalizer by containment and dimension. The original normalizer has no nonzero word supported on the deleted positions, so puncturing is injective.

These arguments justify the powers of two and length shifts used here. No blanket divisibility by three, purity assumption on a parent, or unrestricted dimension-increasing puncture is used.

**Local translated moments.** The checker evaluates 99 local proofs across 31 frontiers. Fix $u\in C$ of weight $w$. For $v\in C$ let $x,z$ count positions on the support of $u$ where $v$ is zero or agrees with $u$, respectively. Let $y$ be the outside weight. Then $w-x-z$ is even by commutation. Translation by $u$ exchanges $x,z$, with weights $w-x+y,w-z+y$. For $a+b+c<d$, purity gives uniform projections and hence

$$
4^{a+b+c}\sum_{v\in C}{x\choose a}{z\choose b}{y\choose c}
=M{w\choose a}{w-a\choose b}{n-w\choose c}3^c .
$$
This counts disjoint specified positions bearing the indicated letter classes. Subtract the right side per word, pair with the translate, and allow signed coefficients. The pair $\{0,u\}$ is fixed. On every other pair the checker enumerates all admissible counts whose weights survive.

A negative fixed contribution plus $(M/2-1)$ times the largest remaining pair contribution is impossible. The producer enumerates by the two weights instead. These shifted binomial moments use the same low-degree character information as Krawtchouk moments, conditioned on a specified stabilizer.

**Full-support pairs.** Let $L=A_n$ and $T(u)$ count $v$ with $v,v+u$ both full. For nonzero $u$, $T(u)$ is even by the fixed-point-free pairing. In a local step hypothesizing $T(u)\ge b$, the pair contributes twice the full-pair indicator and the fixed pair carries the subtraction of $b$. Exclusion at even $b$ gives $T(u)\le b-2$. Write $c_i$ for these caps, with zero for excluded weights.

The full words use a ternary alphabet. Per coordinate at most $2L^2/3$ ordered pairs disagree by the sum-of-squares inequality. For $3j>2n$, summing the shortfalls of distances below $j$ and using $L^2\ge2mL-m^2$ gives the valid row
$$
3\sum_{i=1}^{j-1}(j-i)c_i A_i+(3j-2n)m^2+[3j-2m(3j-2n)]A_n\ge0.
$$
The verifier requires an earlier cap at every contributing weight.

This follows Kim’s local moment and Plotkin method (DOI 10.5281/zenodo.25678338). Here it contributes at lengths 34, 70, 72, 140, 142, 144 and 146.

**Published rays and dependencies.** In [Kocupyr’s data](certificates/kocupyr.json.gz), $C_j,Y_j$ are nonnegative integers with $C_j=0$ for $j\ge d$. The verifier recomputes $\sum_j C_jD_j(i)-\sum_j Y_jT_j(i)>0$ for each $i$. Summation against $A$ would give a nonpositive value. Every [dependency](certificates/propagation.json) points into a separate verified root layer.

A code of shorter length and at least the logical dimension could be padded by frozen qubits and its dimension reduced by adjoining independent commuting logical Paulis. Neither operation lowers distance at positive final dimension. Thus a root at $(N,K)$ propagates to $(n,k)$ for $n\le N, k\ge K$. The local proof trees only use earlier eliminations.

There is no dependence on a tabulated ceiling in a mathematical proof.

## Constructions and exact distance

**Distance three.** The [projective generator](fixtures/attainment.py) starts with $m=\lfloor r/2\rfloor$ quaternary rows. It selects $8+(n\bmod 8)$ normalized projective points in the last three coordinates with zero sum of Hermitian outer products. The remaining points come in an even number of four-column blocks $(x,t)$, $t\in\mathbb F_4$, with distinct normalized prefixes outside that plane’s prefixes.

Each block contributes only a final diagonal one to the Hermitian sum, so the total vanishes. Expand each row and its $\omega$ multiple to binary generators. Distinct nonzero projective columns preclude normalizer words of weights one and two. For odd $r$, an additional check is ZYXI on the last block. A weight-three logical is ZYX on the first three sites of the first block.

The checker tests rank, membership and all smaller weights directly. This supplies all 50 distance-three attainments and 27 extra comparisons.

**Distances four and five.** At lengths 58 and 168 the [meeting witnesses](certificates/meeting.json) start from [Johnson’s matrices](https://doi.org/10.5281/zenodo.25751214) at dimensions 47 and 155. Append three and four independent Z checks, respectively, selected from dependencies of the X columns. This preserves commutation and cannot introduce a shorter logical. The explicit logical strings attain four.

At length 118 we converted [Grassl’s stored matrix](https://www.codetables.de/QECC/QECC.php?q=4&n=118&k=100) into Pauli letters, recorded a [source receipt](data/matrix118.json) and proved its distance five from scratch.

**Search hits.** The [construction notebook](construction/README.md) details six additive orbit witnesses, an AVX-512 scan of the $2^{27}-1$ nonzero restrictions of a 65-site seed, and C11 searches of quaternary twisted shifts and generalized bicycles. One strict N0 example is $[[33,11,7]]$. Use $[I\mid A\mid B]$ with block length 11, right shifts with wrap scalar $\omega$, and packed first rows 4181119 and 3281127.

Low 11 bits give the coefficients of one and the next 11 those of $\omega$, where $\omega^2=\omega+1$. Binary expansion gives 22 commuting independent rows. The [Pauli matrix and logical witness](construction/codes.json) certify distance seven. This recovers a parameter set of [de Messieres](https://doi.org/10.5281/zenodo.23303035). The bicycle runs tested 144,494 pairs without a strict hit.

These finite searches do not exhaust the code families.

**Verification.** Each matrix must have $n-k$ independent rows and $H_XH_Z^T+H_ZH_X^T=0$. The claimed logical has the stated weight, syndrome zero and a nonzero residue modulo the row span. For $a=\lfloor(d-1)/2\rfloor$, index all errors through weight $a$ by syndrome. Compare all collisions, including against errors through weight $d-1-a$.

A smaller logical splits into two such errors of equal syndrome and different residues. For a pure claim every distinct collision is forbidden. For a degenerate claim at least one collision must occur, with equal residues at every match. This exhaustive test needs at most three sites per half through distance seven. Both pure and degenerate constructions occur.

## Why the split helps

In the earlier ternary method the weight residue is the quadratic form $\sum x_i^2\bmod3$. Rank and discriminant restrict its three class sizes. Over linear $\mathbb F_4$ the norm sum $\sum x_i^3$ gives weight parity, and nonzero scalar orbits have size three. Additive stabilizers need only binary linearity. The polar form of weight parity vanishes on $C$, collapsing it to a linear functional.

Its kernel has size $M$ or $M/2$. The shadow transform exposes that choice as $S_0=1$ or $S_0=0$.

A real relaxation permits fractional $S_0$. Intersecting with each exact slice and certifying both empty can eliminate a parameter even when the relaxation contains a pure point. The examples at 58 and 75 prove strict separation. A union of slices is generally nonconvex, so no general facet assertion follows. The gain comes from the parity choice, the allowed shadow cosets and conditional integer counts.

The false positive-dimension shadow support rule would have excluded valid codes.

## Verification and reproducibility

The [offline proof kernel](verify_quantum_codes.py) uses Python integers throughout. It imports no producer module, optimizer, compiled extension for arithmetic, or network client. The producer builds Krawtchouk rows by degree recurrence. The verifier advances columns using $(1+3z)P_{i+1}=(1-z)P_i$. Floating-point optimization only proposes discovery coefficients.

Rounding can miss a proof and has no authority to certify a sign.

[Preflight](fixtures/preflight.py) first checked the five-qubit, Steane, Shor and eight-qubit codes. The final verifier also enumerates the affine shadows and normalizers of controlled Steane, five with an ancilla, two repetition concatenations, a 15-qubit Reed–Muller code, a transformed cyclic $[[17,1,5]]$ code and a published $[[18,3,6]]$ example. The last exercises the fifth-order local identities.

A Bell state tests the $k=0$ convention. Fixture tests are additional checks on the proofs.

**R4 passed 3/3** on Python 3.14.8. [Default](verification/default.txt), [optimized](verification/optimized.txt) and [warnings as errors](verification/warnings.txt) produced byte-identical output with SHA-256 `4e1a5a998cccadba140aa7588679a24b91423ce69926fe7f61191a9c09a4c2c5`. The three serial runs took about 100 CPU seconds in total with a peak child RSS of 212,516 KiB.

Single-threaded search jobs and checks were limited to four concurrent CPU workers and a working set below 4 GiB. All **23/23** adversarial tests failed closed. They cover illegal multipliers, changed dual columns, incomplete parity and shadow branches, excessive moments, missing pair caps, circular references, forged purity, commutation, rank, distance and numeric parsing.

Run from the package root.

```sh
sha256sum -c SHA256SUMS
sh verification/replay.sh
sha256sum -c SHA256SUMS
```

A separate replay of both targeted searches and the final local tests regenerated the frontier, gap and matching certificates byte for byte. The open-cell and strict-change ledgers and the two prior-art comparisons also reproduced exactly.

The [staging manifest](STAGING.md) includes discovery commands and third-party notices. The [comparison audit](prior_art/FINDINGS.md) describes searches, exact checks against the nonnegative-grid bound, earlier results and gaps in coverage. There has been no submission to Grassl or either repository.
