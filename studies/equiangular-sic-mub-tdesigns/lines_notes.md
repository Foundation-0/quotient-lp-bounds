# Real lines, Taylor sections and equiangular tight frames

## Scope and comparison

The [current real-line table](https://mathworld.wolfram.com/EquiangularLines.html) and [Djaljapayan–Liao–Yu, Theorem 1.1](https://arxiv.org/pdf/2611.34855) supersede the earlier intervals in dimensions 18–20. The $d=42$ entry remains open. At 288 lines the necessary graph after switching off a vertex is an SRG with parameters $(287,126,45,63)$, marked unresolved in [Brouwer’s table](https://aeb.win.tue.nl/graphs/srg/srgtab251-300.html).

| $d$ | Local lower | Local upper | Reference | Tag |
|---|---:|---:|---:|---|
| 7–13 | 28 | 28 | 28 | N0 |
| 14 | 28 | 29 | 28 | N0 |
| 15 | 36 | 36 | 36 | N0 |
| 16 | 40 | 41 | 40 | N0 |
| 17 | 48 | 49 | 48 | N0 |
| 18 | 57 | 60 | 57 | N0 |
| 19 | 72 | 76 | 72 | N0 |
| 20 | 90 | 96 | 90 | N0 |
| 21 | 126 | 126 | 126 | N0 |
| 22 | 176 | 176 | 176 | N0 |
| 23–41 | 276 | 276 | 276 | N0 |
| 42 | 276 | 288 | 276–288 | N0 |
| 43 | 344 | 344 | 344 | N0 |

The local columns are reproduced by `verify_equiangular_exact.py` (all code pointers below use this file). The reference column includes external proofs outside this replay. Lines of smaller rank can be embedded into higher dimensions. The complete $37\times4$ fixed-angle table and unrestricted bounds are in `results/lines_bounds.csv:1`. No improved unrestricted bound is claimed.

## OBSTRUCTION: sharp section bounds and saturation at cosine 1/7

Fix the signed Taylor configuration in `results/etf_frames.json:4`. Among its subsets of rank at most $d$, the following are *exact* maxima. Each exhibited configuration also admits no extra equiangular line anywhere in its own span. The saturation calculation allows the new line to come from outside the Taylor configuration.

| $d$ | Maximum subset | Binary support bound | Symmetric candidates over $\mathbb F_{101}$ | Sign pairs over $\mathbb F_{101}$ | Pairs of norm 7 |
|---|---:|---:|---:|---:|---:|
| 42 | 248 | 96 | 1,694 | 96 | 0 |
| 41 | 200 | 144 | 1,961 | 144 | 0 |
| 40 | 168 | 176 | 2,500 | 206 | 0 |
| 39 | 152 | 192 | 2,960 | 256 | 0 |

The four sizes are N0 constructions. [Lin–Yu, §§3.1 and 4](https://arxiv.org/pdf/1801.04502) found those sizes by sampling subsets and described a $2^{41}$ saturation search as too expensive for the 248-line example. The section upper bounds and saturation tests below supply exact obstructions in that restricted setting. Priority is unverified. These results do not settle $N_{1/7}(42)$ or rule out unrelated line sets. The witnesses are at `results/etf_frames.json:4487`, `:4990`, `:5412` and `:5785`.

### From real sections to binary supports

Write $M=7I+S$, of rank 43. The integer points of its rational row space form a saturated lattice $L$. Reduction modulo 2 has rank 43 because $L\cap2\mathbb Z^{344}=2L$. The first row of $M$ and half-differences with that row reduce to a basis after elimination. The first row reduces to all ones. Code lines 257–329 check the rank on an explicit set of 43 coordinates and construct the resulting systematic binary code $C$. Pair, triple and single intersection counts are respectively divisible by 4, 2 and 8. Expanding the weight of an XOR by inclusion-exclusion proves every weight is divisible by 8.

If a principal submatrix on $J$ has rank at most $43-r$, restriction of the rational row space to $J$ has that same rank bound by positive semidefiniteness. Its kernel has dimension at least $r$, and intersecting with the integer lattice gives a saturated sublattice in the ambient integer space. Thus $C$ contains an $r$-subspace vanishing on $J$. A lower bound on the support of every such subspace gives an upper bound on $|J|$.

Four explicit permutations preserve $S$ up to switching. Consequently they preserve $C$, since signs disappear modulo 2. The last three fix 0 and are transitive on its complement. The first moves 0, so the action is doubly transitive. An explicit group element cyclically permutes the 43 systematic positions. For a binary word of weight $w\le96$, random translation by this group puts $w/8$ ones on those positions in expectation. The variance is positive for $0<w<344$, by the two-point inclusion probabilities $43/344$ and $43\cdot42/(344\cdot343)$. Some translate therefore has at most 11 ones, and at least one by injectivity. Rotate to place a one at 0 followed by a largest circular gap. Enumerating the remaining positive gaps is exhaustive, with repeated checks for ties.

Code lines 333–465 run 222,764,965 weight tests, check their counts by inclusion-exclusion, and enumerate the entire orbit of a single weight-96 word. Every hit of weight at most 96 lies in that orbit of 58,996 words. Hence the minimum is 96 and the minimum words form one orbit. The scan uses a temporary CPU C++17 integer routine with six 64-bit limbs and a 43-bit index, with a pure Python fallback and a Python cross-check through six ones. See `results/lines_taylor.json:1184` and `:1405`. Since the 248-line section is the complement of one minimum word, every 248-line section of rank at most 42 is equivalent under the signed action.

### Higher supports

For a binary subspace of dimension $r$, each active coordinate contributes $2^{r-1}$ to the total weight. This gives the rank-two support bound 144. Assign each nonzero point the integer cost $(w-96)/8$. A 3-space of support below 176 has total cost at most 3. A 4-space of support below 192 has total cost at most 11. In either case the zero-cost points span. Otherwise a hyperplane containing them has at least 4 or 8 positive-cost points outside it, respectively. In the second case the hyperplane itself costs at least 4 by the already established 3-space bound.

Lines 466–502 check a finite reduction on $\mathbb F_2^3$ and $\mathbb F_2^4$. Take a basis of zero-cost points as standard coordinates, enumerate possible additional zero-cost points, then every set of cost-at-least-two points compatible with the budget. A hyperplane may take all remaining cost units in the upper estimate used to prune impossible cases. In each surviving case a zero-cost pivot $u$ and the other zero-cost points $x$ with $\operatorname{wt}(x+u)\le104$ span. This is tested against every hyperplane containing $u$. By transitivity fix a single pivot. There are 384 possible neighbors. Lines 503–527 check 73,440 independent triples, then 8,640,176 independent quadruples after skipping triples already covering 192 positions. This excludes all smaller supports. Exact LDL elimination over the integers verifies equality for the four real sections (lines 672–706). See `results/lines_taylor.json:59` and `:1419`.

### Saturation by a signed involution

For each section, again denote its integer Gram by $M$, now of rank $d$. A new vector of squared norm 7 in its span requires a sign column $z$ in the image of $M$, with $z_I^T M_{II}^{-1} z_I=7$ on an invertible principal $d$-minor. Such a minor is verified modulo 101. Its determinant is invertible there, so interpolation on that minor preserves both necessary conditions on reduction.

Code lines 530–670 verify a signed permutation involution preserving each Gram matrix with eight positively fixed coordinates. Write $z=v+w$ as invariant and anti-invariant parts, dividing by 2. The fixed coordinates of $v$ are signs and the first can be chosen positive. On each swapped pair one representative of $v$ lies in $\{-1,0,1\}$. The corresponding $w$ value is zero if $v$ is nonzero and a sign otherwise. The program systematically enumerates the fixed sign choices, then splits the remaining free ternary variables into two sets and intersects bit sets of admissible completions. For each candidate, linear elimination on the required zero coordinates of $w$ leaves a space of dimension at most seven. Testing signs on pivot positions and checking the remaining entries exhausts the possibilities. The resulting norm residues all differ from 7, as recorded in `results/lines_taylor.json:1195`.

## N0: exact positive kernels and constructions

For unanchored lines, the normalized zonal Gegenbauer kernel $P_k$ is positive semidefinite by the addition formula. For even $k$ with $P_k(1/a)<0$, summing its entries gives $N\le1-1/P_k(1/a)$. Lines 863–940 optimize through degree 12. The null LP field means no negative kernel value in this truncation. Gerzon follows from the nonsingular Gram of the rank-one projectors.

For the three-point SDP, fix each anchor and project its other unit representatives onto the perpendicular space, normalizing to unit length. Group the projected degree-$k$ kernel sums by the two signs at the anchor to obtain a positive semidefinite $2\times2$ matrix. Pair with the dual block $c(1,(-1)^k)^T(1,(-1)^k)$. Its rational LDL pivots are $c,0$. This orients both neighbors toward the anchor. Their projected correlations are $1/(a+1)$ or $-1/(a-1)$. Nonnegative coefficients summing to 1 give a unit diagonal kernel and an off-diagonal upper bound $b<0$ at both arguments, hence $N\le 2-1/b$. Testing individual degrees and intersections of pairs suffices for this two-constraint dual. This is a restricted three-point dual. Compare [Barg–Yu](https://arxiv.org/abs/1311.3219) and [Yu](https://arxiv.org/abs/1609.01036). Each block is in `results/lines_duals.json:2`.

For $a=3$, if no negative triple exists after switching, all signs can be made positive and $N\le d$. Otherwise fix a negative triple. Without a negative four-base orient the remaining vectors to have two plus signs against the triple. The three possible projections are orthogonal of squared norm $1/3$. Within each class normalized residuals are orthogonal or opposite, and opposite residuals would give a negative four-base using the two plus positions. Across classes residuals have absolute inner product $1/2$, so Bessel bounds each class by four directions if two classes occur. With a negative four-base, its sum is zero, giving three sign classes up to reversal and the same projection geometry. Each direction now allows two residuals. The resulting upper bound is $\max(28,2d-2)$. If $N>2d$, the root $-1/\alpha$ of the integral Seidel characteristic polynomial has multiplicity above half, so its minimal polynomial is linear. Modulo 2 the characteristic polynomial equals that of $J-I$, with zero a root at most once. Thus $1/\alpha$ is an odd integer at least three. For all reciprocals at least nine, degree two gives $N\le 80d/(81-d)$ by monotonicity.

Lines 35–256 verify 19 real ETF records and 37 complex harmonic ETF records among 65 constructions and sections. Real Grams have form $I+S/\sqrt{a^2}$. The verifier checks every entry of the squared Gram identity by row sign counts, or integer LDL for nontight systems. For a cyclic difference set $D$ of size $d$ in order $n$, the exact Gram is $G_{ij}=d^{-1}\sum_{x\in D}\zeta_n^{(i-j)x}$. Each nonzero difference occurs $\lambda$ times, giving squared coherence $(d-\lambda)/d^2$, while character orthogonality yields $G^2=(n/d)G$. No roots are evaluated numerically. Sources include [Fickus–Mixon](https://arxiv.org/abs/1504.00253), [Steiner ETFs](https://arxiv.org/abs/1009.5730), [Tremain ETFs](https://arxiv.org/abs/1602.03490), Lin–Yu (see line 36) and the [edge and Latin constructions](https://arxiv.org/pdf/2612.21503). The 57-line witness is at `results/etf_frames.json:1890`.

## OBSTRUCTION: four excluded Seidel tuples

At cosine $1/5$ we exclude $(d,N)=(14,30),(16,42),(17,50),(18,61)$. Lines 709–860 and `results/lines_duals.json:7471` reproduce the restrictions below. Compare [Greaves et al.](https://arxiv.org/pdf/1403.2155) and [Greaves–Yatsyna](https://arxiv.org/pdf/1806.08323).

* For even order $n$, $\chi_S(2x-1)/2^n$ is monic integral. Write $S+I=J-2A$. The coefficient of $y^{n-k}$ in the correction from the rank-one $J$ is, up to sign, $2^{k-1}$ times the corresponding coefficient of ${\bf1}^T\operatorname{adj}(yI+A){\bf1}$. Modulo two the off-diagonal terms cancel by symmetry and the diagonal sum equals the derivative of $\det(yI+A)$. Since $A$ is alternating modulo two, only even powers occur when $n$ is even, so the derivative vanishes. This last argument covers every $k$.
* Remove $n-d$ roots $-5$. For the orders 30, 42, 61 the sums of squared deviations of the remaining roots from 6, 8, 12 are respectively 14, 16, 17. The number of zeros among the deviations is at most $n\bmod2$. AM–GM on the other squared deviations with nonzero integral product forces each to equal one. The trace fixes multiplicities. For 61 the distinct roots are $-5,11,12,13$. On deleting one index, interlacing removes one copy of each distinct root and inserts a cubic. Its top coefficients follow from the first two traces. Testing signs at those roots and divisibility of its value at $-1$ by 8 forces that cubic to vanish at 11. The resulting 11-projector would have zero diagonal everywhere, an impossibility.
* For order 50 the remaining 17 roots shifted by 10 have sum $-5$ and square sum 25. If $r$ deviations $y$ differ from $\pm1$, then $4^r\le\prod |y^2-1|<((8+2r)/r)^r$ by shifted divisibility and AM–GM, so $1\le r\le3$. Lines 743–772 enumerate exactly three possible spectra. For the order-49 deletions, switch to an even-degree graph $A$ by switching all odd-degree vertices. Modulo 32, the rank-one determinant identity at $yI+2A-J$ gives 16 possibilities for its leading six coefficients. With $E$ edges and $T$ triangles the determinant factor after removing $y^{49}$ begins $1-4E/y^2+16T/y^3+16(\binom E2-E)/y^4$, using disjoint edge pairs modulo two. The resolvent factor begins $1-49/y+4E/y^2-16E/y^3$, since $\sum d_i^2\equiv4E\pmod8$ and any longer walk sum has two even-degree factors. The other terms vanish modulo 32 at the needed orders. Code lines 775–821 combine these congruences with interlacing. For square-free part $m$ and deletion tail $p_i$, the projector diagonal at $\lambda$ is $p_i(\lambda)/m'(\lambda)$ by the diagonal resolvent. Two spectra violate its trace. In the third, the simple 7-projector has eight diagonal entries $1/8$ and 42 zeros.
* For orders 30 and 42 put $B=\pm(S+5I)(S-bI)$ with $b=5,9$ respectively and sign giving diagonal 4. Then $B^2=24B$ and nonzero columns are 7-eigenvectors of $S$. In the last order-50 case take $B=(S+5I)(S-9I)$. At the 42 zero coordinates of the 7-projector the columns are 11-eigenvectors with squared norm 128. In all cases $B_{ij}\equiv2(d_i+d_j)\pmod4$ off diagonal, for graph degrees from $S=J-I-2A$. Each indicated squared column norm is divisible by 16, so the count of opposite-parity indices is divisible by four. All indicated indices must have the same parity because $n\equiv2\pmod4$. A column therefore has at most 0, 0 or 8 entries congruent to 2 modulo 4. Using $|x|\le x^2/4+{\bf1}_{x\equiv2\pmod4}$ for even $x$, its one-norm is at most 24, 24 or 40. The eigenvalue equation at the diagonal entry 4 requires at least 32, 32 or 48, respectively.

## Reproduction

Run `python3 -I -B verify_equiangular_exact.py` to recompute and compare canonical bytes of all four files. The `--mutations` option rejects 280 negative tests, including each construction and fixed-angle row, the Taylor evidence, structural file changes and independent invalid Gram, PSD and difference-set checks (lines 967–1023). The same counts were obtained under optimized Python and with warnings treated as errors.
