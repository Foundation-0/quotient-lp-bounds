# Exact upper bounds for classical codes: 101 exact-rational Terwilliger SDP certificates

**101 certificates cover 71 parameter sets.** Both checkers prove every LP optimum with matching rational primal and dual values. The three-point duals lower the integer LP bound on 46 of the 71 base cases. Including the strengthened proofs raises that figure to **53 distinct cases**. Explicit codes meet 20 certified floors.

All results carry **N0**. Four strengthened nonbinary bounds improve the corresponding entries in Brouwer's tables. A public release dated December 25, 2026 already gives lower ceilings in all four cases. The [source review](PRIOR_ART_CLASSICAL_CODES.md) lists the comparisons. No open record is claimed.

| Family | Parameter sets | Certificates including strengthened versions | Integer gains over LP, counting versions | Sharp witnesses |
|---|---:|---:|---:|---:|
| Binary Hamming | 26 | 38 | 27 | 8 |
| Constant weight | 20 | 27 | 18 | 7 |
| Ternary | 15 | 20 | 16 | 4 |
| Quaternary | 10 | 16 | 14 | 1 |
| Total | 71 | 101 | 75 | 20 |

## What the calculations settle

- For $A(17,6)$ the plain LP optimum is $32768/77$. The base proof gives 352, local cuts give 341, and a separate odd-size contradiction gives **340**. This recovers a [known result](https://aeb.win.tue.nl/codes/lpdetail.html).

- At $A(17,8)$ the LP is $2688/53$, the base floor is 41, and the strengthened floor is 40. [Brouwer](https://aeb.win.tue.nl/codes/binary-1.html) lists 36. At $A(18,8)$ the two floors here are 80 and 77, while the table lists 64. The calculations reproduce [Schrijver's](https://homepages.cwi.nl/~lex/files/codes.pdf) 142 and 274 at $(19,8)$ and $(20,8)$.

For $(18,6)$ the 673 bound comes from [four-point work](https://arxiv.org/abs/1005.4959). Our floor is 682.

- At $(21,10),(22,10),(23,10)$ the base floors here are 49, 87 and 151. The Brouwer table gives intervals 42-47, 64-84 and 96-150.
- The Witt designs give $A(22,8,6)=77$, $A(23,8,7)=253$, and $A(24,8,8)=759$. Two blocks of an $S(t,w,n)$ meet in at most $t-1$ points, giving distance at least $2(w-t+1)=8$ in these three cases. The checkers verify the actual word lists. Packing all $t$-subsets gives equality.

- **The proposed distance-6 equalities are false.** For a short independent disproof, label the coordinates by distinct residues modulo an odd prime $p$. Classify $w$-subsets by the two sums of their labels and their squared labels modulo $p$. Within one class, exchanging one point preserves the sum only for identical points. For two points, the two sums determine the product and hence the unordered pair.

Thus each class has minimum distance at least six. The largest has size at least $\lceil\binom nw/p^2\rceil$. The values under test were the Witt design sizes proposed as distance-6 equalities: $A(22,6,6)=77$, $A(23,6,7)=253$ and $A(24,6,8)=759$. Taking $p=23,23,29$ respectively gives **142, 464, 875**, all above the proposed values. [BJ](https://aeb.win.tue.nl/codes/Andw.html) has still larger examples.

The distance-6 upper proofs below are separate.

- In the Johnson scheme $A(23,8,11)=1288$ uses a strict improvement over LP and the weight-11 words of the binary Golay code. For $A(11,4,4)=35$ a degree cut and an order-three symmetric packing meet. The unrestricted nonbinary sharp witnesses include both ternary Golay codes, two shortenings, and the quaternary hexacode.

## How to reproduce the audit

Run these commands in the release directory. The verifiers, mutation tests and parity driver use only the Python standard library. The standalone checks require no solver or network access. On read-only media, give either verifier one argument: a writable report path, or `-` to skip the report file.

```sh
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C
python3 -I -B verify_classical_terwilliger.py
python3 -I -B independent_recheck.py
python3 -I -B mutate_classical_terwilliger.py
python3 -I -B run_r4.py
sha256sum -c SHA256SUMS
```

The two audits agree on 10,464 free orbit checks, 4,828 dual blocks, 25,710 pivot positions and 17,990 positive pivots. They check 13,747 listed witness words, including all primal blocks of both signs. See the [primary report](verification_report.json) and [independent report](independent_recheck_report.json). Pivot positions include all exact zeros.

The [mutation suite](mutation_report.json) killed 608 of 608 attempts. The six package tests exercise the primary inventory boundary. The other 602 run against both checkers. Mathematical tests bypass file checksums and include PSD-preserving changes with recomputed slack lists, a null row coupled only after a Schur step, changed codewords and incorrect multipliers.

Each mutated document starts from a verified control.

[R4](R4.json) records all nine runs under `-I -B`, `-I -O -B` and `-I -B -W error` with CPython 3.14.8. Each returned zero with zero stderr bytes. Per script, both stdout and the generated JSON were byte-identical. The driver also compares the two audits field by field. Rerunning under a different interpreter can change the recorded Python version.

For a fresh offline search, run `python3 -B generate_classical_terwilliger.py` with NumPy, SciPy and Clarabel installed. The default output is `rebuilt/`. This release was generated on CPU with Python 3.12.16, NumPy 2.5.5, SciPy 1.18.1 and Clarabel 0.11.1. The generator first checks primal witnesses, then solves LPs by rational simplex.

It uses a numerical SDP to search for dual matrices, rescales the matrices to integer numerators, repairs pivots and reprices linear inequalities. Excess on a triple can be paid for through an incident pair inequality. A common positive denominator is chosen from the remaining pair constraints. The final exact audit determines acceptance. Solver iterates and stopping codes are outside the proof.

The [manifest](manifest.json) binds every filename, statement and certificate digest. Both programs embed its SHA-256 and enforce the precise file inventory. This protects a fixed release when the checker source is trusted. It does not authenticate a replacement of the entire release. The search never updates a checker's pin. Different numerical libraries can produce different feasible duals.

A clean second build in this environment produced a byte-identical manifest and all 101 certificate files. Verification works without rerunning the generator.

## What each proof checks

### Distribution and blocks

Apply a uniform isometry to a nonempty code of size $M$ in a space of size $V$, and put $\rho=M/V$. Write $x_o$ for the probability that a fixed ordered triple belongs to the image, divided by $\rho$. A repeated point gives the pair variable $p_i$, with $p_0=1$. Hamming distances are literal. Johnson indices are half the binary distances. The shell sizes are $v_i=\binom ni(q-1)^i$ or $v_i=\binom wi\binom{n-w}i$.

Consequently $M=\sum_i v_i p_i$. In particular it is the **pair count** $v_i p_i$ that has objective coefficient one.

For distances $i,j,r$ the keys use their sorted multiset and a fourth invariant. Binary Hamming uses zero, nonbinary Hamming uses the number $h$ of positions where all three symbols differ, and Johnson uses the common intersection size. All feasible shapes are enumerated. A nonzero distance below the threshold forces the triple to zero. Its opposite pair may still contribute to the complementary matrix.

Let $z$ be the indicator of the random image and let $z_0$ denote membership of the chosen anchor. The matrices $E[z_0zz^T]/\rho$ and $E[(1-z_0)zz^T]/\rho$ are PSD by construction. Their entries are respectively $x_o$ and $p_r-x_o$. This gives the off-diagonal pair term even when neither moving point is the anchor.

The primary checker uses the integer compression

$$
\beta(N,k,i,j,t)=\sum_{u=\max(k,t)}^{\min(i,j)}
(-1)^{u-t}\binom ut\binom{N-2k}{u-k}
\binom{N-k-u}{i-u}\binom{N-k-u}{j-u}.
$$

- **Binary.** At level $k$ the row and column weights range from $k$ to $n-k$. The two entries sum $\beta(n,k,i,j,t)$ times the corresponding probability over support overlaps $t$, with $r=i+j-2t$.

- **Johnson.** Relative to the anchor, a word removes and adds equally many coordinates. If the two removal sets overlap in $t$ and the additions in $s$, then $r=i+j-t-s$ and the common intersection size is $w-i-j+t$. The coefficient is $\beta(w,a,i,j,t)\beta(n-w,b,i,j,s)$ on the intersection of the two weight ranges.

- **Nonbinary.** Choose $a$ nonzero-symbol contrast coordinates. On the remaining $n-a$ coordinates the binary degree is $k-a$, giving $a\le k\le\lfloor(n+a)/2\rfloor$ and $k\le i,j\le n+a-k$. In support overlap $t\ge a$, $r=i+j-2t+h$. The coefficient is

$$
\beta(n-a,k-a,i-a,j-a,t-a)(q-1)^{i+j-t-a}
[X^h](1-X)^a(1+(q-2)X)^{t-a}.
$$

On a contrast, equality acts with eigenvalue one and inequality of nonzero symbols with eigenvalue minus one. On the constant nonzero vector, the respective factors are one and $q-2$. These are unnormalized congruences. Dividing out a common positive squared norm preserves PSD.

The independent checker derives the binary coefficient from $k$ distinguished disjoint pairs. Take signed sums of subsets selecting one element per pair, alternating signs with the selection, and sum freely on the remaining coordinates. With the first orientation fixed, $s$ reversals contribute sign $(-1)^s$ and leave $t-k+s$ common free elements. Dividing by the $2^k$ equivalent first orientations gives

$$
\binom{N-2k}{i-k}\sum_{s=0}^{k}(-1)^s\binom ks
\binom{i-k}{t-k+s}\binom{N-i-k}{j-t-s}.
$$

This signed compression directly proves necessity of the blocks. Applying it independently to the two Johnson parts or adding the nonbinary contrasts gives the other schemes. The second checker also inverts the distance data into coordinate types, constructs the color polynomial by multiplication and traverses both matrix triangles. It imports no project code.

As a separate release check, the two integer coefficient functions agreed on all 109,291 feasible ordered tuples $(N,k,i,j,t)$ with $0\le N\le24$.

### LP and dual arithmetic

For each nonconstant eigenspace $k$, write $P_k(i)$ for the distance-$i$ adjacency eigenvalue. In Hamming space it is $[X^i](1-X)^k(1+(q-1)X)^{n-k}$. In the Johnson scheme a signed choice in $k$ coordinate pairs gives $\sum_s(-1)^s\binom ks\binom{w-k}{i-s}\binom{n-w-k}{i-s}$. The pair kernel $\sum_i p_i A_i$ is PSD, so $L_k=\sum_i P_k(i)p_i\ge0$. Here $P_k(0)=1$.

The checkers use equivalent expressions and require matching feasible LP witnesses on both sides.

In the JSON, matrix labels begin with `P` for the anchor event and `N` for its complement. Unlisted cut multipliers equal zero. The cut prefixes `T`, `S`, `D`, `B` and `O` identify conditional triples, shells, subset degrees, local packing and odd-size inequalities, respectively.

Each certificate stores a positive integer denominator $D$, full integer dual matrices and nonnegative linear multipliers. Let $F$ be the sum of the unscaled traces and weighted valid linear forms. It is nonnegative on codes. If $F_0$ is its coefficient at the fixed origin, require

$$
-F_{p_i}/(D v_i)\ge1,\qquad -F_o/D\ge0
\quad\text{for all free pairs and all other free triples respectively.}
$$

Thus $0\le F/D\le F_0/D-(M-1)$ and $B=1+F_0/D$ bounds $M$. Slack means the left side less its required threshold. Every free orbit must occur exactly once in the slack object, including those with zero coefficients. The primary checker performs symmetric pivoted fraction-free LDL elimination. The other uses rational Schur complements in a different order.

Both require exact symmetry and a completely zero active row and column at any zero pivot.

The base relaxation uses the two PSD families, Delsarte forms, orbit equalities, distance exclusions, nonnegativity and triple domination by every incident pair. Unused valid inequalities, including the union-bound inequalities, need no multipliers. Where the LP already suffices or numerical repair yields no gain, the generator lifts the LP polynomial into the two radial blocks.

For $y_i=P_k(i)/v_i$, the radial quadratic form of their sum divided by $\sum_i v_i y_i^2$ equals $L_k$. Every reported $B$ is an exact feasible dual upper bound. The LP column is an optimum. No general equality with the real SDP optimum is inferred from rounding.

### Strengthenings tested

1. **Conditional counts.** For a fixed anchor and second point at distance $i$, let $g$ count possible third points of a given type. If at most $c$ can coexist, then $g x_o\le c p_i$. Base proofs allow $c=g$. Strengthened proofs compute smaller integer caps for groups of coordinates of fixed composition. They also bound individual shells by $v_i p_i\le c$.

2. **Cap calculation.** A group of $m$ positions with exactly $r$ entries in a category of $z$ symbols contributes $Mr$ occurrences in $mz$ position-symbol bins. Their squared counts have minimum at the balanced integer split. Subtract these lower bounds from $n M^2$ to bound the sum of ordered distances, which is at least $dM(M-1)$. Cauchy's inequality first supplies a finite cap when its coefficient allows one.

Otherwise the number of words suffices. Fixing the busiest position-symbol bin leaves a smaller instance of capacity $C$, hence $M\le\lfloor mzC/r\rfloor$. Recursion uses the minimum over categories. In the Johnson case, for each $t$-subset of the anchor there are at most $C$ words containing it, giving $\sum_i\binom{w-i}t v_i p_i\le\binom wt C$.

3. **Local Hamming packing.** For selected nonbinary cuts, condition on two fixed codewords and consider any center. Let $N_j$ count words in its distance-$j$ shell. For $d=2b$, at most one word lies closer than $b$. Its presence excludes shell $b$, whose supports must otherwise be disjoint. Thus $\lfloor n/b\rfloor\sum_{j<b}N_j+N_b\le\lfloor n/b\rfloor$. For $d=2b+1$, $\sum_{j\le b}N_j\le1$.

A word closer than $b$ excludes shell $b+1$. A word at $b$ forces that shell to avoid its support. If $C_l$ caps shell $b+1$ on $l$ coordinates, then $C_n\sum_{j<b}N_j+(C_n-C_{n-b})N_b+N_{b+1}\le C_n$. Multiply by the pair event and average. One checker counts symbol changes at each coordinate, the other uses the Hamming graph distance recurrence.

4. **Odd-size test.** Only the row ending in `-odd` uses a size hypothesis. If a binary code has at least 341 words, choose exactly 341. For each binary character its sum over that subcode is odd, so its square is at least one. Averaging over characters of weight $k$ gives $341 L_k\ge1$. The dual proves $B<341$ under that hypothesis, a contradiction. Subcode closure removes every larger size as well.

The baseline LP remains the unrestricted LP.

## Frontier probes

The strengthened programs lowered 22 of 29 base floors tested with local cuts. The additional odd-size proof takes one further step. This table shows every strengthened test, including controls with known equality and attempts that left the floor unchanged. A single number in the Brouwer column denotes equality.

The four K26 comparisons use the [December release and its cell-by-cell account](PRIOR_ART_CLASSICAL_CODES.md#later-records-checked). The verdict compares our strongest floor against K26 where shown and the Brouwer upper bound otherwise.

| Parameters | Base floor | Local cuts | Odd test | Brouwer | K26 ceiling | Verdict |
|---|---:|---:|---:|---:|---:|---|
| H2-11-4 | 85 | 82 | - | 72 | - | above by 10 |
| H2-12-4 | 170 | 162 | - | 144 | - | above by 18 |
| H2-17-4 | 3276 | 3276 | - | 3072-3276 | - | matches |
| H2-17-6 | 352 | 341 | 340 | 260-340 | - | matches |
| H2-18-6 | 682 | 682 | - | 512-673 | - | above by 9 |
| H2-19-6 | 1280 | 1280 | - | 1024-1237 | - | above by 43 |
| H2-17-8 | 41 | 40 | - | 36 | - | above by 4 |
| H2-18-8 | 80 | 77 | - | 64 | - | above by 13 |
| H2-19-8 | 142 | 141 | - | 128 | - | above by 13 |
| H2-21-10 | 49 | 49 | - | 42-47 | - | above by 2 |
| H2-22-10 | 87 | 87 | - | 64-84 | - | above by 3 |
| H3-9-4 | 324 | 319 | - | 243-297 | - | above by 22 |
| H3-11-4 | 2583 | 2513 | - | 1458-2561 | 2489 | above by 24 |
| H3-12-5 | 1557 | 1553 | - | 756-1557 | 1542 | above by 11 |
| H3-13-8 | 95 | 95 | - | 54-95 | - | matches |
| H3-14-9 | 62 | 62 | - | 36-62 | - | matches |
| H4-7-4 | 169 | 166 | - | 128-155 | - | above by 11 |
| H4-10-5 | 2045 | 2044 | - | 1024-2045 | 2015 | above by 29 |
| H4-9-6 | 128 | 125 | - | 76-120 | - | above by 5 |
| H4-10-6 | 496 | 492 | - | 256-480 | - | above by 12 |
| H4-11-6 | 1780 | 1760 | - | 1024-1780 | 1653 | above by 107 |
| H4-10-7 | 106 | 83 | - | 48-80 | - | above by 3 |
| J-11-4-4 | 41 | 35 | - | 35 | - | matches |
| J-17-6-7 | 228 | 227 | - | 166-206 | - | above by 21 |
| J-22-6-6 | 487 | 462 | - | 343-462 | - | matches |
| J-23-6-7 | 1602 | 1518 | - | 969-1518 | - | matches |
| J-24-6-8 | 4807 | 4554 | - | 1925-4554 | - | matches |
| J-21-8-10 | 383 | 379 | - | 336-363 | - | above by 16 |
| J-22-8-10 | 634 | 630 | - | 616 | - | above by 14 |

## Certificate register

Each ID links to its complete JSON. H2, H3 and H4 specify the alphabet size followed by length and minimum distance. J specifies length, binary distance and weight. An unsuffixed entry gives the base proof. The suffixes `cut` and `odd` identify the strengthened versions. The chosen cases cover the requested distance regimes and examples. This is a selected portfolio.

$L$ is the plain Delsarte optimum, $B$ the rational proof bound, $U=\lfloor B\rfloor$ and $G=\lfloor L\rfloor-U$. The exact gap is $L-B$. Under **PSD**, each entry is the number of blocks followed by positive pivots over all pivots. The slack column is the least rational slack after pair normalization. The witness column gives the actual code attaining $U$ when supplied.

A dash leaves sharpness unproved by that entry.

All LPs use **D**. The sources column names the block construction and comparison sources in the [bibliography](PRIOR_ART_CLASSICAL_CODES.md). A table interval identifies the source snapshot even when later results exist. No displayed table bound enters a proof.

### Binary Hamming

| Certificate | L | B | U | G | L - B | Witness | PSD | Min slack | Brouwer | Sources | Tag |
|---|---:|---:|---:|---:|---:|---|---|---:|---:|---|---|
| [H2-7-3](certificates/H2-7-3.json) | 16 | 16 | 16 | 0 | 0 | Hamming | 8, 6/40 | 0 | 16 | S, B2 | N0 |
| [H2-11-4](certificates/H2-11-4.json) | 256/3 | 256/3 | 85 | 0 | 0 | - | 12, 8/84 | 0 | 72 | S, B2 | N0 |
| [H2-11-4-cut](certificates/H2-11-4-cut.json) | 256/3 | 827707259021563241769689/9999999986279085630523 | 82 | 3 | 76878219422756196104821/29999999958837256891569 | - | 12, 74/84 | 53/1649999997736049129036295 | 72 | S, B2 | N0 |
| [H2-12-4](certificates/H2-12-4.json) | 512/3 | 512/3 | 170 | 0 | 0 | - | 14, 12/98 | 0 | 144 | S, B2 | N0 |
| [H2-12-4-cut](certificates/H2-12-4-cut.json) | 512/3 | 810551332417466480602111/5000000002709525465745 | 162 | 8 | 42782001378292532218369/5000000002709525465745 | - | 14, 88/98 | 0 | 144 | S, B2 | N0 |
| [H2-13-4](certificates/H2-13-4.json) | 2048/7 | 2559999538427961470405887/9999996249527526281225 | 256 | 36 | 2559995550036643531107591/69999973746692683968575 | shortened Hamming | 14, 102/112 | 0 | 256 | S, B2 | N0 |
| [H2-17-4](certificates/H2-17-4.json) | 32768/9 | 16383971196418186817704193/4999986301826587117649 | 3276 | 364 | 16383810370489925311784695/44999876716439284058841 | - | 18, 170/180 | 0 | 3072-3276 | S, B2 | N0 |
| [H2-17-4-cut](certificates/H2-17-4-cut.json) | 32768/9 | 56457932996662750106977445/17229591796488473380409 | 3276 | 364 | 56457867017369544766445107/155066326168396260423681 | - | 18, 170/180 | 0 | 3072-3276 | S, B2 | N0 |
| [H2-21-4](certificates/H2-21-4.json) | 524288/11 | 145635512208452387460072941/3333331762901268452173 | 43690 | 3972 | 145635209015003972192075473/36666649391913952973903 | - | 22, 254/264 | 0 | 40960-43688 | S, B2 | N0 |
| [H2-12-6](certificates/H2-12-6.json) | 24 | 24 | 24 | 0 | 0 | Hadamard | 14, 4/98 | 0 | 24 | S, B2 | N0 |
| [H2-13-6](certificates/H2-13-6.json) | 40 | 27122976926196310296165/833332700310190641031 | 32 | 8 | 6210331086211315345075/833332700310190641031 | shortened NR | 14, 91/112 | 0 | 32 | S, B2 | N0 |
| [H2-16-6](certificates/H2-16-6.json) | 256 | 256 | 256 | 0 | 0 | Nordstrom-Robinson | 18, 14/162 | 0 | 256 | S, B2 | N0 |
| [H2-17-6](certificates/H2-17-6.json) | 32768/77 | 207476321834720816036801/588230939649612820158 | 352 | 73 | 3299474649165010056103667/45293782353020187152166 | - | 18, 159/180 | 0 | 260-340 | S, B2 | N0 |
| [H2-17-6-cut](certificates/H2-17-6-cut.json) | 32768/77 | 3413333553854604524334465/9999998934144205304341 | 341 | 84 | 64853281427232771038892083/769999917929103808434257 | - | 18, 159/180 | 0 | 260-340 | S, B2 | N0 |
| [H2-17-6-odd](certificates/H2-17-6-odd.json) | 32768/77 | 1135625667094032221994708/3333333330793616206433 | 340 | 85 | 21783490217204734758804028/256666666471108447895341 | - | 18, 159/180 | 0 | 260-340 | S, B2 | N0 |
| [H2-18-6](certificates/H2-18-6.json) | 2048/3 | 2048/3 | 682 | 0 | 0 | - | 20, 20/200 | 0 | 512-673 | S, B2, GMS | N0 |
| [H2-18-6-cut](certificates/H2-18-6-cut.json) | 2048/3 | 2048/3 | 682 | 0 | 0 | - | 20, 20/200 | 0 | 512-673 | S, B2, GMS | N0 |
| [H2-19-6](certificates/H2-19-6.json) | 34816/27 | 12800358200496279684892433/9999994120687029471159 | 1280 | 9 | 850041297480022191925351/89999947086183265240431 | - | 20, 199/220 | 0 | 1024-1237 | S, B2, GMS | N0 |
| [H2-19-6-cut](certificates/H2-19-6-cut.json) | 34816/27 | 12800362377757659135038640/9999999662138933746883 | 1280 | 9 | 2550204037572320685435248/269999990877751211165841 | - | 20, 199/220 | 425/5319999820257912753341756 | 1024-1237 | S, B2, GMS | N0 |
| [H2-20-6](certificates/H2-20-6.json) | 149504/63 | 149504/63 | 2373 | 0 | 0 | - | 22, 18/242 | 0 | 2048-2279 | S, B2, GMS | N0 |
| [H2-21-6](certificates/H2-21-6.json) | 262144/59 | 20479923260830835431830449/4999958470364037905451 | 4096 | 347 | 102393640866091062208550453/294997549751478236421609 | - | 22, 243/264 | 0 | 3072-4096 | S, B2 | N0 |
| [H2-22-6](certificates/H2-22-6.json) | 270336/35 | 34718466584643370402026925/4999995222439837061831 | 6943 | 780 | 136532377990977827876202841/174999832785394297164085 | - | 24, 267/288 | 0 | 4096-6941 | S, B2 | N0 |
| [H2-23-6](certificates/H2-23-6.json) | 3375104/245 | 34380134852911542786218313/2497336676104966482919 | 13766 | 9 | 5637965905248813742361891/611847485645716788315155 | - | 24, 291/312 | 321/4422783253381895641249549 | 8192-13674 | S, B2, GMS | N0 |
| [H2-23-7](certificates/H2-23-7.json) | 4096 | 4096 | 4096 | 0 | 0 | Golay | 24, 24/312 | 0 | 4096 | S, B2 | N0 |
| [H2-17-8](certificates/H2-17-8.json) | 2688/53 | 415235100833135373992566/9999922091089332374863 | 41 | 9 | 4872330236691950602025746/529995870827734615867739 | - | 18, 144/180 | 0 | 36 | S, B2 | N0 |
| [H2-17-8-cut](certificates/H2-17-8-cut.json) | 2688/53 | 100114873113532026628491/2499975922837965193982 | 40 | 10 | 1413847005571253030113593/132498723910412155281046 | - | 18, 144/180 | 0 | 36 | S, B2 | N0 |
| [H2-18-8](certificates/H2-18-8.json) | 896/11 | 803397902936431004287571/9999815530221309300445 | 80 | 1 | 122457782777552086035439/109997970832434402304895 | - | 20, 164/200 | 0 | 64 | S, B2 | N0 |
| [H2-18-8-cut](certificates/H2-18-8-cut.json) | 896/11 | 772404372475717704786413/9999979636545052302161 | 77 | 4 | 463533657111472110085713/109999776001995575323771 | - | 20, 164/200 | 0 | 64 | S, B2 | N0 |
| [H2-19-8](certificates/H2-19-8.json) | 5376/37 | 474827305399195852275467/3333294211277624600144 | 142 | 3 | 351179380058263316181865/123331885817272110205328 | - | 20, 184/220 | 0 | 128 | S, B2 | N0 |
| [H2-19-8-cut](certificates/H2-19-8-cut.json) | 5376/37 | 1418291847558491967624203/9999903825196089979149 | 141 | 4 | 1282684604589976925809513/369996441532255329228513 | - | 20, 184/220 | 49/2279978072144708515245972 | 128 | S, B2 | N0 |
| [H2-20-8](certificates/H2-20-8.json) | 10752/37 | 2740885082175714611370005/9999473553787912400433 | 274 | 16 | 6101591609826193508765431/369980521490152758816021 | - | 22, 213/242 | 0 | 256 | S, B2, GMS | N0 |
| [H2-21-8](certificates/H2-21-8.json) | 24576/43 | 3064871152086438936985909/5986074048709499338001 | 512 | 59 | 15324296281367781440318489/257401184094508471534043 | shortened Golay | 22, 228/264 | 5/125707555022899486098021 | 512 | S, B2 | N0 |
| [H2-24-8](certificates/H2-24-8.json) | 4096 | 4096 | 4096 | 0 | 0 | extended Golay | 26, 22/338 | 0 | 4096 | S, B2 | N0 |
| [H2-21-10](certificates/H2-21-10.json) | 64 | 165870345639089997161179/3333307155210694928006 | 49 | 15 | 47461312294394478231205/3333307155210694928006 | - | 22, 209/264 | 14983/203488401904147293269982282 | 42-47 | S, B2, GMS | N0 |
| [H2-21-10-cut](certificates/H2-21-10-cut.json) | 64 | 165871068228127611060907/3333301365881797381712 | 49 | 15 | 47460219188307421368661/3333301365881797381712 | - | 22, 209/264 | 33601/387596282824735399545471360 | 42-47 | S, B2, GMS | N0 |
| [H2-22-10](certificates/H2-22-10.json) | 4480/47 | 879735123344421976026748/9999655408555311933285 | 87 | 8 | 3450905433139964587859644/469983804202099660864395 | - | 24, 233/288 | 0 | 64-84 | S, B2, GMS | N0 |
| [H2-22-10-cut](certificates/H2-22-10-cut.json) | 4480/47 | 175946771965748477616488/1999997873131346585315 | 87 | 8 | 690492189238254254236264/93999900037173289509805 | - | 24, 233/288 | 8726/1598848299728026743965443875 | 64-84 | S, B2, GMS | N0 |
| [H2-23-10](certificates/H2-23-10.json) | 8960/59 | 8960/59 | 151 | 0 | 0 | - | 24, 10/312 | 0 | 96-150 | S, B2 | N0 |

### Johnson

| Certificate | L | B | U | G | L - B | Witness | PSD | Min slack | Brouwer | Sources | Tag |
|---|---:|---:|---:|---:|---:|---|---|---:|---:|---|---|
| [J-10-4-4](certificates/J-10-4-4.json) | 30 | 30 | 30 | 0 | 0 | S(3,4,10) | 22, 6/50 | 0 | 30 | S, BJ | N0 |
| [J-11-4-4](certificates/J-11-4-4.json) | 165/4 | 165/4 | 41 | 0 | 0 | - | 22, 6/52 | 0 | 35 | S, BJ | N0 |
| [J-11-4-4-cut](certificates/J-11-4-4-cut.json) | 165/4 | 312684515231355612863317/8746420004838574890058 | 35 | 6 | 96210619936471202703151/17492840009677149780116 | order-3 packing | 22, 47/52 | 0 | 35 | S, BJ | N0 |
| [J-12-6-4](certificates/J-12-6-4.json) | 9 | 9 | 9 | 0 | 0 | TD(4,3) | 24, 2/54 | 0 | 9 | S, BJ | N0 |
| [J-16-6-7](certificates/J-16-6-7.json) | 156 | 1473923437516588284643860/9999999962592006101629 | 147 | 9 | 86076556647764667210264/9999999962592006101629 | - | 40, 138/152 | 0 | 109-122 | S, BJ | N0 |
| [J-17-6-7](certificates/J-17-6-7.json) | 748/3 | 2289989788312820282817211/9999999750151231518307 | 228 | 21 | 610030448174660327242003/29999999250453694554921 | - | 46, 150/164 | 0 | 166-206 | S, BJ | N0 |
| [J-17-6-7-cut](certificates/J-17-6-7-cut.json) | 748/3 | 2279324005409749725608155/9999999929977201367538 | 227 | 22 | 214009310464565815364653/9999999929977201367538 | - | 46, 150/164 | 0 | 166-206 | S, BJ | N0 |
| [J-17-6-8](certificates/J-17-6-8.json) | 850/3 | 2806661645450709849121238/9999997357417841353349 | 280 | 3 | 80012817453035602982936/29999992072253524060047 | - | 50, 176/190 | 0 | 184-259 | S, BJ | N0 |
| [J-18-6-6](certificates/J-18-6-6.json) | 204 | 1998826233233555551878085/9999999797890529381271 | 199 | 5 | 41173725536112441901199/9999999797890529381271 | - | 44, 114/128 | 0 | 133-183 | S, BJ | N0 |
| [J-19-6-8](certificates/J-19-6-8.json) | 36822/49 | 1198300597645429126085393/1666666667038641832874 | 718 | 33 | 2653270729070842391902171/81666666684893449810826 | - | 58, 208/222 | 61/1650000000368255414545260 | 408-667 | S, BJ | N0 |
| [J-22-6-6](certificates/J-22-6-6.json) | 1463/3 | 1463/3 | 487 | 0 | 0 | - | 44, 8/128 | 0 | 343-462 | S, BJ | N0 |
| [J-22-6-6-cut](certificates/J-22-6-6-cut.json) | 1463/3 | 4620000289771913546746547/9999999549948888098396 | 462 | 25 | 769998472259482647713707/29999998649846664295188 | - | 44, 114/128 | 365/80079996395990695891955168 | 343-462 | S, BJ | N0 |
| [J-23-6-7](certificates/J-23-6-7.json) | 4807/3 | 4807/3 | 1602 | 0 | 0 | - | 52, 10/180 | 0 | 969-1518 | S, BJ | N0 |
| [J-23-6-7-cut](certificates/J-23-6-7-cut.json) | 4807/3 | 15180000510310759104633763/9999999203337499535491 | 1518 | 84 | 2529994639511082953203948/29999997610012498606473 | - | 52, 166/180 | 1877/114399990886180994686017040 | 969-1518 | S, BJ | N0 |
| [J-24-6-8](certificates/J-24-6-8.json) | 4807 | 4807 | 4807 | 0 | 0 | - | 70, 12/250 | 0 | 1925-4554 | S, BJ | N0 |
| [J-24-6-8-cut](certificates/J-24-6-8-cut.json) | 4807 | 45540006221516058431425319/9999993708758629103983 | 4554 | 253 | 2529963536486671671420962/9999993708758629103983 | - | 70, 236/250 | 79/3064283786469608489720505 | 1925-4554 | S, BJ | N0 |
| [J-21-8-9](certificates/J-21-8-9.json) | 4655/13 | 3145009188750306612836373/9999999828650410561954 | 314 | 44 | 5664879748613675199023021/129999997772455337305402 | - | 68, 260/290 | 0 | 280-294 | S, BJ | N0 |
| [J-21-8-10](certificates/J-21-8-10.json) | 284886/613 | 639770225871747118278274/1666666604044247102681 | 383 | 81 | 82630833700368396589797404/1021666628279123473943453 | - | 72, 292/322 | 0 | 336-363 | S, BJ | N0 |
| [J-21-8-10-cut](certificates/J-21-8-10-cut.json) | 284886/613 | 1898037123001871560960827/4999999995609552489278 | 379 | 85 | 260933242349075703591465357/3064999997308655675927414 | - | 72, 292/322 | 0 | 336-363 | S, BJ | N0 |
| [J-22-8-6](certificates/J-22-8-6.json) | 77 | 77 | 77 | 0 | 0 | S(3,6,22) | 44, 4/128 | 0 | 77 | S, BJ | N0 |
| [J-22-8-9](certificates/J-22-8-9.json) | 4180/7 | 4732767964989179931060433/9999999991374618275242 | 473 | 124 | 8670624209021644873088529/69999999939622327926694 | - | 68, 272/302 | 0 | 292-440 | S, BJ | N0 |
| [J-22-8-10](certificates/J-22-8-10.json) | 20482/27 | 3171995933571116847681029/5000000037862782855260 | 634 | 124 | 16766110569085363554047537/135000001022295137092020 | - | 82, 322/352 | 21/1100000008329812228157200 | 616 | S, BJ, P | N0 |
| [J-22-8-10-cut](certificates/J-22-8-10-cut.json) | 20482/27 | 6305343170842944836723830/10000001157385219822607 | 630 | 128 | 34575758092804561815093164/270000031249400935210389 | - | 82, 322/352 | 0 | 616 | S, BJ, P | N0 |
| [J-22-8-11](certificates/J-22-8-11.json) | 40299/50 | 6809737879146501121162378/9999996475850269134621 | 680 | 125 | 62502964022964939797972779/499999823792513456731050 | - | 72, 334/364 | 0 | 672 | S, BJ, P | N0 |
| [J-23-8-7](certificates/J-23-8-7.json) | 253 | 253 | 253 | 0 | 0 | S(4,7,23) | 52, 6/180 | 0 | 253 | S, BJ | N0 |
| [J-23-8-11](certificates/J-23-8-11.json) | 58121/41 | 13576255496425422364793239/10540562687589945270688 | 1288 | 129 | 56001568611972892121134449/432163070191187756098208 | Golay weight 11 | 84, 376/406 | 0 | 1288 | S, BJ | N0 |
| [J-24-8-8](certificates/J-24-8-8.json) | 759 | 759 | 759 | 0 | 0 | S(5,8,24) | 70, 8/250 | 0 | 759 | S, BJ | N0 |

### Ternary Hamming

| Certificate | L | B | U | G | L - B | Witness | PSD | Min slack | Brouwer | Sources | Tag |
|---|---:|---:|---:|---:|---:|---|---|---:|---:|---|---|
| [H3-6-3](certificates/H3-6-3.json) | 243/5 | 465581258571309069927737/9999999865592836769146 | 46 | 2 | 102093674482513985263793/49999999327964183845730 | - | 32, 90/100 | 0 | 38 | GST, B3 | N0 |
| [H3-7-3](certificates/H3-7-3.json) | 729/5 | 1368039213558127966544315/9999999560578250400724 | 136 | 9 | 449803611870904709406221/49999997802891252003620 | - | 40, 130/140 | 0 | 99-111 | GST, B3 | N0 |
| [H3-7-4](certificates/H3-7-4.json) | 243/5 | 446921547220432615222483/9999999998664666966809 | 44 | 4 | 195392263573350996822172/49999999993323334834045 | - | 40, 120/140 | 0 | 33 | GST, B3 | N0 |
| [H3-8-4](certificates/H3-8-4.json) | 1539/11 | 405361624147174149498281/3333333238755345469922 | 121 | 18 | 671021988825561033728867/36666665626308800169142 | - | 50, 170/190 | 0 | 99 | GST, B3 | N0 |
| [H3-9-4](certificates/H3-9-4.json) | 1701/5 | 3247246623680680318769963/10000000062826289111141 | 324 | 16 | 773766988464116184201026/50000000314131445555705 | - | 60, 230/250 | 0 | 243-297 | GST, B3 | N0 |
| [H3-9-4-cut](certificates/H3-9-4-cut.json) | 1701/5 | 1597036835547307255249546/4999999999023738513947 | 319 | 21 | 519815820602842935976117/24999999995118692569735 | - | 60, 230/250 | 0 | 243-297 | GST, B3 | N0 |
| [H3-10-4](certificates/H3-10-4.json) | 6561/7 | 1829594348639808551345507/2000000013532103619042 | 914 | 23 | 314839648305471985116013/14000000094724725333294 | - | 72, 302/322 | 2197/38400000259816389485606400 | 729-891 | GST, B3 | N0 |
| [H3-11-4](certificates/H3-11-4.json) | 19683/7 | 25839300209580210565411289/10000000265772301262362 | 2583 | 228 | 15954903764134731789192223/70000001860406108836534 | - | 84, 386/406 | 893/28160000748414800354811392 | 1458-2561 | GST, B3, K26 | N0 |
| [H3-11-4-cut](certificates/H3-11-4-cut.json) | 19683/7 | 25138446042844698961259633/9999997322164347750705 | 2513 | 298 | 20860824992247964048309084/69999981255150434254935 | - | 84, 386/406 | 2183/49279986803625905715474240 | 1458-2561 | GST, B3, K26 | N0 |
| [H3-10-5](certificates/H3-10-5.json) | 243 | 243 | 243 | 0 | 0 | shortened ternary Golay | 72, 8/322 | 0 | 243 | GST, B3 | N0 |
| [H3-11-5](certificates/H3-11-5.json) | 729 | 729 | 729 | 0 | 0 | ternary Golay | 84, 10/406 | 0 | 729 | GST, B3 | N0 |
| [H3-12-5](certificates/H3-12-5.json) | 10935/7 | 7787398669841538592579883/4999994757972837807013 | 1557 | 5 | 163151989542211271627974/34999963305809864649091 | - | 98, 469/504 | 0 | 756-1557 | GST, B3, K26 | N0 |
| [H3-12-5-cut](certificates/H3-12-5-cut.json) | 10935/7 | 2219170483614549599594776/1428570301162327907531 | 1553 | 9 | 87222857908208471688053/9999992108136295352717 | - | 98, 469/504 | 0 | 756-1557 | GST, B3, K26 | N0 |
| [H3-11-6](certificates/H3-11-6.json) | 243 | 243 | 243 | 0 | 0 | shortened ternary Golay | 84, 6/406 | 0 | 243 | GST, B3 | N0 |
| [H3-12-6](certificates/H3-12-6.json) | 729 | 729 | 729 | 0 | 0 | extended ternary Golay | 98, 10/504 | 0 | 729 | GST, B3 | N0 |
| [H3-12-7](certificates/H3-12-7.json) | 693/5 | 1315048139461658525844363/9999994136604841435046 | 131 | 7 | 354755239358862485265063/49999970683024207175230 | - | 98, 420/504 | 0 | 60-108 | GST, B3 | N0 |
| [H3-13-8](certificates/H3-13-8.json) | 2376/23 | 959563939264521062903990/10000002804408492692997 | 95 | 8 | 1690036060190594191769102/230000064501395331938931 | - | 112, 497/616 | 0 | 54-95 | GST, B3 | N0 |
| [H3-13-8-cut](certificates/H3-13-8-cut.json) | 2376/23 | 479743352745733821719247/5000004548167570636990 | 95 | 8 | 845913693294269933945559/115000104607854124650770 | - | 112, 497/616 | 0 | 54-95 | GST, B3 | N0 |
| [H3-14-9](certificates/H3-14-9.json) | 81 | 23228179462004541729223/370369757433734593660 | 62 | 19 | 6771770890127960357237/370369757433734593660 | - | 128, 582/744 | 0 | 36-62 | GST, B3 | N0 |
| [H3-14-9-cut](certificates/H3-14-9-cut.json) | 81 | 627162180375540016357781/9999983861173972159900 | 62 | 19 | 182836512379551728594119/9999983861173972159900 | - | 128, 582/744 | 0 | 36-62 | GST, B3 | N0 |

### Quaternary Hamming

| Certificate | L | B | U | G | L - B | Witness | PSD | Min slack | Brouwer | Sources | Tag |
|---|---:|---:|---:|---:|---:|---|---|---:|---:|---|---|
| [H4-6-4](certificates/H4-6-4.json) | 64 | 64 | 64 | 0 | 0 | hexacode | 32, 4/100 | 0 | 64 | GST, B4 | N0 |
| [H4-7-4](certificates/H4-7-4.json) | 896/5 | 849711920355471221504435/5000000001159831593521 | 169 | 10 | 231440399261853000272641/25000000005799157967605 | - | 40, 120/140 | 422/8505000001972873540579221 | 128-155 | GST, B4, LPS | N0 |
| [H4-7-4-cut](certificates/H4-7-4-cut.json) | 896/5 | 277933612707241627968782/1666666664553729480931 | 166 | 13 | 103665267903933475070266/8333333322768647404655 | - | 40, 120/140 | 5/104999999866884957298653 | 128-155 | GST, B4, LPS | N0 |
| [H4-8-4](certificates/H4-8-4.json) | 3072/5 | 6119966258401595841924199/9999999609178758170952 | 611 | 3 | 120167507389165891543549/49999998045893790854760 | - | 50, 170/190 | 319/5039999803026094118159808 | 352-596 | GST, B4 | N0 |
| [H4-8-5](certificates/H4-8-5.json) | 160 | 1477990489108455722319929/9999999878050834914579 | 147 | 13 | 122009491379677864012711/9999999878050834914579 | - | 50, 155/190 | 0 | 76-128 | GST, B4 | N0 |
| [H4-9-5](certificates/H4-9-5.json) | 3072/5 | 5796101796321404399021003/9999999979923116946994 | 579 | 35 | 1739490956716793266060553/49999999899615584734970 | - | 60, 215/250 | 0 | 256-512 | GST, B4 | N0 |
| [H4-10-5](certificates/H4-10-5.json) | 45056/21 | 20453023486940523547574558/9999999973606527698953 | 2045 | 100 | 21046505585064717504960650/209999999445737081678013 | - | 72, 287/322 | 61/5669999985034901205306351 | 1024-2045 | GST, B4, K26 | N0 |
| [H4-10-5-cut](certificates/H4-10-5-cut.json) | 45056/21 | 10220541865908987474529102/4999999389151742917727 | 2044 | 101 | 10648593293532191935996570/104999987172186601272267 | - | 72, 287/322 | 13361/2624399679377966822656547760 | 1024-2045 | GST, B4, K26 | N0 |
| [H4-9-6](certificates/H4-9-6.json) | 128 | 128 | 128 | 0 | 0 | - | 60, 6/250 | 0 | 76-120 | GST, B4, P | N0 |
| [H4-9-6-cut](certificates/H4-9-6-cut.json) | 128 | 418274280340965443992079/3333335328896885887135 | 125 | 3 | 8392641757835949561201/3333335328896885887135 | - | 60, 195/250 | 5711/787320471344128858997738460 | 76-120 | GST, B4, P | N0 |
| [H4-10-6](certificates/H4-10-6.json) | 512 | 4968008097808223016521802/9999993550120846764139 | 496 | 16 | 151988599853650526717366/9999993550120846764139 | - | 72, 266/322 | 0 | 256-480 | GST, B4, P | N0 |
| [H4-10-6-cut](certificates/H4-10-6-cut.json) | 512 | 4929727690091583198051299/10000271658586720927783 | 492 | 20 | 190411399104817916973597/10000271658586720927783 | - | 72, 266/322 | 48119/590506041167887284064658367 | 256-480 | GST, B4, P | N0 |
| [H4-11-6](certificates/H4-11-6.json) | 2048 | 8903913871132052638957155/4999999981455883943527 | 1780 | 268 | 1336086090889597677386141/4999999981455883943527 | - | 84, 350/406 | 0 | 1024-1780 | GST, B4, K26 | N0 |
| [H4-11-6-cut](certificates/H4-11-6-cut.json) | 2048 | 17602745205835411647856623/9999999955857031612436 | 1760 | 288 | 2877254703759789094412305/9999999955857031612436 | - | 84, 350/406 | 175885/3367979985132736533005219928 | 1024-1780 | GST, B4, K26 | N0 |
| [H4-10-7](certificates/H4-10-7.json) | 112 | 530366130598453982749203/4999999934359877088962 | 106 | 6 | 29633862049852251214541/4999999934359877088962 | - | 72, 241/322 | 0 | 48-80 | GST, B4 | N0 |
| [H4-10-7-cut](certificates/H4-10-7-cut.json) | 112 | 832000010228249443596431/9999999983163269086029 | 83 | 29 | 287999987886036694038817/9999999983163269086029 | - | 72, 241/322 | 2615/65609999889534208473436269 | 48-80 | GST, B4 | N0 |
