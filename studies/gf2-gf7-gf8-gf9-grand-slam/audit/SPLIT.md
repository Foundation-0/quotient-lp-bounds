# Splitting at a minimum word

This test applies to any linear code of dimension at least two over the fields used here. A record `["split",ex,off,co]` excludes dimension $k$ at $(n,d)$.

Choose a shortest nonzero word of weight $e\ge d$. Replace $e-d$ of its nonzero coordinates by zero throughout the code. Every nonzero word loses at most $e-d$ positions and so has weight at least $d$. The map is linear and injective and there is now a word $v$ of weight exactly $d$. For a binary target of even distance, puncture one position in the support of $v$ and append overall parity. This preserves dimension, restores even minimum distance at least $d$ and returns $v$ to weight $d$. It then suffices to try only even weights $d-b_a+t$ and we use no outside weight exclusions in this case. Work in the resulting code $C$. Its two coordinate blocks are the support of $v$ and its complement of length $m=n-d$.

For any word $z$ independent of $v$, all the $q$ words $z+av$ have the same outside weight $t$. In each inside coordinate exactly one value of $a$ gives zero. If the inside weights are $d-b_a$, then
$$
\sum_a b_a=d,\qquad 0\le b_a\le \min(d,t).
$$
The upper bound follows from minimum distance. In particular $t\ge \lceil d/q\rceil$, projection onto the outside coordinates has kernel exactly the span of $v$, and the outside code has dimension $k-1$. Its nonzero weights can omit the list `off` when separately excluded there. Similarly each $d-b_a+t$ must avoid the weights in `ex`, separately excluded for $C$. These lists use only proved residual exclusions. In general, at a support of size $w$ the same calculation gives $t\ge d-\lfloor(q-1)w/q\rfloor$, and the kernel argument requires $(q-1)w<qd$.

For a nontrivial additive character $\chi$ of the field, summing $\chi(c\cdot u)$ over $c\in C$ gives $q^k$ for $u\in C^\perp$ and zero otherwise. Indeed the functional is zero or onto, and translation multiplying the sum by a phase different from one forces vanishing in the latter case. One can take any nonzero prime-field linear coordinate and exponentiate it by a primitive root of unity of order equal to the characteristic. Summing first over all $u$ of fixed inside and outside weights $(i,j)$ amounts to multiplying the coefficients
$$
K_i(x;d)K_j(t;m),\qquad
K_i(x;d)=[X^i](1+(q-1)X)^{d-x}(1-X)^x,
$$
where $x,t$ are the weights of $c$. A zero coordinate contributes $q-1$ and a nonzero coordinate contributes $-1$ when summing over nonzero multipliers, by the same translation identity. Thus these products sum over $C$ to $q^k$ times the number of dual words of split weight $(i,j)$.

Let $P$ be the sum of those products with nonnegative coefficients in `co`. Its total is nonnegative. The span of $v$ contributes $P(0,0)+(q-1)P(d,0)$. Each of its $q^{k-1}-1$ other cosets contributes at most
$$
V=\max_{t,(b_a)}\sum_a P(d-b_a,t)
$$
over the allowed tuples above. Equivalently the cosets partition into sets of $q-1$ with identical weights, indexed by projective lines through the center. An empty set of tuples, or
$$
P(0,0)+(q-1)P(d,0)+(q^{k-1}-1)V<0
$$
is a contradiction. The search generates candidate maximizing tuples numerically and retests the strict inequality with integer arithmetic. The test program [split.py](split.py) enumerates small codes directly and compares every split coefficient to the corresponding count in an explicitly generated dual. It checks the coset partition, sums of deficits, distance normalization and residual projection independently.

## Iterating integral zeros

For every split other than $(0,0)$, multiplying a nonzero dual word by nonzero field elements gives exactly $q-1$ different words of the same split weight. Thus $B_{ij}$, the dual count there, is either zero or at least $q-1$. Let $U=P(0,0)+(q-1)P(d,0)+(q^{k-1}-1)V$. Negative coefficients are allowed only on previously proved zero counts. Then
$$
q^k c_{ij}B_{ij}\le q^k\sum_{r,s}c_{rs}B_{rs}\le U
$$
whenever $c_{ij}>0$. If $0\le U<q^k(q-1)c_{ij}$, that split weight is excluded. Store successive coefficient lists, with distinct order pairs within a list. Apply every such zero deduction after each list. A final strict $U<0$ excludes the code. This applies only if all polynomials refer to the same minimum word of the same normalized code.

## Splitting a shortest dual word

To exclude $[n,k,d]_q$, consider the dual $D$ of dimension $h=n-k\ge2$. Let $w$ be its actual minimum. In each nonzero coordinate the symbol map on $D$ is onto, so the total weight of all words is at most $n(q-1)q^{h-1}$. Hence $(q^h-1)w\le n(q-1)q^{h-1}$. Outside a word of weight $w$ the projected code has length $n-w$, dimension $h-1$ by the argument above and dual distance at least $d$ because every such dual word extends by zeros to the original primal code. Consequently
$$
\sum_{i=0}^{\lfloor(d-1)/2\rfloor}\binom{n-w}{i}(q-1)^i\le q^{h-1}
$$
by counting disjoint Hamming balls, also when the projected dual is zero. More generally, outside a word of weight $t$ in this projection the next projection has dimension at most $h-2$ and the same argument bounds the radius sum at $n-w-t$ by $q^{h-2}$.

For every surviving $w$, the preceding coset argument applies to $D$ with center weight $w$ and dimension $h$. Here $P$ may have either sign of coefficient for $0<i+j<d$, since each such split count in the primal is zero. The exact contradiction test is now
$$
P(0,0)+(q-1)P(w,0)+(q^{h-1}-1)V<0,
$$
with $V$ evaluated at this $w$ using $b_a\le t$ and $\sum b_a=w$. No coordinate modifications are made to $D$.

## Eight short proofs of dimension at most four

Set $k=5$, with both exclusion lists empty. Use the indicated six coefficients in order $(0,1),(0,2),(0,3),(2,0),(2,1),(3,0)$. Write $C_0=P(0,0)+(q-1)P(d,0)$. Each $V_t$ is the maximum over the $q$ deficits for that $t$, starting at $\lceil d/q\rceil$ and ending at $n-d$. To recompute one entry, start with $F_0(0)=0$ and other values unavailable, then set
$$
F_j(s)=\max_{0\le b\le\min(t,s)} \{F_{j-1}(s-b)+P(d-b,t)\}.
$$
Skip unavailable terms. This maximizes exactly over the $j$-term lists of allowed deficits summing to $s$, by choosing the last element. Use $V_t=F_q(d)$. Thus the negative last column proves all eight exclusions independently of other bounds and constructions.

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

## A four-general set in $\mathrm{PG}(5,9)$ has at most 127 points

A set of 128 points with no four coplanar would give a $6\times128$ matrix whose every four columns are independent, by choosing nonzero representatives. Its kernel has dimension at least 122 and minimum distance at least five. Taking a 122-dimensional subspace suffices. Equivalently $k_9(128,5)\le121$ excludes such a set. Puncturing a putative $[129,122,6]_9$ gives the same contradiction.

Use the shortest dual word argument for $n=128$, $h=6$, $d=5$. The projected packing test forces $128-w\le43$, since $1+8\cdot44+64\binom{44}{2}=60897>9^5$. The mean weight test gives $w\le113$. The following compact alternative to the stored dual split rays covers all 29 branches. In each row, negate the listed coefficients in order $(0,1),(0,2),(0,3),(0,4),(2,0),(2,1),(2,2),(3,0),(3,1),(4,0)$ and use the two Krawtchouk blocks of lengths $w,128-w$. In these degrees the total over the dual code is identically zero. The last column is the largest value of $P(0,0)+8P(w,0)+59048\max_t F_9(w)$ within the specified range, using the preceding recurrence with center $w$.

| $w$ | Negated coefficients | Largest upper estimate |
|---:|---|---:|
| 85–92 | 10677,2737,110,14,1785,38,6,39,5,5 | -2963605320 |
| 93–96 | 28050,6611,213,27,5841,135,19,139,17,18 | -457312392 |
| 97–99 | 127609,32068,980,147,29802,658,87,689,86,90 | -10613411856 |
| 100–101 | 200699,49345,1931,200,42328,990,132,898,131,130 | -5593912488 |
| 102 | 470022,94006,2693,292,105670,2427,298,2880,295,329 | -4712018832 |
| 103 | 146136,26318,937,111,34592,753,86,983,89,113 | -4567999536 |
| 104–105 | 252071,52576,1670,130,66284,1481,163,1606,169,212 | -17725640832 |
| 106 | 12270,3531,107,16,4515,81,11,99,12,15 | -1139703048 |
| 107–108 | 24651,5842,163,26,6383,135,17,143,18,19 | -157804200 |
| 109–110 | 459134,106317,4925,522,98225,2265,305,2290,292,299 | -4057733232 |
| 111–113 | 0,1716,0,0,140,0,2,0,8,3 | -1791138096 |

Run `python3 -I -B -W error audit/split_examples.py` to read both tables directly and recompute every entry. It evaluates Krawtchouk polynomials by the binomial formula and combines lists of deficits by repeated squaring in the max-plus semiring.
