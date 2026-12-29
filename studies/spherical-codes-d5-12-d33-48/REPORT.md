# Exact spherical codes and two-point bounds in dimensions 5 to 12 and 33 to 48

**279 strict table improvements in dimensions 5 through 12.** All eight dimensions have a gain. The largest is [316 points in dimension 11](codes/d11-n0316.json). The maximum cosine ceiling falls from **0.459054941208 to 0.458504915837**. At this new cap the verified size interval is $316\le A(11,0.458504915837)\le631$. These bounds leave a gap of 315 points.

**114 exact constructions in dimensions 33 through 48.** None of the seven [Cohn snapshots](prior_art/sources.csv) contains a row in these dimensions. The table lists two higher exceptions in dimensions 52 and 64. Its [upload rule](prior_art/rules.html) stops at 32. 

The high-dimensional scorecard therefore uses embedded codes and published constructions. It carries **zero same-dimension table wins**. One example gives $320\le A(48,1/12)\le401$ with equal-norm integer coordinates.

**44 exact kissing LP floors, 5 through 48.** The all-degree two-point LP has the certified integer floors below. They coincide with published kissing numbers at 8 and 24. Stronger published bounds apply in the other 42 dimensions. No constructive record in dimensions 13 through 32 is included here.

[Full comparisons](comparisons.csv) · [Credits](prior_art/credits.csv) · [Lifts](lifts/README.md) · [LP bounds](certificates/bounds.csv) · [Energy](certificates/energy.csv) · [Verifier](verify_spherical.py) · [R4](R4.txt) · [Staging](STAGING.md) · [Hashes](SHA256SUMS)

## Law 4 and scope

| Class | Result and evidence |
|---|---|
| N0 | Four exact low-dimensional controls, established support and sign constructions, the classical LP method and the known two-point kissing floors. The 114 high-dimensional constructions are benchmarked separately and receive no priority credit. For some variants, including the two-shell augmentations, priority remains unresolved. |
| N1 | 279 distinct rational witnesses beat all seven dated table snapshots and the located comparable source scores. These are incremental improvements within the documented search. 278 use explicit benchmarks and one inherits its benchmark from a larger size. |
| N2 | None. The search establishes neither global priority nor a new unrestricted kissing number. No files were submitted to the table. |

Let $A(d,c)$ denote the largest size of a unit code in $\mathbb R^d$ with every off-diagonal product at most $c$. A construction gives a lower bound on $A$ and an upper bound on the best achievable maximum cosine for its size. A dual gives an upper bound on $A$. 

In the scorecards the LP column uses the stated new cap, including upward rounding where indicated. It gives the smaller of two certified integer upper bounds when both are available.

## Low-dimensional results

The verifier checked 88,928 points and 15,195,520 unordered pairs for the 279 improvements alone. A tick is $10^{-12}$. Of these gains, 64 are one tick, 215 reach at least two ticks, 29 reach at least 100 ticks and eight exceed a million ticks. The ceilings increase strictly with size in each dimension. No larger listed improvement supplies the smaller ceiling by monotonicity alone.

| d | Seed files | Wins | One tick | Best size | Largest drop | Pairs |
|---:|---:|---:|---:|---:|---:|---:|
| 5 | 204 | 36 | 9 | [321](codes/d05-n0321.json) | 5,152 | 2,216,779 |
| 6 | 170 | 4 | 0 | [245](codes/d06-n0245.json) | 64 | 145,370 |
| 7 | 181 | 23 | 7 | [430](codes/d07-n0430.json) | 37,683 | 1,446,438 |
| 8 | 190 | 32 | 14 | [454](codes/d08-n0454.json) | 37,683 | 1,743,830 |
| 9 | 131 | 30 | 10 | [357](codes/d09-n0357.json) | 37,683 | 1,467,333 |
| 10 | 231 | 53 | 10 | [355](codes/d10-n0355.json) | 367,261 | 2,953,469 |
| 11 | 270 | 71 | 12 | [316](codes/d11-n0316.json) | 550,025,371 | 3,773,300 |
| 12 | 186 | 30 | 2 | [372](codes/d12-n0372.json) | 375,340 | 1,449,001 |

### Eleven largest gains

| d | N | Source size | Old ceiling | New ceiling | Drop in ticks | Pair | LP upper |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 11 | [316](codes/d11-n0316.json) | 316 | 0.459054941208 | 0.458504915837 | 550,025,371 | 140 / 149 | 631 |
| 11 | [317](codes/d11-n0317.json) | 317 | 0.459087519924 | 0.458579796220 | 507,723,704 | 129 / 152 | 631 |
| 11 | [318](codes/d11-n0318.json) | 318 | 0.459137569789 | 0.458691448906 | 446,120,883 | 44 / 101 | 632 |
| 11 | [319](codes/d11-n0319.json) | 319 | 0.459143601919 | 0.458724426329 | 419,175,590 | 212 / 221 | 632 |
| 11 | [321](codes/d11-n0321.json) | 321 | 0.459230449993 | 0.458878435844 | 352,014,149 | 49 / 251 | 633 |
| 11 | [320](codes/d11-n0320.json) | 320 | 0.459148505846 | 0.458877413636 | 271,092,210 | 114 / 226 | 633 |
| 11 | [325](codes/d11-n0325.json) | 326 | 0.460710983803 | 0.460572374881 | 138,608,922 | 78 / 324 | 643 |
| 11 | [326](codes/d11-n0326.json) | 326 | 0.460710983803 | 0.460683764391 | 27,219,412 | 187 / 211 | 643 |
| 11 | [376](codes/d11-n0376.json) | 376 | 0.478958005403 | 0.478957485950 | 519,453 | 24 / 375 | 759 |
| 12 | [372](codes/d12-n0372.json) | 372 | 0.442178878207 | 0.442178502867 | 375,340 | 286 / 372 | 794 |
| 10 | [355](codes/d10-n0355.json) | 355 | 0.497834950700 | 0.497834583439 | 367,261 | 169 / 196 | 585 |

The 316-point maximum is in $[0.458504915836954658766692, 0.458504915836954658766693]$. Its attaining pair is 140 and 149, with numbering starting at one. The narrowest clearance below a new ceiling occurs at [408 points in dimension 11](codes/d11-n0408.json) and exceeds $1.9107\times10^{-15}$. The integer directions in the certificates preserve such clearances.

### Baselines and prior art

Cite Henry Cohn, [Table of spherical codes, DSpace@MIT](https://dspace.mit.edu/handle/1721.1/153543). The [live site](https://spherical-codes.org/) describes its upward rounding. We saved complete plain and HTML bodies on 2026-12-29. The following times are UTC response dates. 

[The pin ledger](prior_art/sources.csv) includes separate completion timestamps, all HTML hashes and the upload rule. Both formats agree on the explicit rows from dimension 5 upward within every snapshot.

| Plain snapshot | UTC | Rows in 5 to 12 | SHA-256 |
|---:|---:|---:|---:|
| [plain.txt](prior_art/plain.txt) | 19:20:55 | 6111 | `ea8540413a8dbda86efd1ce244281e2003e93df4a90bc20dd77d448ce9ae101b` |
| [next-plain.txt](prior_art/next-plain.txt) | 19:26:45 | 6112 | `56e14bf39f3274c687bb57a72509c9092b08ba1f9f5cdb416eabdf60dc3825fc` |
| [third-plain.txt](prior_art/third-plain.txt) | 19:28:59 | 6112 | `dab2ec5e3bc5fa6832d6b712ef5bb7f5b8e6f2ea450b09764d666894165e3092` |
| [release-plain.txt](prior_art/release-plain.txt) | 19:33:32 | 6112 | `2796dfe278e715dd779cafd1f7a3e2956e1d0a31729ed7cc592973bb35a8e702` |
| [closing-plain.txt](prior_art/closing-plain.txt) | 19:37:57 | 6112 | `a6353be0b834d7cea4b1e8c552d26ce127c8c9069341ea1106a0cea7418505b4` |
| [post-plain.txt](prior_art/post-plain.txt) | 19:44:20 | 6112 | `78d480e4525eb7aad5c437fe712f2a61c78b15026ea87b585f3cc256d5de9fd7` |
| [final-plain.txt](prior_art/final-plain.txt) | 19:45:30 | 6112 | `78d480e4525eb7aad5c437fe712f2a61c78b15026ea87b585f3cc256d5de9fd7` |

For each low-dimensional target, take the smallest published ceiling at any size $M\ge N$ over every snapshot. Deletion proves its applicability at $N$. If that ceiling is $C/T$, with $T=10^{12}$, the check is $T\max t_{ij}\le C-1$. At $(11,325)$ the source is $(11,326)$. 

For each row the verifier also exhibits a pair from the pinned public source whose normalized product exceeds the new maximum. For positive raw dot product $p$ and squared norms $a,b$ the check is $p^2>ab(\max t_{ij})^2$. 

A later check of the live table eliminated five provisional wins in dimension 7 at sizes 388, 395, 398, 399 and 404. The last two snapshots agree. In all, 24 low-dimensional outputs failed an updated comparison and were discarded.

The [literature review](prior_art/literature/README.md) documents searches of the site, arXiv, Zenodo, GitHub, code tables and lattice catalogues. [Screen one](prior_art/literature/history.csv) and [screen two](prior_art/literature/additional.csv) propagate 12,928 historical inputs from ten sources, including Meadows's December 29 release and 139 Sloane files. 

No screened score cleared the first pin by a full tick. The offline verifier checks each new maximum against both minima where available. The screens use reported numerical scores and selected exact pairs. 

Historical files were not all reoptimized or reevaluated pair by pair. Later uploads, unindexed records and unpublished work remain outside the claim.

### Generation and rational certification

Earlier search stages supplied the stereographic method, table convention and sparse contact search. The [C11 kernel](search/contact.c) and [search driver](search/refine.py) fit a scaled squared hinge loss over nearly active pairs. L-BFGS-B proposes displacements. 

Public starting coordinates for the 279 wins are credited to Joseph Ryan Crawford in 259 cases and Henry Cohn in 20, counting descendant sizes by their starting file. The six sizes 316 through 321 in dimension 11 descend from Crawford's 321-point seed. The 325-point case descends from his 326-point seed. [Search notes](search/README.md)

All numerical work ends before acceptance. For a rationalized direction let $g=10^{18}$ and let $p$ be an integer approximation to the stereographic coordinates times $g$, with a zero at the pole coordinate. Use ordinary numerators $2gp_j$, pole numerator $\pm(g^2-\|p\|^2)$ and denominator $g^2+\|p\|^2$. This identity gives norm one. 

Cancel the common factor. A certificate row $[h,v_1,\ldots,v_d]$ means $v/h$ with squared norm $R$. For the Schläfli control only, multiply the first five coordinates by $\sqrt3$. 

For an integer realization of rational rows with one common squared norm, multiply the whole code by $H=\mathrm{lcm}_i(h_i)$. The integer vectors $(H/h_i)v_i$ have squared norm $RH^2$. Pair comparisons cancel $H^2$.

[Explicit codes](codes/) store the exact reduced maximum, an attaining pair, benchmark and energy numerator. The verifier checks every pair and confirms that the reported maximizing pair attains the bound. For the four controls, the table ceilings agree. 

The 40 roots of $D_5$ have cosine $1/2$. The 27 Schläfli points have cosine $1/4$. The 56 signed Walsh images of two-subsets have cosine $1/3$. The 240 roots of $E_8$ have cosine $1/2$. The last three match their LP bounds. The $D_5$ construction leaves the published interval 40 through 43 open.

## Dimensions 33 through 48

For $N\le1024$, embed a published $(k,M)$ code, $3\le k\le32$, and adjoin up to $2(d-k)$ signed perpendicular axes. Minimize the published ceiling over $M+2(d-k)\ge N$ and all pins. This is one explicit family of comparisons. 

For larger codes the lift ledger tests a 1,024-point subset. These comparisons do not imply a same-dimension table record. All 75 full coordinate files clear this comparison. Of 39 structured constructions, all 39 beat direct embedding from dimension 32 and 37 beat the comparison with axes. The two exceptions are $(35,128)$ and $(42,256)$.

The [extension search](search/extend.py) grew 32-dimensional starting sizes 80, 98, 128 and 160 by two poles per step, then optimized every direction. This yields 63 files. 

For the [320-point construction](codes/d48-n0320.json) the sign graph of the [Cameron, Goethals and Seidel seed](prior_art/52-325.csv) gives a five-clique in the negative relation. Take its first vertex and group its 64 other neighbors outside the clique into 16 tetrahedra. 

Place each tetrahedron on its own triple of coordinates with even sign patterns scaled by four. For each of the 256 remaining vertices, concatenate the negatives of the unscaled patterns of its unique neighbors in those tetrahedra. All 320 rows have squared norm 48. The maximum raw dot product is 4. The certificate tests the resulting integers directly. 

[Projection and optimization](search/project.py) produced another 11 wins over the embedding benchmark in dimensions 37 through 47. The four lower projections failed the benchmark.

The [C11 orbit search](lifts/orbit.c) and published incidence data yield 16 packings of five-subsets with pairwise intersections at most one. Place all 16 even sign patterns on each block. Distinct signs on a block differ at least twice, so all dot products are at most one for squared norm five. 

The verifier enumerates the inner orbit and forbids repeated coordinate pairs across blocks. The 21 binary lifts use XOR translation, which acts by simultaneous sign changes, reducing all pairs to nonzero weights. 

Two splices add odd-parity dense rows to 99 signed blocks. Their squared norms after scaling are 45 and 49. The 46-dimensional sparse scale is $7\sqrt5/5$. [Construction details](lifts/README.md) · [Lift comparisons](lifts/comparisons.csv)

In the table below, “At 1/5” is the largest explicit lift size here at that cap in the given dimension. The LP column applies to $1/5$. The 320-point column is a separate comparison. The 46-dimensional splice also yields 1,650 points in dimension 47 by adding two poles. This consequence is outside the 397 counted constructions.

| d | Coordinate files | Lifts | At 1/5 | LP upper | 320-point cap |
|---:|---:|---:|---:|---:|---:|
| 33 | 3 | 1 | 768 | 1914 | n/a |
| 34 | 4 | 1 | 832 | 2139 | n/a |
| 35 | 4 | 3 | 896 | 2387 | n/a |
| 36 | 4 | 2 | 912 | 2660 | n/a |
| 37 | 5 | 3 | 1040 | 2960 | 0.154480257664 |
| 38 | 5 | 2 | 1072 | 3289 | 0.150047539538 |
| 39 | 5 | 2 | 1120 | 3652 | 0.145561657134 |
| 40 | 5 | 2 | 1152 | 4050 | 0.141298032626 |
| 41 | 5 | 2 | 1312 | 4489 | 0.137066076552 |
| 42 | 5 | 3 | 1344 | 4972 | 0.132385959093 |
| 43 | 5 | 2 | 1376 | 5504 | 0.128176810323 |
| 44 | 5 | 3 | 1408 | 6090 | 0.123245462318 |
| 45 | 5 | 5 | 1616 | 6737 | 0.116189080008 |
| 46 | 5 | 4 | 1648 | 7452 | 0.108720359651 |
| 47 | 5 | 2 | 1648 | 8243 | 0.104659236798 |
| 48 | 5 | 2 | 1680 | 9120 | 1/12 |

### Published shells

The [lattice review](prior_art/literature/README.md) records Barnes–Wall, Leech, laminated and extremal examples, including all four cited 48-dimensional lattices with 52,416,000 minimal vectors apiece. The names K36 and K40 alone did not identify unique catalogue entries. The review distinguishes KP36, L40, and the extremal even unimodular case. 

These are literature comparisons. We did not enumerate or certify these large shells. Likewise the named coding families are sources of constructions and comparisons, without an exhaustive search over all lifts.

## Upper bounds

The verifier checks **1,057 exact duals at 551 dimension and cap pairs**. The [square family](certificates/squares.json) has 551 certificates. The [kissing](certificates/kissing.json) and [additional](certificates/additional.json) duals have 44 and 462. 

At 273 caps, the exchange search lowers the certified integer floor of the square family. This is an internal method comparison. It includes 42 of the 44 kissing cases. For example, at $(5,1/3)$ the upper bound goes from 25 to 24. The witness and dual ledgers contain no new equality between an improved code and its upper bound.

For $P_k=P_k^{(d)}$ normalized at 1, the verifier starts with $1,t$ and uses
$$
(k+d-2)P_{k+1}=(2k+d-2)tP_k-kP_{k-1}.
$$
If $f=\sum a_k P_k$ with $a_0>0$, $a_k\ge0$ and $f\le0$ on $[-1,c]$, the addition theorem gives $a_0 N^2\le\sum_{ij}f(t_{ij})\le Nf(1)$. The integer upper bound is $\lfloor\sum_k a_k/a_0\rfloor$.

The [square generator](lp/squares.py) uses the even sphere moments $m_{2j+2}/m_{2j}=(2j+1)/(d+2j)$ and zero odd moments. For degree $2r+1+e$ with $e\in\{0,1\}$, it solves for $q$ of degree $r$ orthogonal to all lower degrees with signed weight $(t-c)(1-t)(1+t)^e$ times the sphere measure. 

Acceptance uses the identity $f=K(t-c)(1+t)^e q(t)^2$ with $K>0$. This proves the interval sign even at double roots. For $e=0$, write $c-t=((c-t)^2+(1+t)(c-t))/(1+c)$ to obtain the interval sum of squares explicitly.

For the other duals the verifier substitutes $t=(a+by)/(1+y)$ on each interval $[a,b]$, clears $(1+y)^n$ and divides coefficient $j$ by $\binom nj$. Nonpositive Bernstein coefficients prove the sign throughout. Otherwise exact midpoint subdivision continues, with a hard failure on an inconclusive interval. There is no numerical root test.

### All-degree checks and kissing scorecard

At 395 caps, including all 44 kissing cases, rational measures also constrain the infimum over all two-point LP degrees. Add a unit mass at 1 to positive weights on $[-1,c]$. Nonnegative Gegenbauer moments imply the total mass lower-bounds every feasible LP objective. 

The verifier checks degrees 1 through 31 and bounds every remaining degree with the 32nd absolute moment in the Laplace integral. At 8 and 24, symmetry handles odd degrees for the kissing measures. The [derivation](lp/README.md) proves the tail inequality. The lower and upper endpoints differ by less than $10^{-18}$ and certify the same floor. A measure certifies a limitation of the LP. It supplies no spherical code.

The public columns transcribe [Henry Cohn's separate kissing table](https://dspace.mit.edu/handle/1721.1/153312), [pinned here](prior_art/literature/kissing.html). Published unrestricted proofs were not rerun. 

[Kuklin, equation (1.4)](https://www.mathnet.ru/eng/timm881) reports earlier solutions of the two-point LP by Shtrom. The sharp 8 and 24 cases go back to Levenshtein and Odlyzko and Sloane. [Further references](prior_art/literature/README.md)

| d | Public lower | Public upper | Square at 1/2 | LP at 1/2 | LP at 1/3 | LP at 1/5 |
|---:|---:|---:|---:|---:|---:|---:|
| 5 | 40 | 43 | 48 | 46 | 24 | 16 |
| 6 | 72 | 76 | 84 | 82 | 37 | 21 |
| 7 | 126 | 132 | 142 | 140 | 56 | 28 |
| 8 | 240 | 240 | 240 | 240 | 78 | 35 |
| 9 | 306 | 360 | 384 | 380 | 108 | 45 |
| 10 | 510 | 547 | 605 | 595 | 146 | 56 |
| 11 | 604 | 858 | 945 | 915 | 194 | 69 |
| 12 | 841 | 1,336 | 1,478 | 1,416 | 257 | 84 |
| 13 | 1,154 | 2,031 | 2,328 | 2,233 | 338 | 104 |
| 14 | 1,932 | 3,102 | 3,546 | 3,492 | 441 | 123 |
| 15 | 2,564 | 4,714 | 5,460 | 5,431 | 576 | 146 |
| 16 | 4,320 | 7,117 | 8,364 | 8,313 | 752 | 173 |
| 17 | 5,730 | 10,824 | 12,373 | 12,218 | 986 | 204 |
| 18 | 8,358 | 16,292 | 18,199 | 17,877 | 1,303 | 240 |
| 19 | 12,460 | 24,305 | 26,771 | 25,900 | 1,662 | 282 |
| 20 | 19,448 | 36,098 | 39,655 | 37,974 | 2,120 | 332 |
| 21 | 31,560 | 53,414 | 59,693 | 56,851 | 2,718 | 392 |
| 22 | 49,896 | 80,619 | 88,391 | 86,537 | 3,513 | 464 |
| 23 | 93,150 | 122,065 | 130,340 | 128,095 | 4,600 | 552 |
| 24 | 196,560 | 196,560 | 196,560 | 196,560 | 5,752 | 633 |
| 25 | 197,601 | 264,257 | 282,687 | 278,364 | 7,150 | 725 |
| 26 | 201,236 | 366,056 | 403,767 | 396,976 | 8,842 | 826 |
| 27 | 210,108 | 519,748 | 575,641 | 560,690 | 10,893 | 939 |
| 28 | 225,072 | 749,102 | 823,484 | 790,708 | 13,377 | 1,064 |
| 29 | 232,936 | 1,072,936 | 1,189,516 | 1,130,873 | 16,393 | 1,202 |
| 30 | 249,860 | 1,534,631 | 1,749,877 | 1,653,914 | 20,064 | 1,354 |
| 31 | 277,618 | 2,209,175 | 2,544,312 | 2,438,559 | 24,552 | 1,523 |
| 32 | 431,848 | 3,156,517 | 3,675,672 | 3,522,526 | 30,065 | 1,709 |
| 33 | 442,810 | 4,486,196 | 5,435,486 | 5,218,244 | 36,890 | 1,914 |
| 34 | 457,348 | 6,401,118 | 7,708,395 | 7,519,512 | 45,412 | 2,139 |
| 35 | 486,996 | 9,108,359 | 10,814,753 | 10,510,137 | 56,183 | 2,387 |
| 36 | 547,416 | 12,912,106 | 15,139,956 | 14,712,728 | 69,998 | 2,660 |
| 37 | 601,356 | 18,292,870 | 21,249,596 | 20,307,210 | 88,066 | 2,960 |
| 38 | 775,548 | 26,041,731 | 30,064,145 | 28,368,884 | 111,917 | 3,289 |
| 39 | 1,016,212 | 37,253,746 | 43,178,460 | 40,378,936 | 137,057 | 3,652 |
| 40 | 1,355,696 | 53,013,286 | 63,102,780 | 58,577,700 | 168,862 | 4,050 |
| 41 | 1,460,172 | 75,150,848 | 89,333,061 | 83,058,041 | 209,797 | 4,489 |
| 42 | 1,994,419 | 106,220,635 | 128,850,876 | 118,523,067 | 263,662 | 4,972 |
| 43 | 2,947,230 | 150,915,410 | 185,798,334 | 173,139,805 | 333,066 | 5,504 |
| 44 | 4,940,980 | 212,696,746 | 258,337,380 | 245,781,827 | 403,949 | 6,090 |
| 45 | 7,672,846 | 304,894,000 | 357,539,235 | 341,653,123 | 487,568 | 6,737 |
| 46 | 13,387,797 | 428,863,107 | 494,750,448 | 473,143,583 | 586,233 | 7,452 |
| 47 | 23,766,960 | 598,416,566 | 687,679,671 | 646,517,419 | 702,744 | 8,243 |
| 48 | 52,416,000 | 834,570,813 | 965,383,821 | 895,493,993 | 840,517 | 9,120 |

## Universal energy upper bounds

The brief leaves the potential unspecified. For **any increasing convex function** $h$ of the inner product on $[-1,c]$, let $E_h=\sum_{i<j} h(t_{ij})$. This includes $h(t)=V(2-2t)$ for completely monotone potentials $V$ of squared distance that are finite on the interval. 

For every code with $N>d$ at cap $c$, [485 exact rows](certificates/energy.csv) specify a shift $0\le a\le c$ and weight $w$ giving
$$
E_h\le {N\choose2}\big[w h(-1)+(1-w)h(c)\big],\quad
w=\frac{(1-a)^2(N-d)/(d(N-1))-(c-a)^2}{(1+c)(1+2a-c)}.
$$

To prove it, let $G$ be the Gram matrix and $J$ the all-ones matrix. The matrix $G-aJ$ has at most $d$ positive eigenvalues, since it is nonpositive on the kernel of $G$. Their sum is at least the trace $N(1-a)$. 

Cauchy–Schwarz gives $\|G-aJ\|_F^2\ge N^2(1-a)^2/d$. Subtract the diagonal and use
$$
(t-a)^2\le(c-a)^2+(1+2a-c)(c-t),
$$


whose slack is $(t+1)(c-t)$. Thus the off-diagonal mean of $(c-t)/(1+c)$ is at least $w$. The chord of $h$ proves the claimed upper bound. 

The generator selects the best of 129 equally spaced rational shifts. The verifier checks the chosen weight exactly. At $N=2d$ and $c=0$ the orthoplex attains equality, with $w=1/(2d-1)$.

Each energy row also gives the exact right side for $h(t)=1/(2-2t)$, the inverse squared chordal distance. For instance, $N=320$, $d=48$, $c=1/12$ gives $w=33041/2438436$ and $E_h\le44686870/1617$. The independent witness calculation in [comparisons.csv](comparisons.csv) divides each pair's energy numerator by its denominator and rounds upward at scale $10^{12}$ before summation. 

Its column `energy_ticks` divided by $10^{12}$ bounds the energy of that construction and hence the minimum possible energy. The kissing energy rows are conditional on the listed public lower sizes. No local realization of those public lower sizes is needed for the inequality.

## Offline verification and required output

The [standalone verifier](verify_spherical.py) imports only the standard library. It shares no generator code. It rejects 31 adversarial changes, including a polynomial with correct endpoint signs and positive interior. 

In every mode it checks 358 explicit arrays containing 101,575 points and 16,432,753 unordered pairs, plus the 39 constructions verified by symmetry and exact block incidence. The proof reads no search logs. The [parity receipt](receipts/parity.txt) records exit status and stdout digests. The [offline rebuild](receipts/rebuild.txt) also matched every exported code and bound.

Run `CUDA_VISIBLE_DEVICES="" python3 -I -B verify_spherical.py --expect`. The complete required stdout is [R4.txt](R4.txt).

```text
PIN plain.txt low rows 6111 high rows 0
PIN next-plain.txt low rows 6112 high rows 0
PIN third-plain.txt low rows 6112 high rows 0
PIN release-plain.txt low rows 6112 high rows 0
PIN closing-plain.txt low rows 6112 high rows 0
PIN post-plain.txt low rows 6112 high rows 0
PIN final-plain.txt low rows 6112 high rows 0
REJECTED 31 mutations
TESTS code-R code-N code-d code-pair code-maximum code-energy_ticks code-baseline norm denominator type duplicate-vector same-norm-overlap overlapping-blocks inflated-distance binary-dependence splice-parity LP-floor LP-cap LP-constant LP-negative interior-positive wrong-endpoint false-square atom-support atom-weight atom-mass nonpositive-moment format-decimal format-boolean format-nan format-repeated-key
DUALS 1057 SQUARE 551 BERNSTEIN 506 STRONGER FLOORS 273
ALL-DEGREE BRACKETS 395 KISSING 44 WIDTH < 1/10^18
KISSING FLOORS 46 82 140 240 380 595 915 1416 2233 3492 5431 8313 12218 17877 25900 37974 56851 86537 128095 196560 278364 396976 560690 790708 1130873 1653914 2438559 3522526 5218244 7519512 10510137 14712728 20307210 28368884 40378936 58577700 83058041 118523067 173139805 245781827 341653123 473143583 646517419 895493993
LIFTS 39 direct embedding wins 39 with poles 37
SEEDS 1563 CODES 358 VECTORS 101575 PAIRS 16432753
CATEGORIES control=4 extended=63 projected=11 refined=279 tetrahedra=1
UNIVERSAL ENERGY 485 ORTHOPLEX EQUALITIES 44
PASS spherical codes
```

## Full low-dimensional scorecard

Size links open exact certificates. Source links go to the public site. The numbers here refer to the archived versions. The LP cap is the new twelve-place ceiling. The pair column gives the one-based indices of an attaining pair.

### Dimension 5

| d | N | Source size | Old ceiling | New ceiling | Drop in ticks | Pair | LP upper |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 5 | [175](codes/d05-n0175.json) | [175](https://spherical-codes.org/code/5/175) | 0.759998982120 | 0.759998982062 | 58 | 23 / 133 | 223 |
| 5 | [177](codes/d05-n0177.json) | [177](https://spherical-codes.org/code/5/177) | 0.761257652538 | 0.761257652537 | 1 | 1 / 31 | 225 |
| 5 | [198](codes/d05-n0198.json) | [198](https://spherical-codes.org/code/5/198) | 0.773500165095 | 0.773500165092 | 3 | 149 / 198 | 252 |
| 5 | [200](codes/d05-n0200.json) | [200](https://spherical-codes.org/code/5/200) | 0.774579185674 | 0.774579185672 | 2 | 102 / 119 | 254 |
| 5 | [227](codes/d05-n0227.json) | [227](https://spherical-codes.org/code/5/227) | 0.788371431853 | 0.788371431845 | 8 | 35 / 116 | 291 |
| 5 | [247](codes/d05-n0247.json) | [247](https://spherical-codes.org/code/5/247) | 0.796820239180 | 0.796820239174 | 6 | 204 / 232 | 315 |
| 5 | [252](codes/d05-n0252.json) | [252](https://spherical-codes.org/code/5/252) | 0.797938806374 | 0.797938806292 | 82 | 206 / 234 | 319 |
| 5 | [273](codes/d05-n0273.json) | [273](https://spherical-codes.org/code/5/273) | 0.805080935137 | 0.805080935076 | 61 | 201 / 267 | 342 |
| 5 | [296](codes/d05-n0296.json) | [296](https://spherical-codes.org/code/5/296) | 0.813826495112 | 0.813826495111 | 1 | 217 / 293 | 375 |
| 5 | [301](codes/d05-n0301.json) | [301](https://spherical-codes.org/code/5/301) | 0.815518494062 | 0.815518493999 | 63 | 186 / 190 | 382 |
| 5 | [306](codes/d05-n0306.json) | [306](https://spherical-codes.org/code/5/306) | 0.816594213217 | 0.816594213211 | 6 | 178 / 259 | 387 |
| 5 | [307](codes/d05-n0307.json) | [307](https://spherical-codes.org/code/5/307) | 0.816763259405 | 0.816763259397 | 8 | 137 / 157 | 388 |
| 5 | [309](codes/d05-n0309.json) | [309](https://spherical-codes.org/code/5/309) | 0.816988822696 | 0.816988822695 | 1 | 138 / 150 | 389 |
| 5 | [310](codes/d05-n0310.json) | [310](https://spherical-codes.org/code/5/310) | 0.817009064384 | 0.817009064383 | 1 | 201 / 205 | 389 |
| 5 | [315](codes/d05-n0315.json) | [315](https://spherical-codes.org/code/5/315) | 0.817893711247 | 0.817893711246 | 1 | 139 / 157 | 394 |
| 5 | [321](codes/d05-n0321.json) | [321](https://spherical-codes.org/code/5/321) | 0.820409356936 | 0.820409351784 | 5,152 | 151 / 282 | 407 |
| 5 | [358](codes/d05-n0358.json) | [358](https://spherical-codes.org/code/5/358) | 0.831018586640 | 0.831018586633 | 7 | 95 / 269 | 463 |
| 5 | [359](codes/d05-n0359.json) | [359](https://spherical-codes.org/code/5/359) | 0.831113411506 | 0.831113411499 | 7 | 108 / 354 | 463 |
| 5 | [366](codes/d05-n0366.json) | [366](https://spherical-codes.org/code/5/366) | 0.832153808862 | 0.832153808861 | 1 | 96 / 179 | 470 |
| 5 | [383](codes/d05-n0383.json) | [383](https://spherical-codes.org/code/5/383) | 0.836266953664 | 0.836266953659 | 5 | 241 / 278 | 494 |
| 5 | [386](codes/d05-n0386.json) | [386](https://spherical-codes.org/code/5/386) | 0.836861582365 | 0.836861582357 | 8 | 10 / 87 | 497 |
| 5 | [387](codes/d05-n0387.json) | [387](https://spherical-codes.org/code/5/387) | 0.836982173189 | 0.836982173181 | 8 | 131 / 172 | 498 |
| 5 | [389](codes/d05-n0389.json) | [389](https://spherical-codes.org/code/5/389) | 0.837135919222 | 0.837135919221 | 1 | 130 / 207 | 499 |
| 5 | [393](codes/d05-n0393.json) | [393](https://spherical-codes.org/code/5/393) | 0.837735942894 | 0.837735942888 | 6 | 358 / 385 | 502 |
| 5 | [394](codes/d05-n0394.json) | [394](https://spherical-codes.org/code/5/394) | 0.838069904203 | 0.838069904196 | 7 | 177 / 187 | 504 |
| 5 | [396](codes/d05-n0396.json) | [396](https://spherical-codes.org/code/5/396) | 0.838393970018 | 0.838393970010 | 8 | 264 / 290 | 506 |
| 5 | [399](codes/d05-n0399.json) | [399](https://spherical-codes.org/code/5/399) | 0.839021848454 | 0.839021848450 | 4 | 367 / 399 | 510 |
| 5 | [406](codes/d05-n0406.json) | [406](https://spherical-codes.org/code/5/406) | 0.840754111371 | 0.840754111364 | 7 | 249 / 391 | 521 |
| 5 | [407](codes/d05-n0407.json) | [407](https://spherical-codes.org/code/5/407) | 0.840894820453 | 0.840894820445 | 8 | 57 / 228 | 522 |
| 5 | [413](codes/d05-n0413.json) | [413](https://spherical-codes.org/code/5/413) | 0.842024367444 | 0.842024367436 | 8 | 214 / 339 | 529 |
| 5 | [424](codes/d05-n0424.json) | [424](https://spherical-codes.org/code/5/424) | 0.843989976381 | 0.843989976373 | 8 | 179 / 310 | 543 |
| 5 | [426](codes/d05-n0426.json) | [426](https://spherical-codes.org/code/5/426) | 0.844171900283 | 0.844171900275 | 8 | 112 / 351 | 544 |
| 5 | [438](codes/d05-n0438.json) | [438](https://spherical-codes.org/code/5/438) | 0.845332932087 | 0.845332932086 | 1 | 122 / 213 | 552 |
| 5 | [455](codes/d05-n0455.json) | [455](https://spherical-codes.org/code/5/455) | 0.848400780196 | 0.848400780188 | 8 | 278 / 351 | 574 |
| 5 | [456](codes/d05-n0456.json) | [456](https://spherical-codes.org/code/5/456) | 0.848531240812 | 0.848531240804 | 8 | 181 / 323 | 575 |
| 5 | [460](codes/d05-n0460.json) | [460](https://spherical-codes.org/code/5/460) | 0.849099966982 | 0.849099966981 | 1 | 307 / 337 | 579 |

### Dimension 6

| d | N | Source size | Old ceiling | New ceiling | Drop in ticks | Pair | LP upper |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 6 | [160](codes/d06-n0160.json) | [160](https://spherical-codes.org/code/6/160) | 0.650762434024 | 0.650762433973 | 51 | 119 / 156 | 215 |
| 6 | [195](codes/d06-n0195.json) | [195](https://spherical-codes.org/code/6/195) | 0.675701676232 | 0.675701676174 | 58 | 36 / 41 | 264 |
| 6 | [245](codes/d06-n0245.json) | [245](https://spherical-codes.org/code/6/245) | 0.701800247566 | 0.701800247502 | 64 | 64 / 156 | 325 |
| 6 | [410](codes/d06-n0410.json) | [410](https://spherical-codes.org/code/6/410) | 0.763585213799 | 0.763585213792 | 7 | 291 / 397 | 598 |

### Dimension 7

| d | N | Source size | Old ceiling | New ceiling | Drop in ticks | Pair | LP upper |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 7 | [91](codes/d07-n0091.json) | [91](https://spherical-codes.org/code/7/91) | 0.477356102172 | 0.477356102171 | 1 | 6 / 8 | 121 |
| 7 | [104](codes/d07-n0104.json) | [104](https://spherical-codes.org/code/7/104) | 0.496850947148 | 0.496850947140 | 8 | 55 / 56 | 137 |
| 7 | [133](codes/d07-n0133.json) | [133](https://spherical-codes.org/code/7/133) | 0.519139712694 | 0.519139712693 | 1 | 70 / 133 | 161 |
| 7 | [208](codes/d07-n0208.json) | [208](https://spherical-codes.org/code/7/208) | 0.606195111718 | 0.606195111717 | 1 | 63 / 74 | 296 |
| 7 | [245](codes/d07-n0245.json) | [245](https://spherical-codes.org/code/7/245) | 0.631013522776 | 0.631013522718 | 58 | 195 / 245 | 369 |
| 7 | [246](codes/d07-n0246.json) | [246](https://spherical-codes.org/code/7/246) | 0.631104248324 | 0.631104248260 | 64 | 32 / 63 | 369 |
| 7 | [278](codes/d07-n0278.json) | [278](https://spherical-codes.org/code/7/278) | 0.646133134047 | 0.646133134046 | 1 | 34 / 211 | 424 |
| 7 | [279](codes/d07-n0279.json) | [279](https://spherical-codes.org/code/7/279) | 0.646600452853 | 0.646600452789 | 64 | 148 / 238 | 426 |
| 7 | [296](codes/d07-n0296.json) | [296](https://spherical-codes.org/code/7/296) | 0.652336314134 | 0.652336313767 | 367 | 115 / 267 | 451 |
| 7 | [310](codes/d07-n0310.json) | [310](https://spherical-codes.org/code/7/310) | 0.656087501390 | 0.656087501389 | 1 | 170 / 213 | 468 |
| 7 | [373](codes/d07-n0373.json) | [373](https://spherical-codes.org/code/7/373) | 0.672406271147 | 0.672406271140 | 7 | 94 / 373 | 539 |
| 7 | [382](codes/d07-n0382.json) | [382](https://spherical-codes.org/code/7/382) | 0.674352278895 | 0.674352278887 | 8 | 142 / 376 | 548 |
| 7 | [418](codes/d07-n0418.json) | [418](https://spherical-codes.org/code/7/418) | 0.683957562658 | 0.683957562650 | 8 | 207 / 232 | 597 |
| 7 | [419](codes/d07-n0419.json) | [419](https://spherical-codes.org/code/7/419) | 0.684452154823 | 0.684452154815 | 8 | 140 / 247 | 600 |
| 7 | [421](codes/d07-n0421.json) | [421](https://spherical-codes.org/code/7/421) | 0.685273454157 | 0.685273454149 | 8 | 127 / 358 | 604 |
| 7 | [430](codes/d07-n0430.json) | [430](https://spherical-codes.org/code/7/430) | 0.688704397676 | 0.688704359993 | 37,683 | 238 / 378 | 623 |
| 7 | [432](codes/d07-n0432.json) | [432](https://spherical-codes.org/code/7/432) | 0.689388920407 | 0.689388920401 | 6 | 104 / 236 | 627 |
| 7 | [433](codes/d07-n0433.json) | [433](https://spherical-codes.org/code/7/433) | 0.689726988022 | 0.689726988018 | 4 | 179 / 210 | 629 |
| 7 | [435](codes/d07-n0435.json) | [435](https://spherical-codes.org/code/7/435) | 0.691059063741 | 0.691059063733 | 8 | 19 / 339 | 637 |
| 7 | [436](codes/d07-n0436.json) | [436](https://spherical-codes.org/code/7/436) | 0.691242534237 | 0.691242534236 | 1 | 209 / 259 | 638 |
| 7 | [446](codes/d07-n0446.json) | [446](https://spherical-codes.org/code/7/446) | 0.695783915801 | 0.695783915795 | 6 | 14 / 351 | 666 |
| 7 | [451](codes/d07-n0451.json) | [451](https://spherical-codes.org/code/7/451) | 0.697235138924 | 0.697235138923 | 1 | 191 / 288 | 676 |
| 7 | [456](codes/d07-n0456.json) | [456](https://spherical-codes.org/code/7/456) | 0.697802541957 | 0.697802541886 | 71 | 69 / 88 | 680 |

### Dimension 8

| d | N | Source size | Old ceiling | New ceiling | Drop in ticks | Pair | LP upper |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 8 | [102](codes/d08-n0102.json) | [102](https://spherical-codes.org/code/8/102) | 0.428560382097 | 0.428560382096 | 1 | 44 / 94 | 134 |
| 8 | [124](codes/d08-n0124.json) | [124](https://spherical-codes.org/code/8/124) | 0.461776536900 | 0.461776536892 | 8 | 20 / 25 | 175 |
| 8 | [152](codes/d08-n0152.json) | [152](https://spherical-codes.org/code/8/152) | 0.489239273804 | 0.489239273798 | 6 | 65 / 114 | 216 |
| 8 | [156](codes/d08-n0156.json) | [156](https://spherical-codes.org/code/8/156) | 0.491416245386 | 0.491416245378 | 8 | 29 / 114 | 221 |
| 8 | [160](codes/d08-n0160.json) | [160](https://spherical-codes.org/code/8/160) | 0.493321927544 | 0.493321927543 | 1 | 67 / 160 | 225 |
| 8 | [163](codes/d08-n0163.json) | [163](https://spherical-codes.org/code/8/163) | 0.495791245756 | 0.495791245755 | 1 | 8 / 112 | 230 |
| 8 | [165](codes/d08-n0165.json) | [165](https://spherical-codes.org/code/8/165) | 0.496162094855 | 0.496162094854 | 1 | 108 / 109 | 231 |
| 8 | [169](codes/d08-n0169.json) | [169](https://spherical-codes.org/code/8/169) | 0.497881040245 | 0.497881040240 | 5 | 156 / 166 | 235 |
| 8 | [171](codes/d08-n0171.json) | [171](https://spherical-codes.org/code/8/171) | 0.498218696513 | 0.498218696512 | 1 | 66 / 139 | 235 |
| 8 | [173](codes/d08-n0173.json) | [173](https://spherical-codes.org/code/8/173) | 0.498677151305 | 0.498677151296 | 9 | 64 / 137 | 236 |
| 8 | [174](codes/d08-n0174.json) | [174](https://spherical-codes.org/code/8/174) | 0.499040209523 | 0.499040209520 | 3 | 140 / 167 | 237 |
| 8 | [176](codes/d08-n0176.json) | [176](https://spherical-codes.org/code/8/176) | 0.499377172363 | 0.499377172360 | 3 | 82 / 103 | 238 |
| 8 | [180](codes/d08-n0180.json) | [180](https://spherical-codes.org/code/8/180) | 0.499759982122 | 0.499759982114 | 8 | 6 / 66 | 239 |
| 8 | [278](codes/d08-n0278.json) | [278](https://spherical-codes.org/code/8/278) | 0.564644249510 | 0.564644249509 | 1 | 75 / 176 | 379 |
| 8 | [322](codes/d08-n0322.json) | [322](https://spherical-codes.org/code/8/322) | 0.585547983046 | 0.585547983045 | 1 | 118 / 139 | 458 |
| 8 | [347](codes/d08-n0347.json) | [347](https://spherical-codes.org/code/8/347) | 0.599860064570 | 0.599860064569 | 1 | 63 / 275 | 531 |
| 8 | [386](codes/d08-n0386.json) | [386](https://spherical-codes.org/code/8/386) | 0.615113818741 | 0.615113818738 | 3 | 379 / 381 | 612 |
| 8 | [388](codes/d08-n0388.json) | [388](https://spherical-codes.org/code/8/388) | 0.615300444210 | 0.615300444209 | 1 | 370 / 384 | 613 |
| 8 | [391](codes/d08-n0391.json) | [391](https://spherical-codes.org/code/8/391) | 0.617363915443 | 0.617363915436 | 7 | 226 / 378 | 626 |
| 8 | [392](codes/d08-n0392.json) | [392](https://spherical-codes.org/code/8/392) | 0.617871614447 | 0.617871614439 | 8 | 277 / 373 | 629 |
| 8 | [407](codes/d08-n0407.json) | [407](https://spherical-codes.org/code/8/407) | 0.623139287912 | 0.623139287905 | 7 | 310 / 398 | 664 |
| 8 | [408](codes/d08-n0408.json) | [408](https://spherical-codes.org/code/8/408) | 0.623236700280 | 0.623236700278 | 2 | 361 / 403 | 665 |
| 8 | [417](codes/d08-n0417.json) | [417](https://spherical-codes.org/code/8/417) | 0.627644906083 | 0.627644906077 | 6 | 205 / 410 | 697 |
| 8 | [418](codes/d08-n0418.json) | [418](https://spherical-codes.org/code/8/418) | 0.627713422239 | 0.627713422233 | 6 | 173 / 222 | 698 |
| 8 | [421](codes/d08-n0421.json) | [421](https://spherical-codes.org/code/8/421) | 0.627766528073 | 0.627766528072 | 1 | 17 / 191 | 698 |
| 8 | [425](codes/d08-n0425.json) | [425](https://spherical-codes.org/code/8/425) | 0.628495730517 | 0.628495730516 | 1 | 111 / 152 | 704 |
| 8 | [429](codes/d08-n0429.json) | [429](https://spherical-codes.org/code/8/429) | 0.630161641980 | 0.630161641977 | 3 | 10 / 267 | 717 |
| 8 | [452](codes/d08-n0452.json) | [452](https://spherical-codes.org/code/8/452) | 0.636346729605 | 0.636346729598 | 7 | 137 / 182 | 764 |
| 8 | [453](codes/d08-n0453.json) | [453](https://spherical-codes.org/code/8/453) | 0.636370742999 | 0.636370742998 | 1 | 36 / 49 | 764 |
| 8 | [454](codes/d08-n0454.json) | [454](https://spherical-codes.org/code/8/454) | 0.636371977933 | 0.636371940250 | 37,683 | 227 / 331 | 764 |
| 8 | [455](codes/d08-n0455.json) | [455](https://spherical-codes.org/code/8/455) | 0.636436841947 | 0.636436841946 | 1 | 375 / 441 | 765 |
| 8 | [459](codes/d08-n0459.json) | [459](https://spherical-codes.org/code/8/459) | 0.637304436143 | 0.637304436142 | 1 | 202 / 420 | 771 |

### Dimension 9

| d | N | Source size | Old ceiling | New ceiling | Drop in ticks | Pair | LP upper |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 9 | [117](codes/d09-n0117.json) | [117](https://spherical-codes.org/code/9/117) | 0.411132308069 | 0.411132308068 | 1 | 22 / 79 | 179 |
| 9 | [175](codes/d09-n0175.json) | [175](https://spherical-codes.org/code/9/175) | 0.456685490140 | 0.456685490139 | 1 | 86 / 110 | 263 |
| 9 | [176](codes/d09-n0176.json) | [176](https://spherical-codes.org/code/9/176) | 0.460041276444 | 0.460041276441 | 3 | 44 / 138 | 271 |
| 9 | [180](codes/d09-n0180.json) | [180](https://spherical-codes.org/code/9/180) | 0.461913497338 | 0.461913497337 | 1 | 62 / 164 | 275 |
| 9 | [195](codes/d09-n0195.json) | [195](https://spherical-codes.org/code/9/195) | 0.474285535087 | 0.474285535086 | 1 | 173 / 190 | 309 |
| 9 | [228](codes/d09-n0228.json) | [228](https://spherical-codes.org/code/9/228) | 0.496663397713 | 0.496663397712 | 1 | 66 / 206 | 370 |
| 9 | [257](codes/d09-n0257.json) | [257](https://spherical-codes.org/code/9/257) | 0.499930815577 | 0.499930815533 | 44 | 15 / 71 | 379 |
| 9 | [258](codes/d09-n0258.json) | [258](https://spherical-codes.org/code/9/258) | 0.499942947657 | 0.499942947596 | 61 | 247 / 258 | 379 |
| 9 | [260](codes/d09-n0260.json) | [260](https://spherical-codes.org/code/9/260) | 0.499958113099 | 0.499958113079 | 20 | 83 / 258 | 379 |
| 9 | [261](codes/d09-n0261.json) | [261](https://spherical-codes.org/code/9/261) | 0.499967955805 | 0.499967955798 | 7 | 14 / 186 | 380 |
| 9 | [275](codes/d09-n0275.json) | [275](https://spherical-codes.org/code/9/275) | 0.499995188468 | 0.499995188467 | 1 | 213 / 265 | 380 |
| 9 | [313](codes/d09-n0313.json) | [313](https://spherical-codes.org/code/9/313) | 0.519151361419 | 0.519151361418 | 1 | 119 / 204 | 440 |
| 9 | [314](codes/d09-n0314.json) | [314](https://spherical-codes.org/code/9/314) | 0.519154371709 | 0.519154371650 | 59 | 37 / 152 | 440 |
| 9 | [317](codes/d09-n0317.json) | [317](https://spherical-codes.org/code/9/317) | 0.519166608560 | 0.519166608558 | 2 | 113 / 289 | 440 |
| 9 | [336](codes/d09-n0336.json) | [336](https://spherical-codes.org/code/9/336) | 0.535677358643 | 0.535677358636 | 7 | 246 / 286 | 502 |
| 9 | [348](codes/d09-n0348.json) | [348](https://spherical-codes.org/code/9/348) | 0.539737558359 | 0.539737558358 | 1 | 81 / 276 | 520 |
| 9 | [349](codes/d09-n0349.json) | [349](https://spherical-codes.org/code/9/349) | 0.539907866911 | 0.539907866904 | 7 | 18 / 348 | 520 |
| 9 | [351](codes/d09-n0351.json) | [351](https://spherical-codes.org/code/9/351) | 0.540909790800 | 0.540909790792 | 8 | 183 / 346 | 525 |
| 9 | [352](codes/d09-n0352.json) | [352](https://spherical-codes.org/code/9/352) | 0.541214183125 | 0.541214183117 | 8 | 9 / 114 | 526 |
| 9 | [355](codes/d09-n0355.json) | [355](https://spherical-codes.org/code/9/355) | 0.542534733617 | 0.542534733609 | 8 | 77 / 238 | 533 |
| 9 | [357](codes/d09-n0357.json) | [357](https://spherical-codes.org/code/9/357) | 0.542770625145 | 0.542770587462 | 37,683 | 30 / 248 | 534 |
| 9 | [364](codes/d09-n0364.json) | [364](https://spherical-codes.org/code/9/364) | 0.544482051554 | 0.544482051553 | 1 | 192 / 198 | 542 |
| 9 | [365](codes/d09-n0365.json) | [365](https://spherical-codes.org/code/9/365) | 0.544755021236 | 0.544755021228 | 8 | 110 / 312 | 544 |
| 9 | [368](codes/d09-n0368.json) | [368](https://spherical-codes.org/code/9/368) | 0.545321828342 | 0.545321828334 | 8 | 96 / 172 | 547 |
| 9 | [370](codes/d09-n0370.json) | [370](https://spherical-codes.org/code/9/370) | 0.545688604390 | 0.545688604383 | 7 | 283 / 341 | 548 |
| 9 | [375](codes/d09-n0375.json) | [375](https://spherical-codes.org/code/9/375) | 0.546583113503 | 0.546583113496 | 7 | 3 / 4 | 553 |
| 9 | [376](codes/d09-n0376.json) | [376](https://spherical-codes.org/code/9/376) | 0.546630076288 | 0.546630076280 | 8 | 365 / 371 | 553 |
| 9 | [377](codes/d09-n0377.json) | [377](https://spherical-codes.org/code/9/377) | 0.546708393212 | 0.546708393210 | 2 | 278 / 371 | 554 |
| 9 | [378](codes/d09-n0378.json) | [378](https://spherical-codes.org/code/9/378) | 0.546742503274 | 0.546742503273 | 1 | 21 / 301 | 554 |
| 9 | [379](codes/d09-n0379.json) | [379](https://spherical-codes.org/code/9/379) | 0.546807118483 | 0.546807118481 | 2 | 4 / 19 | 554 |

### Dimension 10

| d | N | Source size | Old ceiling | New ceiling | Drop in ticks | Pair | LP upper |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 10 | [107](codes/d10-n0107.json) | [107](https://spherical-codes.org/code/10/107) | 0.333196658238 | 0.333196658237 | 1 | 99 / 107 | 145 |
| 10 | [232](codes/d10-n0232.json) | [232](https://spherical-codes.org/code/10/232) | 0.454832854699 | 0.454832854698 | 1 | 188 / 201 | 402 |
| 10 | [262](codes/d10-n0262.json) | [262](https://spherical-codes.org/code/10/262) | 0.473917104708 | 0.473917104707 | 1 | 75 / 148 | 480 |
| 10 | [275](codes/d10-n0275.json) | [275](https://spherical-codes.org/code/10/275) | 0.479756350109 | 0.479756350045 | 64 | 172 / 273 | 503 |
| 10 | [279](codes/d10-n0279.json) | [279](https://spherical-codes.org/code/10/279) | 0.481137794768 | 0.481137794763 | 5 | 29 / 123 | 508 |
| 10 | [286](codes/d10-n0286.json) | [286](https://spherical-codes.org/code/10/286) | 0.483375503685 | 0.483375503621 | 64 | 150 / 154 | 518 |
| 10 | [287](codes/d10-n0287.json) | [287](https://spherical-codes.org/code/10/287) | 0.483611236957 | 0.483611236893 | 64 | 72 / 153 | 519 |
| 10 | [289](codes/d10-n0289.json) | [289](https://spherical-codes.org/code/10/289) | 0.484416387587 | 0.484416387526 | 61 | 173 / 289 | 522 |
| 10 | [290](codes/d10-n0290.json) | [290](https://spherical-codes.org/code/10/290) | 0.484706434041 | 0.484706433978 | 63 | 162 / 290 | 524 |
| 10 | [291](codes/d10-n0291.json) | [291](https://spherical-codes.org/code/10/291) | 0.484919056777 | 0.484919049910 | 6,867 | 16 / 43 | 525 |
| 10 | [299](codes/d10-n0299.json) | [299](https://spherical-codes.org/code/10/299) | 0.486980301105 | 0.486980301041 | 64 | 116 / 181 | 534 |
| 10 | [302](codes/d10-n0302.json) | [302](https://spherical-codes.org/code/10/302) | 0.487745764647 | 0.487745764585 | 62 | 69 / 257 | 537 |
| 10 | [305](codes/d10-n0305.json) | [305](https://spherical-codes.org/code/10/305) | 0.488493542372 | 0.488493542371 | 1 | 120 / 305 | 541 |
| 10 | [310](codes/d10-n0310.json) | [310](https://spherical-codes.org/code/10/310) | 0.489653164805 | 0.489653164742 | 63 | 118 / 257 | 546 |
| 10 | [312](codes/d10-n0312.json) | [312](https://spherical-codes.org/code/10/312) | 0.490217727206 | 0.490217727138 | 68 | 267 / 306 | 549 |
| 10 | [314](codes/d10-n0314.json) | [314](https://spherical-codes.org/code/10/314) | 0.490825652537 | 0.490825644601 | 7,936 | 91 / 310 | 551 |
| 10 | [315](codes/d10-n0315.json) | [315](https://spherical-codes.org/code/10/315) | 0.490926246222 | 0.490926246158 | 64 | 178 / 268 | 552 |
| 10 | [316](codes/d10-n0316.json) | [316](https://spherical-codes.org/code/10/316) | 0.491004694205 | 0.491004693640 | 565 | 55 / 311 | 552 |
| 10 | [318](codes/d10-n0318.json) | [318](https://spherical-codes.org/code/10/318) | 0.491469878212 | 0.491469878149 | 63 | 55 / 311 | 555 |
| 10 | [319](codes/d10-n0319.json) | [319](https://spherical-codes.org/code/10/319) | 0.491649470316 | 0.491649470253 | 63 | 201 / 276 | 555 |
| 10 | [320](codes/d10-n0320.json) | [320](https://spherical-codes.org/code/10/320) | 0.491746496579 | 0.491746496175 | 404 | 111 / 155 | 556 |
| 10 | [337](codes/d10-n0337.json) | [337](https://spherical-codes.org/code/10/337) | 0.495442036165 | 0.495442036101 | 64 | 129 / 322 | 574 |
| 10 | [339](codes/d10-n0339.json) | [339](https://spherical-codes.org/code/10/339) | 0.495802971556 | 0.495802971473 | 83 | 54 / 66 | 576 |
| 10 | [340](codes/d10-n0340.json) | [340](https://spherical-codes.org/code/10/340) | 0.495964334055 | 0.495964333991 | 64 | 98 / 337 | 576 |
| 10 | [341](codes/d10-n0341.json) | [341](https://spherical-codes.org/code/10/341) | 0.496176183534 | 0.496176183527 | 7 | 71 / 265 | 577 |
| 10 | [343](codes/d10-n0343.json) | [343](https://spherical-codes.org/code/10/343) | 0.496627387046 | 0.496627387041 | 5 | 104 / 343 | 580 |
| 10 | [345](codes/d10-n0345.json) | [345](https://spherical-codes.org/code/10/345) | 0.496950721367 | 0.496950721359 | 8 | 118 / 297 | 581 |
| 10 | [346](codes/d10-n0346.json) | [346](https://spherical-codes.org/code/10/346) | 0.496965626714 | 0.496965626706 | 8 | 278 / 316 | 581 |
| 10 | [347](codes/d10-n0347.json) | [347](https://spherical-codes.org/code/10/347) | 0.497196028297 | 0.497196028290 | 7 | 301 / 321 | 582 |
| 10 | [348](codes/d10-n0348.json) | [348](https://spherical-codes.org/code/10/348) | 0.497311618672 | 0.497311618613 | 59 | 47 / 194 | 583 |
| 10 | [349](codes/d10-n0349.json) | [349](https://spherical-codes.org/code/10/349) | 0.497442029976 | 0.497442029968 | 8 | 135 / 319 | 583 |
| 10 | [351](codes/d10-n0351.json) | [351](https://spherical-codes.org/code/10/351) | 0.497552808725 | 0.497552808717 | 8 | 73 / 184 | 584 |
| 10 | [352](codes/d10-n0352.json) | [352](https://spherical-codes.org/code/10/352) | 0.497658685639 | 0.497658685638 | 1 | 40 / 342 | 584 |
| 10 | [353](codes/d10-n0353.json) | [353](https://spherical-codes.org/code/10/353) | 0.497689399081 | 0.497689399073 | 8 | 152 / 351 | 585 |
| 10 | [354](codes/d10-n0354.json) | [354](https://spherical-codes.org/code/10/354) | 0.497779818323 | 0.497779818322 | 1 | 40 / 342 | 585 |
| 10 | [355](codes/d10-n0355.json) | [355](https://spherical-codes.org/code/10/355) | 0.497834950700 | 0.497834583439 | 367,261 | 169 / 196 | 585 |
| 10 | [356](codes/d10-n0356.json) | [356](https://spherical-codes.org/code/10/356) | 0.497898802136 | 0.497898802129 | 7 | 169 / 196 | 586 |
| 10 | [358](codes/d10-n0358.json) | [358](https://spherical-codes.org/code/10/358) | 0.498017502542 | 0.498017502539 | 3 | 241 / 281 | 586 |
| 10 | [359](codes/d10-n0359.json) | [359](https://spherical-codes.org/code/10/359) | 0.498119660585 | 0.498119660584 | 1 | 272 / 288 | 587 |
| 10 | [364](codes/d10-n0364.json) | [364](https://spherical-codes.org/code/10/364) | 0.498426601976 | 0.498426601975 | 1 | 292 / 310 | 588 |
| 10 | [365](codes/d10-n0365.json) | [365](https://spherical-codes.org/code/10/365) | 0.498446966427 | 0.498446966418 | 9 | 275 / 306 | 588 |
| 10 | [367](codes/d10-n0367.json) | [367](https://spherical-codes.org/code/10/367) | 0.498669966550 | 0.498669966541 | 9 | 95 / 285 | 589 |
| 10 | [368](codes/d10-n0368.json) | [368](https://spherical-codes.org/code/10/368) | 0.498758005536 | 0.498758005530 | 6 | 330 / 348 | 590 |
| 10 | [369](codes/d10-n0369.json) | [369](https://spherical-codes.org/code/10/369) | 0.498778783935 | 0.498778783929 | 6 | 308 / 361 | 590 |
| 10 | [370](codes/d10-n0370.json) | [370](https://spherical-codes.org/code/10/370) | 0.498852845622 | 0.498852845611 | 11 | 324 / 344 | 590 |
| 10 | [372](codes/d10-n0372.json) | [372](https://spherical-codes.org/code/10/372) | 0.499110729732 | 0.499110729728 | 4 | 84 / 326 | 591 |
| 10 | [373](codes/d10-n0373.json) | [373](https://spherical-codes.org/code/10/373) | 0.499133837815 | 0.499133837814 | 1 | 283 / 299 | 591 |
| 10 | [375](codes/d10-n0375.json) | [375](https://spherical-codes.org/code/10/375) | 0.499248502317 | 0.499248502316 | 1 | 86 / 328 | 592 |
| 10 | [376](codes/d10-n0376.json) | [376](https://spherical-codes.org/code/10/376) | 0.499330949202 | 0.499330949194 | 8 | 12 / 270 | 592 |
| 10 | [380](codes/d10-n0380.json) | [380](https://spherical-codes.org/code/10/380) | 0.499751485661 | 0.499751485656 | 5 | 16 / 249 | 594 |
| 10 | [385](codes/d10-n0385.json) | [385](https://spherical-codes.org/code/10/385) | 0.499878637994 | 0.499878637985 | 9 | 287 / 342 | 595 |
| 10 | [387](codes/d10-n0387.json) | [387](https://spherical-codes.org/code/10/387) | 0.499927213542 | 0.499927213534 | 8 | 249 / 300 | 595 |
| 10 | [391](codes/d10-n0391.json) | [391](https://spherical-codes.org/code/10/391) | 0.499961186559 | 0.499961186492 | 67 | 388 / 391 | 595 |

### Dimension 11

| d | N | Source size | Old ceiling | New ceiling | Drop in ticks | Pair | LP upper |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 11 | [159](codes/d11-n0159.json) | [159](https://spherical-codes.org/code/11/159) | 0.366400744596 | 0.366400744595 | 1 | 52 / 96 | 253 |
| 11 | [163](codes/d11-n0163.json) | [163](https://spherical-codes.org/code/11/163) | 0.373069014331 | 0.373069013816 | 515 | 112 / 150 | 269 |
| 11 | [167](codes/d11-n0167.json) | [167](https://spherical-codes.org/code/11/167) | 0.377570705539 | 0.377570705532 | 7 | 143 / 146 | 281 |
| 11 | [172](codes/d11-n0172.json) | [172](https://spherical-codes.org/code/11/172) | 0.381005689467 | 0.381005689459 | 8 | 5 / 107 | 290 |
| 11 | [195](codes/d11-n0195.json) | [195](https://spherical-codes.org/code/11/195) | 0.395778965774 | 0.395778965719 | 55 | 101 / 187 | 340 |
| 11 | [196](codes/d11-n0196.json) | [196](https://spherical-codes.org/code/11/196) | 0.396262516482 | 0.396262516481 | 1 | 62 / 85 | 342 |
| 11 | [199](codes/d11-n0199.json) | [199](https://spherical-codes.org/code/11/199) | 0.397105495503 | 0.397105495439 | 64 | 79 / 139 | 345 |
| 11 | [200](codes/d11-n0200.json) | [200](https://spherical-codes.org/code/11/200) | 0.397372301549 | 0.397372301542 | 7 | 179 / 197 | 346 |
| 11 | [205](codes/d11-n0205.json) | [205](https://spherical-codes.org/code/11/205) | 0.400548275606 | 0.400548275605 | 1 | 190 / 198 | 357 |
| 11 | [209](codes/d11-n0209.json) | [209](https://spherical-codes.org/code/11/209) | 0.404587193536 | 0.404587193535 | 1 | 56 / 102 | 370 |
| 11 | [210](codes/d11-n0210.json) | [210](https://spherical-codes.org/code/11/210) | 0.404674669978 | 0.404674669948 | 30 | 35 / 157 | 370 |
| 11 | [211](codes/d11-n0211.json) | [211](https://spherical-codes.org/code/11/211) | 0.404796865722 | 0.404796865187 | 535 | 130 / 169 | 370 |
| 11 | [222](codes/d11-n0222.json) | [222](https://spherical-codes.org/code/11/222) | 0.414132586942 | 0.414132586941 | 1 | 89 / 129 | 402 |
| 11 | [226](codes/d11-n0226.json) | [226](https://spherical-codes.org/code/11/226) | 0.416946033091 | 0.416946033090 | 1 | 135 / 138 | 413 |
| 11 | [232](codes/d11-n0232.json) | [232](https://spherical-codes.org/code/11/232) | 0.419462020433 | 0.419462020429 | 4 | 10 / 155 | 422 |
| 11 | [233](codes/d11-n0233.json) | [233](https://spherical-codes.org/code/11/233) | 0.419996981690 | 0.419996981686 | 4 | 102 / 171 | 425 |
| 11 | [254](codes/d11-n0254.json) | [254](https://spherical-codes.org/code/11/254) | 0.429153990583 | 0.429153990582 | 1 | 204 / 237 | 465 |
| 11 | [278](codes/d11-n0278.json) | [278](https://spherical-codes.org/code/11/278) | 0.440424471609 | 0.440424471603 | 6 | 33 / 278 | 526 |
| 11 | [281](codes/d11-n0281.json) | [281](https://spherical-codes.org/code/11/281) | 0.442007859079 | 0.442007859071 | 8 | 33 / 119 | 536 |
| 11 | [289](codes/d11-n0289.json) | [289](https://spherical-codes.org/code/11/289) | 0.442813977459 | 0.442813977458 | 1 | 47 / 131 | 541 |
| 11 | [297](codes/d11-n0297.json) | [297](https://spherical-codes.org/code/11/297) | 0.450521015802 | 0.450521015795 | 7 | 94 / 208 | 589 |
| 11 | [307](codes/d11-n0307.json) | [307](https://spherical-codes.org/code/11/307) | 0.455571404083 | 0.455571404076 | 7 | 172 / 182 | 615 |
| 11 | [316](codes/d11-n0316.json) | [316](https://spherical-codes.org/code/11/316) | 0.459054941208 | 0.458504915837 | 550,025,371 | 140 / 149 | 631 |
| 11 | [317](codes/d11-n0317.json) | [317](https://spherical-codes.org/code/11/317) | 0.459087519924 | 0.458579796220 | 507,723,704 | 129 / 152 | 631 |
| 11 | [318](codes/d11-n0318.json) | [318](https://spherical-codes.org/code/11/318) | 0.459137569789 | 0.458691448906 | 446,120,883 | 44 / 101 | 632 |
| 11 | [319](codes/d11-n0319.json) | [319](https://spherical-codes.org/code/11/319) | 0.459143601919 | 0.458724426329 | 419,175,590 | 212 / 221 | 632 |
| 11 | [320](codes/d11-n0320.json) | [320](https://spherical-codes.org/code/11/320) | 0.459148505846 | 0.458877413636 | 271,092,210 | 114 / 226 | 633 |
| 11 | [321](codes/d11-n0321.json) | [321](https://spherical-codes.org/code/11/321) | 0.459230449993 | 0.458878435844 | 352,014,149 | 49 / 251 | 633 |
| 11 | [324](codes/d11-n0324.json) | [324](https://spherical-codes.org/code/11/324) | 0.460496333522 | 0.460496333015 | 507 | 108 / 192 | 642 |
| 11 | [325](codes/d11-n0325.json) | 326 | 0.460710983803 | 0.460572374881 | 138,608,922 | 78 / 324 | 643 |
| 11 | [326](codes/d11-n0326.json) | [326](https://spherical-codes.org/code/11/326) | 0.460710983803 | 0.460683764391 | 27,219,412 | 187 / 211 | 643 |
| 11 | [327](codes/d11-n0327.json) | [327](https://spherical-codes.org/code/11/327) | 0.461939834999 | 0.461939834991 | 8 | 9 / 112 | 650 |
| 11 | [333](codes/d11-n0333.json) | [333](https://spherical-codes.org/code/11/333) | 0.463715498174 | 0.463715498166 | 8 | 76 / 202 | 661 |
| 11 | [335](codes/d11-n0335.json) | [335](https://spherical-codes.org/code/11/335) | 0.463962450613 | 0.463962450612 | 1 | 96 / 145 | 662 |
| 11 | [336](codes/d11-n0336.json) | [336](https://spherical-codes.org/code/11/336) | 0.464314831668 | 0.464314831662 | 6 | 16 / 307 | 664 |
| 11 | [337](codes/d11-n0337.json) | [337](https://spherical-codes.org/code/11/337) | 0.464382467076 | 0.464382467069 | 7 | 271 / 306 | 664 |
| 11 | [340](codes/d11-n0340.json) | [340](https://spherical-codes.org/code/11/340) | 0.465852639773 | 0.465852639765 | 8 | 118 / 178 | 673 |
| 11 | [346](codes/d11-n0346.json) | [346](https://spherical-codes.org/code/11/346) | 0.467077780166 | 0.467077780158 | 8 | 342 / 343 | 681 |
| 11 | [350](codes/d11-n0350.json) | [350](https://spherical-codes.org/code/11/350) | 0.471785786845 | 0.471785786837 | 8 | 222 / 230 | 710 |
| 11 | [351](codes/d11-n0351.json) | [351](https://spherical-codes.org/code/11/351) | 0.472018860576 | 0.472018860575 | 1 | 22 / 294 | 712 |
| 11 | [352](codes/d11-n0352.json) | [352](https://spherical-codes.org/code/11/352) | 0.472166902843 | 0.472166902835 | 8 | 228 / 348 | 713 |
| 11 | [353](codes/d11-n0353.json) | [353](https://spherical-codes.org/code/11/353) | 0.472488088699 | 0.472488088691 | 8 | 33 / 188 | 715 |
| 11 | [354](codes/d11-n0354.json) | [354](https://spherical-codes.org/code/11/354) | 0.472810776458 | 0.472810776450 | 8 | 35 / 54 | 717 |
| 11 | [356](codes/d11-n0356.json) | [356](https://spherical-codes.org/code/11/356) | 0.473486870624 | 0.473486870618 | 6 | 23 / 299 | 722 |
| 11 | [357](codes/d11-n0357.json) | [357](https://spherical-codes.org/code/11/357) | 0.473723450405 | 0.473723450397 | 8 | 176 / 352 | 723 |
| 11 | [358](codes/d11-n0358.json) | [358](https://spherical-codes.org/code/11/358) | 0.473881305294 | 0.473881305287 | 7 | 197 / 324 | 724 |
| 11 | [359](codes/d11-n0359.json) | [359](https://spherical-codes.org/code/11/359) | 0.474094824189 | 0.474094824182 | 7 | 71 / 177 | 726 |
| 11 | [361](codes/d11-n0361.json) | [361](https://spherical-codes.org/code/11/361) | 0.474515861609 | 0.474515861602 | 7 | 155 / 361 | 729 |
| 11 | [362](codes/d11-n0362.json) | [362](https://spherical-codes.org/code/11/362) | 0.474737619344 | 0.474737619337 | 7 | 155 / 362 | 730 |
| 11 | [366](codes/d11-n0366.json) | [366](https://spherical-codes.org/code/11/366) | 0.475787808503 | 0.475787808495 | 8 | 119 / 190 | 737 |
| 11 | [367](codes/d11-n0367.json) | [367](https://spherical-codes.org/code/11/367) | 0.476094348536 | 0.476094348529 | 7 | 279 / 367 | 739 |
| 11 | [369](codes/d11-n0369.json) | [369](https://spherical-codes.org/code/11/369) | 0.476574235357 | 0.476574235349 | 8 | 23 / 226 | 743 |
| 11 | [372](codes/d11-n0372.json) | [372](https://spherical-codes.org/code/11/372) | 0.477635772853 | 0.477635772845 | 8 | 33 / 124 | 750 |
| 11 | [373](codes/d11-n0373.json) | [373](https://spherical-codes.org/code/11/373) | 0.478019920955 | 0.478019920947 | 8 | 94 / 221 | 753 |
| 11 | [375](codes/d11-n0375.json) | [375](https://spherical-codes.org/code/11/375) | 0.478503090221 | 0.478503090214 | 7 | 183 / 371 | 756 |
| 11 | [376](codes/d11-n0376.json) | [376](https://spherical-codes.org/code/11/376) | 0.478958005403 | 0.478957485950 | 519,453 | 24 / 375 | 759 |
| 11 | [377](codes/d11-n0377.json) | [377](https://spherical-codes.org/code/11/377) | 0.479212046989 | 0.479212046981 | 8 | 273 / 371 | 761 |
| 11 | [382](codes/d11-n0382.json) | [382](https://spherical-codes.org/code/11/382) | 0.480811738041 | 0.480811738033 | 8 | 182 / 251 | 772 |
| 11 | [383](codes/d11-n0383.json) | [383](https://spherical-codes.org/code/11/383) | 0.481116162439 | 0.481116162432 | 7 | 222 / 227 | 774 |
| 11 | [387](codes/d11-n0387.json) | [387](https://spherical-codes.org/code/11/387) | 0.482103837625 | 0.482103837618 | 7 | 227 / 381 | 780 |
| 11 | [392](codes/d11-n0392.json) | [392](https://spherical-codes.org/code/11/392) | 0.482841984982 | 0.482841984975 | 7 | 186 / 203 | 785 |
| 11 | [393](codes/d11-n0393.json) | [393](https://spherical-codes.org/code/11/393) | 0.482936660412 | 0.482936660405 | 7 | 147 / 155 | 785 |
| 11 | [396](codes/d11-n0396.json) | [396](https://spherical-codes.org/code/11/396) | 0.483569056301 | 0.483569056300 | 1 | 45 / 53 | 790 |
| 11 | [397](codes/d11-n0397.json) | [397](https://spherical-codes.org/code/11/397) | 0.483703141521 | 0.483703141514 | 7 | 371 / 395 | 791 |
| 11 | [399](codes/d11-n0399.json) | [399](https://spherical-codes.org/code/11/399) | 0.483854506356 | 0.483854506348 | 8 | 371 / 395 | 792 |
| 11 | [401](codes/d11-n0401.json) | [401](https://spherical-codes.org/code/11/401) | 0.484163170335 | 0.484163170327 | 8 | 21 / 357 | 794 |
| 11 | [402](codes/d11-n0402.json) | [402](https://spherical-codes.org/code/11/402) | 0.484239916710 | 0.484239916704 | 6 | 93 / 144 | 794 |
| 11 | [403](codes/d11-n0403.json) | [403](https://spherical-codes.org/code/11/403) | 0.484383747241 | 0.484383747237 | 4 | 61 / 75 | 795 |
| 11 | [405](codes/d11-n0405.json) | [405](https://spherical-codes.org/code/11/405) | 0.484623495758 | 0.484623495750 | 8 | 270 / 332 | 797 |
| 11 | [408](codes/d11-n0408.json) | [408](https://spherical-codes.org/code/11/408) | 0.484962720803 | 0.484962720802 | 1 | 211 / 386 | 799 |
| 11 | [423](codes/d11-n0423.json) | [423](https://spherical-codes.org/code/11/423) | 0.487877567590 | 0.487877567583 | 7 | 103 / 168 | 819 |

### Dimension 12

| d | N | Source size | Old ceiling | New ceiling | Drop in ticks | Pair | LP upper |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 12 | [65](codes/d12-n0065.json) | [65](https://spherical-codes.org/code/12/65) | 0.214197532483 | 0.214197531981 | 502 | 24 / 39 | 95 |
| 12 | [97](codes/d12-n0097.json) | [97](https://spherical-codes.org/code/12/97) | 0.259720600254 | 0.259720600248 | 6 | 3 / 38 | 143 |
| 12 | [122](codes/d12-n0122.json) | [122](https://spherical-codes.org/code/12/122) | 0.298982542633 | 0.298982542118 | 515 | 10 / 40 | 197 |
| 12 | [174](codes/d12-n0174.json) | [174](https://spherical-codes.org/code/12/174) | 0.333051174695 | 0.333051174694 | 1 | 137 / 168 | 256 |
| 12 | [176](codes/d12-n0176.json) | [176](https://spherical-codes.org/code/12/176) | 0.333138870465 | 0.333138870458 | 7 | 23 / 137 | 257 |
| 12 | [177](codes/d12-n0177.json) | [177](https://spherical-codes.org/code/12/177) | 0.333139536066 | 0.333139536061 | 5 | 42 / 177 | 257 |
| 12 | [178](codes/d12-n0178.json) | [178](https://spherical-codes.org/code/12/178) | 0.333140119084 | 0.333140119080 | 4 | 23 / 70 | 257 |
| 12 | [179](codes/d12-n0179.json) | [179](https://spherical-codes.org/code/12/179) | 0.333333130623 | 0.333333130563 | 60 | 111 / 117 | 257 |
| 12 | [304](codes/d12-n0304.json) | [304](https://spherical-codes.org/code/12/304) | 0.413285497532 | 0.413285497531 | 1 | 265 / 279 | 573 |
| 12 | [305](codes/d12-n0305.json) | [305](https://spherical-codes.org/code/12/305) | 0.413872209765 | 0.413872209762 | 3 | 292 / 305 | 577 |
| 12 | [306](codes/d12-n0306.json) | [306](https://spherical-codes.org/code/12/306) | 0.415361875066 | 0.415361874558 | 508 | 290 / 299 | 586 |
| 12 | [307](codes/d12-n0307.json) | [307](https://spherical-codes.org/code/12/307) | 0.416290253162 | 0.416290252646 | 516 | 284 / 292 | 592 |
| 12 | [308](codes/d12-n0308.json) | [308](https://spherical-codes.org/code/12/308) | 0.417019349586 | 0.417019349578 | 8 | 57 / 180 | 597 |
| 12 | [309](codes/d12-n0309.json) | [309](https://spherical-codes.org/code/12/309) | 0.418325135791 | 0.418325135785 | 6 | 286 / 305 | 606 |
| 12 | [327](codes/d12-n0327.json) | [327](https://spherical-codes.org/code/12/327) | 0.427934480897 | 0.427934480445 | 452 | 66 / 105 | 681 |
| 12 | [328](codes/d12-n0328.json) | [328](https://spherical-codes.org/code/12/328) | 0.427974141578 | 0.427974137728 | 3,850 | 182 / 246 | 681 |
| 12 | [329](codes/d12-n0329.json) | [329](https://spherical-codes.org/code/12/329) | 0.428011566265 | 0.428011566201 | 64 | 220 / 326 | 681 |
| 12 | [332](codes/d12-n0332.json) | [332](https://spherical-codes.org/code/12/332) | 0.428084104525 | 0.428084104519 | 6 | 174 / 330 | 682 |
| 12 | [334](codes/d12-n0334.json) | [334](https://spherical-codes.org/code/12/334) | 0.428118524428 | 0.428118524338 | 90 | 113 / 258 | 682 |
| 12 | [337](codes/d12-n0337.json) | [337](https://spherical-codes.org/code/12/337) | 0.428196874953 | 0.428196874949 | 4 | 237 / 337 | 683 |
| 12 | [338](codes/d12-n0338.json) | [338](https://spherical-codes.org/code/12/338) | 0.428226065971 | 0.428226065963 | 8 | 141 / 274 | 683 |
| 12 | [340](codes/d12-n0340.json) | [340](https://spherical-codes.org/code/12/340) | 0.428283644082 | 0.428283644076 | 6 | 300 / 340 | 684 |
| 12 | [342](codes/d12-n0342.json) | [342](https://spherical-codes.org/code/12/342) | 0.428332707653 | 0.428332707649 | 4 | 7 / 283 | 684 |
| 12 | [343](codes/d12-n0343.json) | [343](https://spherical-codes.org/code/12/343) | 0.428334942857 | 0.428334942854 | 3 | 184 / 300 | 684 |
| 12 | [372](codes/d12-n0372.json) | [372](https://spherical-codes.org/code/12/372) | 0.442178878207 | 0.442178502867 | 375,340 | 286 / 372 | 794 |
| 12 | [411](codes/d12-n0411.json) | [411](https://spherical-codes.org/code/12/411) | 0.448427985444 | 0.448427985438 | 6 | 16 / 411 | 842 |
| 12 | [423](codes/d12-n0423.json) | [423](https://spherical-codes.org/code/12/423) | 0.451853408656 | 0.451853408648 | 8 | 1 / 421 | 870 |
| 12 | [426](codes/d12-n0426.json) | [426](https://spherical-codes.org/code/12/426) | 0.452553393496 | 0.452553393490 | 6 | 11 / 363 | 876 |
| 12 | [428](codes/d12-n0428.json) | [428](https://spherical-codes.org/code/12/428) | 0.453193631661 | 0.453193631653 | 8 | 273 / 293 | 881 |
| 12 | [430](codes/d12-n0430.json) | [430](https://spherical-codes.org/code/12/430) | 0.453749829334 | 0.453749829327 | 7 | 67 / 368 | 886 |

## Full high-dimensional scorecard

Each comparison uses the strongest embedding with poles over the seven pins. These are derived comparisons. At 48 dimensions and 320 points the LP uses the exact cap $1/12$.

| d | N | Method | Base d | Base N | Embedded ceiling | New cap | LP upper |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 33 | [82](codes/d33-n0082.json) | extended | 32 | 80 | 0.050063648373 | 0.050011696199 | 126 |
| 33 | [130](codes/d33-n0130.json) | extended | 32 | 128 | 0.085745158769 | 0.085351472354 | 194 |
| 33 | [162](codes/d33-n0162.json) | extended | 32 | 160 | 0.104233102464 | 0.101394255933 | 244 |
| 34 | [84](codes/d34-n0084.json) | extended | 32 | 80 | 0.050063648373 | 0.049492215024 | 131 |
| 34 | [102](codes/d34-n0102.json) | extended | 32 | 98 | 0.068512306246 | 0.068067145893 | 164 |
| 34 | [132](codes/d34-n0132.json) | extended | 32 | 128 | 0.085745158769 | 0.084637602074 | 204 |
| 34 | [164](codes/d34-n0164.json) | extended | 32 | 160 | 0.104233102464 | 0.098632746158 | 249 |
| 35 | [86](codes/d35-n0086.json) | extended | 32 | 80 | 0.050063648373 | 0.049118535915 | 136 |
| 35 | [104](codes/d35-n0104.json) | extended | 32 | 98 | 0.068512306246 | 0.067439999245 | 171 |
| 35 | [134](codes/d35-n0134.json) | extended | 32 | 128 | 0.085745158769 | 0.083857758951 | 213 |
| 35 | [166](codes/d35-n0166.json) | extended | 32 | 160 | 0.104233102464 | 0.096363096008 | 256 |
| 36 | [88](codes/d36-n0088.json) | extended | 32 | 80 | 0.050063648373 | 0.048665954065 | 142 |
| 36 | [106](codes/d36-n0106.json) | extended | 32 | 98 | 0.068512306246 | 0.066617048612 | 178 |
| 36 | [136](codes/d36-n0136.json) | extended | 32 | 128 | 0.085745158769 | 0.082337285941 | 220 |
| 36 | [168](codes/d36-n0168.json) | extended | 32 | 160 | 0.104233102464 | 0.094427101878 | 263 |
| 37 | [90](codes/d37-n0090.json) | extended | 32 | 80 | 0.050063648373 | 0.047996366401 | 147 |
| 37 | [108](codes/d37-n0108.json) | extended | 32 | 98 | 0.068512306246 | 0.065550266159 | 184 |
| 37 | [138](codes/d37-n0138.json) | extended | 32 | 128 | 0.085745158769 | 0.081493974072 | 229 |
| 37 | [170](codes/d37-n0170.json) | extended | 32 | 160 | 0.104233102464 | 0.092555926518 | 271 |
| 37 | [320](codes/d37-n0320.json) | projected | 32 | 310 | 0.156679743618 | 0.154480257664 | 1161 |
| 38 | [92](codes/d38-n0092.json) | extended | 32 | 80 | 0.050063648373 | 0.047217480418 | 151 |
| 38 | [110](codes/d38-n0110.json) | extended | 32 | 98 | 0.068512306246 | 0.064531106885 | 190 |
| 38 | [140](codes/d38-n0140.json) | extended | 32 | 128 | 0.085745158769 | 0.079879102511 | 236 |
| 38 | [172](codes/d38-n0172.json) | extended | 32 | 160 | 0.104233102464 | 0.090654289093 | 278 |
| 38 | [320](codes/d38-n0320.json) | projected | 32 | 308 | 0.155912493398 | 0.150047539538 | 1132 |
| 39 | [94](codes/d39-n0094.json) | extended | 32 | 80 | 0.050063648373 | 0.046508289515 | 156 |
| 39 | [112](codes/d39-n0112.json) | extended | 32 | 98 | 0.068512306246 | 0.063446424126 | 196 |
| 39 | [142](codes/d39-n0142.json) | extended | 32 | 128 | 0.085745158769 | 0.078430810178 | 242 |
| 39 | [174](codes/d39-n0174.json) | extended | 32 | 160 | 0.104233102464 | 0.089226796510 | 286 |
| 39 | [320](codes/d39-n0320.json) | projected | 32 | 306 | 0.155136249660 | 0.145561657134 | 1099 |
| 40 | [96](codes/d40-n0096.json) | extended | 32 | 80 | 0.050063648373 | 0.045839504138 | 161 |
| 40 | [114](codes/d40-n0114.json) | extended | 32 | 98 | 0.068512306246 | 0.062189178930 | 201 |
| 40 | [144](codes/d40-n0144.json) | extended | 32 | 128 | 0.085745158769 | 0.077053699157 | 249 |
| 40 | [176](codes/d40-n0176.json) | extended | 32 | 160 | 0.104233102464 | 0.087723024097 | 295 |
| 40 | [320](codes/d40-n0320.json) | projected | 32 | 304 | 0.153976249180 | 0.141298032626 | 1072 |
| 41 | [98](codes/d41-n0098.json) | extended | 32 | 80 | 0.050063648373 | 0.045113268453 | 166 |
| 41 | [116](codes/d41-n0116.json) | extended | 32 | 98 | 0.068512306246 | 0.060935146066 | 207 |
| 41 | [146](codes/d41-n0146.json) | extended | 32 | 128 | 0.085745158769 | 0.076030327776 | 257 |
| 41 | [178](codes/d41-n0178.json) | extended | 32 | 160 | 0.104233102464 | 0.086407907920 | 303 |
| 41 | [320](codes/d41-n0320.json) | projected | 32 | 302 | 0.153815905683 | 0.137066076552 | 1046 |
| 42 | [100](codes/d42-n0100.json) | extended | 32 | 80 | 0.050063648373 | 0.044697595824 | 171 |
| 42 | [118](codes/d42-n0118.json) | extended | 32 | 98 | 0.068512306246 | 0.059568187515 | 211 |
| 42 | [148](codes/d42-n0148.json) | extended | 32 | 128 | 0.085745158769 | 0.074783979304 | 264 |
| 42 | [180](codes/d42-n0180.json) | extended | 32 | 160 | 0.104233102464 | 0.084950672960 | 311 |
| 42 | [320](codes/d42-n0320.json) | projected | 32 | 300 | 0.153464009335 | 0.132385959093 | 1007 |
| 43 | [102](codes/d43-n0102.json) | extended | 32 | 80 | 0.050063648373 | 0.044241902631 | 177 |
| 43 | [120](codes/d43-n0120.json) | extended | 32 | 98 | 0.068512306246 | 0.058387780597 | 216 |
| 43 | [150](codes/d43-n0150.json) | extended | 32 | 128 | 0.085745158769 | 0.073594504240 | 272 |
| 43 | [182](codes/d43-n0182.json) | extended | 32 | 160 | 0.104233102464 | 0.083749159898 | 320 |
| 43 | [320](codes/d43-n0320.json) | projected | 32 | 298 | 0.153245781293 | 0.128176810323 | 975 |
| 44 | [104](codes/d44-n0104.json) | extended | 32 | 80 | 0.050063648373 | 0.043648235058 | 182 |
| 44 | [122](codes/d44-n0122.json) | extended | 32 | 98 | 0.068512306246 | 0.056972109601 | 220 |
| 44 | [152](codes/d44-n0152.json) | extended | 32 | 128 | 0.085745158769 | 0.072336022608 | 278 |
| 44 | [184](codes/d44-n0184.json) | extended | 32 | 160 | 0.104233102464 | 0.082522730946 | 329 |
| 44 | [320](codes/d44-n0320.json) | projected | 32 | 298 | 0.153245781293 | 0.123245462318 | 877 |
| 45 | [106](codes/d45-n0106.json) | extended | 32 | 80 | 0.050063648373 | 0.043059308332 | 187 |
| 45 | [124](codes/d45-n0124.json) | extended | 32 | 98 | 0.068512306246 | 0.055890765852 | 225 |
| 45 | [154](codes/d45-n0154.json) | extended | 32 | 128 | 0.085745158769 | 0.071077735835 | 285 |
| 45 | [186](codes/d45-n0186.json) | extended | 32 | 160 | 0.104233102464 | 0.081281795551 | 337 |
| 45 | [320](codes/d45-n0320.json) | projected | 32 | 294 | 0.153111487339 | 0.116189080008 | 744 |
| 46 | [108](codes/d46-n0108.json) | extended | 32 | 80 | 0.050063648373 | 0.042517971301 | 192 |
| 46 | [126](codes/d46-n0126.json) | extended | 32 | 98 | 0.068512306246 | 0.054783240522 | 230 |
| 46 | [156](codes/d46-n0156.json) | extended | 32 | 128 | 0.085745158769 | 0.069820355791 | 291 |
| 46 | [188](codes/d46-n0188.json) | extended | 32 | 160 | 0.104233102464 | 0.080286269268 | 347 |
| 46 | [320](codes/d46-n0320.json) | projected | 32 | 292 | 0.153111474797 | 0.108720359651 | 638 |
| 47 | [110](codes/d47-n0110.json) | extended | 32 | 80 | 0.050063648373 | 0.041995575335 | 197 |
| 47 | [128](codes/d47-n0128.json) | extended | 32 | 98 | 0.068512306246 | 0.053686857486 | 235 |
| 47 | [158](codes/d47-n0158.json) | extended | 32 | 128 | 0.085745158769 | 0.068436822769 | 296 |
| 47 | [190](codes/d47-n0190.json) | extended | 32 | 160 | 0.104233102464 | 0.078830515120 | 353 |
| 47 | [320](codes/d47-n0320.json) | projected | 32 | 290 | 0.153111465147 | 0.104659236798 | 609 |
| 48 | [112](codes/d48-n0112.json) | extended | 32 | 80 | 0.050063648373 | 0.041323695426 | 201 |
| 48 | [130](codes/d48-n0130.json) | extended | 32 | 98 | 0.068512306246 | 0.052623016571 | 240 |
| 48 | [160](codes/d48-n0160.json) | extended | 32 | 128 | 0.085745158769 | 0.067080679355 | 301 |
| 48 | [192](codes/d48-n0192.json) | extended | 32 | 160 | 0.104233102464 | 0.077623307244 | 361 |
| 48 | [320](codes/d48-n0320.json) | tetrahedra | 32 | 288 | 0.153111430666 | 1/12 | 401 |

### Signed blocks, binary codes and two shells

The last column uses the smaller of the displayed size and 1,024 for the comparison. The LP column always uses the full stated cap. [Exact source sizes and both comparisons](lifts/comparisons.csv)

| d | N | Family | Exact cap | LP upper | Beats poles |
|---:|---:|---:|---:|---:|---:|
| 33 | 768 | packs | 1/5 | 1914 | yes |
| 34 | 832 | packs | 1/5 | 2139 | yes |
| 35 | 896 | packs | 1/5 | 2387 | yes |
| 36 | 912 | packs | 1/5 | 2660 | yes |
| 37 | 1040 | packs | 1/5 | 2960 | yes |
| 38 | 1072 | packs | 1/5 | 3289 | yes |
| 39 | 1120 | packs | 1/5 | 3652 | yes |
| 40 | 1152 | packs | 1/5 | 4050 | yes |
| 41 | 1312 | packs | 1/5 | 4489 | yes |
| 42 | 1344 | packs | 1/5 | 4972 | yes |
| 43 | 1376 | packs | 1/5 | 5504 | yes |
| 44 | 1408 | packs | 1/5 | 6090 | yes |
| 45 | 1584 | packs | 1/5 | 6737 | yes |
| 46 | 1616 | packs | 1/5 | 7452 | yes |
| 47 | 1648 | packs | 1/5 | 8243 | yes |
| 48 | 1680 | packs | 1/5 | 9120 | yes |
| 35 | 128 | binary | 3/35 | 219 | no |
| 35 | 256 | binary | 1/7 | 710 | yes |
| 36 | 256 | binary | 1/9 | 352 | yes |
| 37 | 256 | binary | 5/37 | 704 | yes |
| 37 | 512 | binary | 7/37 | 2439 | yes |
| 38 | 512 | binary | 3/19 | 1469 | yes |
| 39 | 512 | binary | 7/39 | 2490 | yes |
| 40 | 1024 | binary | 1/5 | 4050 | yes |
| 41 | 1024 | binary | 9/41 | 6984 | yes |
| 42 | 256 | binary | 1/7 | 1352 | no |
| 42 | 512 | binary | 4/21 | 4092 | yes |
| 43 | 512 | binary | 7/43 | 2579 | yes |
| 44 | 256 | binary | 3/22 | 1324 | yes |
| 44 | 512 | binary | 2/11 | 4144 | yes |
| 45 | 256 | binary | 1/9 | 640 | yes |
| 45 | 512 | binary | 7/45 | 2612 | yes |
| 45 | 1024 | binary | 1/5 | 6737 | yes |
| 46 | 512 | binary | 3/23 | 1307 | yes |
| 46 | 1024 | binary | 5/23 | 12211 | yes |
| 47 | 1024 | binary | 9/47 | 6709 | yes |
| 48 | 1024 | binary | 1/6 | 4257 | yes |
| 45 | 1616 | splice | 1/5 | 6737 | yes |
| 46 | 1648 | splice | 1/5 | 7452 | yes |

