# Constant-weight and permutation code bounds

29 December 2026 UTC · CPU only · Hamming distance throughout

The strongest constant-weight upper result is **A(33,10,7) ≤ 134**. The proof below uses two counts of uncovered triples. The best upper bound I located was 136. Three explicit distance-four codebooks improve the located lower bounds at weight nine. The permutation witnesses include **494 permutations of 19 letters** with at most two agreements per pair.

No new unrestricted binary record survived comparison with later sources.

## Law 4 comparison

N1 means a strict numerical improvement over all comparable figures located in this audit. The designation is conditional on the search coverage. It makes no claim of first discovery, acceptance by a table maintainer, novelty of a method or optimality. N0 covers reproduction, matches and static-table improvements already equaled or surpassed elsewhere.

I reserve N2 for an independently established stronger novelty claim and assign none. The archive contains additional valid intermediate bounds with no priority claim.

| Class | Quantity | Pinned table | Strongest located comparator | Verified here |
|---|---|---:|---:|---:|
| N1 | A(21,4,9) lower | 17,177 | 17,177 | **17,190** |
| N1 | A(23,4,9) lower | 41,413 | 41,413 | **41,445** |
| N1 | A(24,4,9) lower | 59,904 | 59,908 | **59,981** |
| N1 | A(33,10,7) upper | 146 | 136 | **134** |
| N1 | M(19,17) lower | 343 | 361 reported | **494** |
| N1 | Direct permutation upper bounds | Smith and Montemanni | 13 cases below | 13 reductions |
| N0 | A(17,6) lower | 260 | 262 | 262 |
| N0 | A(18,4) upper | 6,551 | 6,543 reported | 6,550 |
| N0 | A(19,4) upper | 13,102 | 13,081 reported | 13,100 |
| N0 | M(6,4) exact | 120 | 120 | 120 |
| N2 | None | | | |

The comparisons concern distinct cells. The 135 intermediate certificate for A(33,10,7) and consequences of shortening are not counted as separate discoveries. [Results](certificates/results.csv) records every checked value and payload hash. [Prior-art notes](prior_art/AUDIT.md) explain the scope of the search, including inaccessible sources.

## Why 135 words are impossible

Suppose there are 135 blocks of size seven on 33 points. A larger code would contain such a subcode. Two distinct blocks meet in at most two points, so every triple of points occurs at most once. For a pair of points p let λ(p) count the blocks containing p. The five remaining points of these blocks are disjoint, so λ(p) ≤ 6.

Fix a block X. Call a block meeting X in exactly two points a neighbor. For any fixed two points outside X, at most three neighbors contain both. Their pairs in X must be disjoint. A fixed exterior point y therefore occurs in at most floor(25 × 3 / 4) = 18 neighbors, as every neighbor through y has four other exterior points. Each neighbor has five exterior points.

Hence X has at most floor(26 × 18 / 5) = 93 neighbors.

Let B count pairs of multiplicity six. Summing over all 528 pairs gives

\[
\sum_p\lambda(p)=135\cdot21,\qquad
\sum_p\lambda(p)(\lambda(p)-1)\le 135\cdot93.
\]

The second sum counts ordered neighboring blocks exactly once. Consequently

\[
0\le \sum_p (\lambda(p)-5)(\lambda(p)-6)
\le 135(93-210)+30\cdot528=45.
\]

Each pair of multiplicity at most four contributes at least twice its deficit from five. Thus the total deficit is at most 22. Balancing all multiplicities about five yields **B ≤ 135 × 21 − 5 × 528 + 22 = 217**. This count alone excludes size 136, for which the right side of the shifted inequality would be negative.

Now let y be any point of degree r. Write U(y) for the pairs away from y that form an uncovered triple with y. The r blocks through y cover disjoint collections of 15 such pairs, leaving |U(y)| = 496 − 15r. Every block avoiding y contains at least three members of U(y). Indeed at most 18 of its 21 pairs can be covered with y by the exterior-point count above. Hence

\[
3(135-r)\le\sum_{p\in U(y)}\lambda(p)\le6(496-15r).
\]

This forces r ≤ 29. Since the degree sum is 945, at least 945 − 33 × 28 = 21 points have degree 29. For each of these points, U(y) has 61 members whose multiplicities sum to at least 318. At least 318 − 5 × 61 = 13 members have multiplicity six. A pair of multiplicity six belongs to exactly one U(y), since its six blocks cover 30 of the other 31 points.

Therefore **B ≥ 21 × 13 = 273**, contradicting B ≤ 217. This proves the result. The [incidence certificate](certificates/incidence.json) records the integer steps. The verifier also checks a separate three-point dual giving 135.

## Constructions

### Weight nine

The products combine [Brouwer and Etzion's partitions](https://www.win.tue.nl/~aeb/preprints/cw4p.pdf) with a reserved pair as in [Etzion and Bitan](https://etzion.net.technion.ac.il/files/2016/02/P41.pdf). The [generator](search/cw_products.py) reads nine [numerical colorings](prior_art/cw_inputs.json). Pair color classes in decreasing order of size and concatenate their Cartesian products.

A change inside a class costs at least four bits. Across paired classes both halves change and each costs at least two. A change of two or more in left weight costs at least two bits on each side.

| n | Split | Left weights | Layer sizes in the same order |
|---:|---|---|---|
| 21 | 10 + 11 | 0, 2, 4, 6, 7, 8 | 5, 1,545, 12,012, 3,570, 13, 45 |
| 23 | 11 + 12 | 1, 2, 3, 5, 7, 9 | 447, 80, 15,708, 23,225, 1,980, 5 |
| 24 | 12 + 12 | 0, 2, 4, 6, 7, 8 | 20, 4,752, 36,157, 18,480, 80, 492 |

For lengths 21 and 23, cycle nine points of the eleven-point side. Its nine triple classes of size 17 avoid the fixed pair, and its singleton classes omit both fixed points. The fixed pair differs in at least three bits from either neighboring family. This adds 13 words at length 21. At length 23 it adds 80 at a cost of 48. For length 24 the right side uses nine classes of 20 triples.

Reserving the pair adds 80, initially sacrificing 14 words. A permutation of the left coordinates permits 11 of those words to return after a containment test. The improvement over [Gupta's 59,908](https://zenodo.org/records/25575599) is 73.

Cyclic search recovered A(31,12,8) ≥ 31. Exhaustive low-conflict enumeration and a tabu walk extended a published size-50 seed at (25,10,8) to 51, matching the current table. None of these search limits proves an upper bound.

### Permutations

Over the field modulo 19 take the permutation

`f = (0,1,5,17,3,8,14,7,13,2,9,11,10,6,16,4,18,12,15)`.

Use all 361 maps x ↦ f(x+t)+u and 133 maps x ↦ ax+b with all intercepts and slopes 2, 6, 9, 11, 14, 16, 17. For each nonzero t, no value of f(x+t) − f(x) occurs more than twice. The same holds for f(x) − ax for each chosen slope. Two distinct affine maps agree at most once. The exhaustive histogram is 30,324 pairs at distance 17, 56,677 at 18 and 34,770 at 19.

The [C11 search](search/perm_orbits.c) fixes f(0)=0, f(1)=1 and tries f(7x)=m f(x) with m equal to 7 or 11. Among 2 × 5! × 3⁵ = 58,320 candidates, 242 passed the difference test. The best allowed seven slopes. [Bereg et al.](https://arxiv.org/pdf/1804.03768#page=8) report a general estimate giving 361 here. The [comparison audit](prior_art/perm_audit.md) explains the citation ambiguity.

The smaller projective-line example realizes the known optimum M(6,4)=120, with a matching dual.

### Unrestricted binary codes

| n | d | Size | Construction |
|---:|---:|---:|---|
| 17 | 4 | 3,072 | Parity extension of 96 cosets of size 32 |
| 17 | 6 | 262 | Tabu switching on a Nordstrom-Robinson core and six extra words |
| 24 | 10 | 136 | Two-generator action on complementary pairs |
| 25 | 8 | 4,096 | Split one extended Golay coordinate into two with prescribed XOR |
| 26 | 10 | 384 | Six compatible cosets of a 64-word translation kernel |
| 27 | 12 | 128 | Linear control from two cosets after adding a coordinate |

The 262-word witness starts from [Nijatzz's public construction](https://leapsinbounds.org/constants/binary-code-17-6/). The output shares 252 words with that source. The distance-six pair counts are 11,092 and 11,095 respectively, so the witnesses are inequivalent. The [rebuild script](search/bin_build.py) also offers bounded attempts at sizes 263 and 137 for (17,6) and (24,10).

Those attempts found no improvement. The 27-bit control is admissible in the unrestricted table. No claim concerns linear code dimension.

## Permutation upper bounds

The following direct certificates use the integer projection method of [Crick](https://github.com/Keven-Crick/permutation-codes-beyond-character-bound) and character positivity.

The [comparison](prior_art/action_comparison.csv) uses [Smith and Montemanni, Table 2](https://www.academia.edu/98364933/A_new_table_of_permutation_codes) and [Bogaerts, Tables 1 and 2](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v17i1r135/pdf/). The N1 label concerns the numerical ceilings relative to the located records. The projection method is prior work.

| n | d | Located upper | Verified upper |
|---:|---:|---:|---:|
| 9 | 5 | 7,128 | 6,881 |
| 9 | 6 | 1,962 | 1,936 |
| 10 | 5 | 64,800 | 63,397 |
| 10 | 6 | 16,941 | 16,550 |
| 10 | 7 | 4,699 | 4,663 |
| 12 | 7 | 361,396 | 355,749 |
| 13 | 6 | 21,621,600 | 20,673,813 |
| 13 | 7 | 4,163,390 | 4,075,478 |
| 13 | 8 | 879,493 | 872,305 |
| 14 | 6 | 302,702,400 | 255,354,718 |
| 14 | 7 | 58,287,460 | 53,284,802 |
| 14 | 8 | 12,312,902 | 9,767,289 |
| 14 | 9 | 2,162,160 | 2,075,617 |

The other four action certificates reproduce 892 and 32,127 at (8,5) and (9,4), or fall short of Crick at (7,4) and (8,4). For (14,6) the floating search suggested 255,354,717. Exact replay rejected it. The saved coefficients prove 255,354,718. The 24 additional permutation shortenings through length 20 are consequences only.

## Verification and scope

[Proof details](PROOFS.md) give the three-point normalization, integer moment cuts, character identities and residual tests. The standalone [verifier](verify_exact.py) checks 13 witnesses covering **2,818,752,237 unordered pairs**, 43 three-point duals, 55 character duals, 17 integer action duals, one incidence proof and 29 recursions.

The 39 constant-weight three-point duals all improve the frozen page. For 38 of those cells, other located work already matches or beats the result. The four binary duals give A(17,6) ≤ 340, A(18,4) ≤ 6,550, A(21,6) ≤ 4,096 and A(23,10) ≤ 150. None establishes a new binary record.

Run `python3 -I -B verify_exact.py --expect REPORT.md`. The default run checks the same mathematics without looking up this report. Forty corruptions must be rejected. [R4](R4.txt) is the common stdout of the three prescribed modes. [Staging](STAGING.md) lists the clean files. The numerical input to this report is the results ledger with SHA-256

`730b7640a5fd71163d3cb9041da39183d3850efe7a790effb3564e23d5994321`.

The searches cover selected cells in the requested ranges. They do not settle the full tables. Every comparison is dated. A new source can change a priority label without changing any proof.
