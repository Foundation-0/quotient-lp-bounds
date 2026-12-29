# Subspace and covering codes: exact bounds study

**29 December 2026.** Four unconditional bounds improve the strongest comparators located in this audit. All four concern open intervals. No new exact value or strict constructive improvement was established.

| Parameter | Located bound | Certified here | Improvement | Grade and comparator |
|---|---:|---:|---:|---|
| \(A_3(10,6;4)\) | ≤ 558,739 | **≤ 558,731** | 8 | N1 · [HKKW, App. B](https://arxiv.org/pdf/1601.02864v3) |
| \(A_4(10,6;4)\) | ≤ 17,110,273 | **≤ 17,110,259** | 14 | N1 · [HKKW, App. C](https://arxiv.org/abs/1601.02864v3) |
| \(A_5(10,6;4)\) | ≤ 246,503,751 | **≤ 246,503,728** | 23 | N1 · [Kiermaier–Kurz, Thms. 1 and 5](https://arxiv.org/pdf/1707.00650v4), evaluated at \(q=5\) |
| \(K_2(27,2)\) | ≥ 380,496 | **≥ 380,673** | 177 | N1 · [Kéri, p. 1](https://old.sztaki.hu/~keri/codes/2_tables.pdf) |

**Audit scope.** N1 means strictly better than every comparator located for that endpoint. The [Bayreuth API requests](prior_art/bayreuth_requests.txt) timed out over HTTP and HTTPS. Published tables from the database authors, [Kurz’s December survey](https://arxiv.org/pdf/2112.11766v4), later binary bounds and explicit theorem evaluations supply the subspace comparisons. Kéri’s two tables and supplementary sources were downloaded. All 287 rows have comparisons. Live Bayreuth equality and absence of other prior art remain unverified. See the [source ledger](prior_art/README.md) for dates, links and conflicts, including historical construction claims retained as conservative thresholds.

## What the search proved

[The exact table](results.csv) covers 128 Grassmann cells over \(q=2,3,4,5\), \(6\le n\le13\), \(d=4,6\), \(k=3,4\), and 159 covering cells from length 1 through the requested maxima. `prior_L/U` are comparison thresholds. `proved_L/U` contain the bounds established by this package. Blank endpoints have no submitted witness. `LP_value` is the rational Grassmann upper bound before sharpening or the rational covering lower bound before rounding. `LMRD_only_U` applies only to codes containing a full lifted MRD subcode.

| Endpoint | Certified | N1 | N0 match | N0 weaker |
|---|---:|---:|---:|---:|
| Subspace lower, constructions | 34 | 0 | 32 | 2 |
| Subspace upper, duals and counting | 128 | 3 | 123 | 2 |
| Covering lower, duals and counting | 159 | 1 | 46 | 112 |
| Covering upper, constructions | 31 | 0 | 31 | 0 |

Both endpoints coincide here for 23 subspace and 5 covering cells, all known. The binary \(A_2(8,4;4)\) interval is **5,021–6,477**. We reproduce both endpoints. The smaller 257 belongs to \(A_2(8,6;4)\), for which the literature establishes equality. We construct 257 and prove only the unrestricted ceiling 289. The full-lift restriction would give 4,797 at distance four. Our 5,021-word construction deletes some lifted words before augmenting.

## Why the three subspace ceilings hold

Write \([i]=(q^i-1)/(q-1)\), \(V=[4]\), \(L=[3]\), \(A=[9]/L\). A larger code could be trimmed to size \(M\) one above the claimed ceiling. Its 4-spaces meet pairwise in dimension at most one. Through any point \(x\) the quotient gives disjoint 3-spaces, hence at most \(A\) words. Let \(r_x\) be the deficit from \(A\), \(m=\max r_x\) and \(D=\sum r_x=A[10]-MV\). Exactly \(Lr_x\) lines through \(x\) are uncovered, and every point on such a line has positive deficit.

The deficit mass \(H\) in a hyperplane is \(D\bmod q^3\), since a 4-space loses zero or \(q^3\) points. Take a uniform linear form conditioned to equal 1 on a representative of \(x\), and take its kernel. Then \(Z=qH-D+r_x\) has mean zero and lies in the residue class \(u=(q-1)D+r_x\bmod T\) with \(T=q^4\). Averaging \((Z-u)(Z-u+T)\ge0\) gives \(\operatorname{Var}(Z)\ge u(T-u)\). Off \(x\), zero events for two points are independent unless both lie on a line through \(x\), where they are mutually exclusive.

* **Maximum deficit.** At a point of deficit \(m\), remove its mass and one copy of every other point on its uncovered lines. Each line loses one kernel point. The remaining mass is \(D-mV\ge0\) and the centered variable is unchanged. Nonpositive covariances give \(\operatorname{Var}(Z)\le(q-1)m(D-mV)\).
* **All deficits.** Set \(a=(q-1)D\bmod T\), \(c=a(T-a)\) and \(B=(q-1)D-T+2a-(q-2)\). Apply the same lower estimate with representative \(a+r_x\), multiply by \(r_x\), and sum. Retain the negative covariance terms on uncovered lines. Writing \(Q=\sum r_x^2\), using \(\sum r_x^3\ge Q\) gives \(\sum_\ell P_\ell\le BQ-cD\), where \(P_\ell\) sums the ordered distinct triple products of deficits on each uncovered line. Their line sums \(S_\ell\) total \(LQ\) and their number is \(LD/(q+1)\). Thus \(\sum_\ell(LP_\ell-BS_\ell+(q+1)c)\le0\). Each summand is affine in each argument separately, so its minimum occurs with every deficit either 1 or \(m\).

The following entries exhaust \(1\le m\le\lfloor D/V\rfloor\). The first gap is the variance lower bound minus its upper bound. The second is the minimum line summand. Either positive gap contradicts the proposed size.

| \(q\) | Excluded \(M\) | \(D\) | Variance cases \(m\) | Least gap | Line cases \(m\) | Least gap |
|---:|---:|---:|---|---:|---|---:|
| 3 | 558732 | 388 | 1–2, 8–9 | 336 | 3–7 | 228 |
| 4 | 17110260 | 1425 | 1–4, 14–16 | 339 | 5–13 | 4872 |
| 5 | 246503729 | 4182 | 1–5, 23–26 | 546 | 6–22 | 3864 |

This extends a [binary conditional deficit argument](https://raw.githubusercontent.com/karma012382/binary-subspace-codes-lean4-v1/v1.0.2/MANUSCRIPT.pdf). [Full proof](search/subspace_proofs.md) gives the covariance expansion, the exact Grassmann spectral recurrence, anticode count, recursive Johnson sections, divisible-length descent, partial spreads and the restricted lift bounds. The [certificate](certificates/subspace_upper.json) includes 36 auxiliary sections. The verifier recomputes every labelled corner.

## Why the binary covering floor holds

Extend each word to even parity in length 28. Every even test vector remains covered within radius two. For each such root count differing supports of sizes 0, 2 and 4 by \(h,k,a\), and let \(Y\) count disjoint ordered pairs of supports of size 2 then 4. We have
\[
 (1-h)(2623k+242a-16958)+Y\ge0.
\]
Only \(h=0,\ 1\le k\le6\) needs checking. Choose \(v=28-2k\) coordinates outside all size-two supports. Flipping any pair forces a size-four support containing both. This requires at least \(p=v\lceil(v-1)/3\rceil\) incidences there, so \(a\ge\lceil p/4\rceil\). At least \(p-3a\) four-sets lie entirely there, giving \(Y\ge k\max(0,p-3a)\). The resulting lower bound for \(2623k+242a+Y\) increases with \(a\). Its six minima are 16958, 16958, 17418, 19102, 19784 and 20698.

For a code of size \(M\) write \(T=2^{27}/M\) and \(y_i\) for ordered distance counts divided by \(M\). Each disjoint pair corresponds to extended distance six with \(\binom62=15\) possible roots. Summing and dividing by \(M\) gives
\[
5963402-2623(y_1+y_2)-242(y_3+y_4)+15(y_5+y_6)-16958T\ge0.
\]
With weight \(1/16958\) on this inequality, 19 Krawtchouk rows and four products of nonnegative slacks cancel every nonconstant distance variable. The [exact dual](certificates/cover_lower.json) gives
\[
T\le17937191/50874,\qquad
M\ge\left\lceil6828192694272/17937191\right\rceil=380673.
\]
[Full derivation](search/lower.md) includes the van Wee type excess cuts, parity and pair counts, Fourier positivity and the rational summation rule. The argument allows nonlinear codes. Numerical optimization only selected candidate dual supports.

## Witnesses and verification

* [Subspace search](search/subspace.md) combines lifted Gabidulin graphs, echelon layers, linkage, parallelism, expurgation and Singer orbits with Frobenius symmetry. It reproduces \(A_3(7,4;3)\ge6995\) and \(A_2(10,6;4)\ge4173\). The binary Singer constructions at lengths 8 and 9 give 1,275 and 5,694 against unrestricted 1,353 and 5,986.
* [Covering search](search/covering.md) uses weighted tabu moves, quotients, group orbits and amalgamation. It attains 2,912 at \(K_2(18,2)\) and 1,984 at \(K_2(20,3)\), both previously achieved. The football-pool witnesses for lengths 6–9 have sizes 73, 186, 486 and 1,269. The 72-word length-six trial left two vectors uncovered. It gives no impossibility proof. The published interval remains 71–73.
* The [independent verifier](verify_subspace_covering_exact.py) checks RREF and rank, computes projective intersections for every one of 66,118,955 unordered pairs across 32,829 matrices, and exhausts 2,459,065 Hamming vectors across 31 covers with zero misses. It checks all 323 certificate rows using integers and rational arithmetic. [R4](R4.txt) records 33/33 rejected mutations and [identical output in three modes](R4_modes.sha256). See [STAGING.md](STAGING.md) for reproduction.

