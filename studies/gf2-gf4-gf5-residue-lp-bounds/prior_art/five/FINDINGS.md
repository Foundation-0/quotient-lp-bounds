# GF(5) prior bounds and projective line certificates

Checked 29 December 2026 UTC. [All claim rows](../../certificates/claims.csv) with field size five were compared with [these prior bounds](bounds.csv). The source column in the latter identifies the comparison. No numerical upper bound from this audit is needed for the mathematical proof.

## Scope and result

The live Grassl table spans all 8,515 pairs with $1\le d\le n\le130$. Invert the distance bounds by taking the greatest dimension that permits distance at least $d$. There are 5,911 open pairs. The literature and databases below give stricter ceilings in 2,845 places after elementary implications. This count measures the comparison data, independently of which claims were certified here.

Of 2,462 strict Grassl improvements, **2,438 have an earlier bound or an elementary implication of one**. The [other 24](targets.csv) are N1 candidates. Thirteen use split weights, eleven use line residues. These are counts of table cells. For example, the exclusion of $[69,57,9]_5$ also implies the one at $[70,57,10]_5$ by puncturing. No claim of independent priority for each consequence is intended.

- The University of Salzburg [MinT table](http://mint.sbg.ac.at/table.php?i=c&b=5&col=2&mode=bd&opt=&de=1&p=sdn&minx=1&miny=1&dx=130&dy=17) already supports 2,430 of the 2,438. MinT uses $s,n,d$ for length, dimension and distance. The comparison uses its upper bound on $n$ in eight distance ranges. The site gave a database update date of 2024-09-05. The source uses HTTP.
- The [Sambale quinary table](https://sambale.be/codebounds/q5.html) stops at length 32. Its [companion paper and data](https://github.com/BenjaminSambale/codebounds/tree/7f423dc37a6f4aed8e827b40a57a55e330a087c5/paper) go further. The audit includes the four files named `changes.csv` in that directory and its `lp_sweep`, `lp_dual` and `lp_large` subdirectories. They supply respectively 793, 1,845, 600 and 33 quinary distance rows, with overlaps. The first and third lists account for the six additional N0 dimension improvements at $(n,d)=(62,24),(64,27),(64,28),(65,23),(65,27),(66,27)$.
- [Feulner, Table 2 and Theorem 3](https://www.algorithm.uni-bayreuth.de/en/team/Feulner_Thomas/icmcta_preprint.pdf) account for the last two N0 rows. Table 2 lists distance **ceilings**. Its $d_5(47,37)\le7$ implies $d_5(57,47)\le7$ by ten shortenings. The theorem excludes $[16,6,9]_5$. A hypothetical $[60,7,\ge44]_5$ with true minimum $t$ has a residual of length $60-t\le16$, dimension six and distance at least $\lceil t/5\rceil\ge9$. Padding contradicts the theorem. This explains the tag `Derived` for $(60,44)$.

The sole N1 equality here is $k_5(59,44)=5$. The [Grassl entry at dimension six](https://www.codetables.de/BKLC/BKLC.php?q=5&n=59&k=6) reports distance 42–44. Its ceiling 44 comes from an earlier limit for length 14 at dimension five. Feulner's dimension-six exclusion in the preceding paragraph does not apply to the dimension-five residual at length 15. MinT permits dimension six. The other two equalities in the claims file, at $(98,5)$ and $(123,94)$, already have the required upper bounds at MinT. The latter is also [VerifyHash's first root exclusion](https://doi.org/10.5281/zenodo.25441085).

## Other comparisons

- [Maruta's dimension-four summary](https://mars39.lomo.jp/opu/griesmer.htm) and [dimension-five table](https://mars39.lomo.jp/opu/bound5_5.htm) give minimum lengths. The audit uses the lower endpoint of each interval. The addendum at $d=82$ for dimension four takes precedence over the older exception list. [Kurz, Landjev and Rousseva](https://arxiv.org/abs/2108.04871) describe and repair a gap in the original nonexistence proof at $[104,4,82]_5$.
- [Daskalov and Metodieva, Theorems 4–6](https://www.math.bas.bg/smb/2001_2003_PK/2003/pdf/156-161.pdf) give 50 exclusions, all included in the audit. [Daskalov, Hristov and Metodieva, Theorems 7–10](https://doi.org/10.1016/S0012-365X(03)00126-2) also give the bound at $(n,k)=(124,5)$ already in Grassl. Several excluded triples differ from these targets by a single puncture, including $(114,6,88),(119,6,92),(75,9,54),(126,10,93)$. Excluding the longer code at the higher distance does not exclude its punctured parameters.
- Both [VerifyHash v1.29](https://doi.org/10.5281/zenodo.25441085) and [v1.32](https://doi.org/10.5281/zenodo.25442330) have quinary certificates. The audit uses all 45 and 17 quinary roots from the two releases. Their exact URLs are in [the receipts](receipts.jsonl). The latter roots start at length 145 and add no stricter limit in scope.
- For each upper limit $k_5(a,b)\le u$ the script propagates $k_5(n,d)\le u+\max(0,n-a-d+b)$ for $d\ge b$ by puncturing, shortening and padding. It also applies minimum-word residuals and Construction $Y_1$ to the combined table until stable. For $Y_1$, if the current distance ceiling for the dual is $v\le k$, some dual word has weight $w\in[1,v]$. The indicated columns have rank at most $w-1$, so the shortened code has dimension at least $k-w+1$. Take the largest ceiling at $(n-w,k-w+1)$ over those possible weights. These deductions use prior limits only. The resulting conservative comparison avoids treating an immediate corollary as a new result.

## Targeted literature searches

The [OpenAlex searches](queries/) covered all 24 excluded triples twice. One pass used comma-separated triples with quinary, GF(5), F5 or 5-ary and code or codes. A second used spaces after commas and linear code, linear codes, Griesmer or arc without a field restriction. Both passes gave zero hits in titles and abstracts. A control query for three known triples recovered [Ward's exclusion](https://doi.org/10.1023/A:1008356719912) of $[207,4,165]_5$ but missed both other examples. This demonstrates why the queries alone cannot certify novelty.

The [field survey](queries/survey.json) returned 12 records. The [method scan](queries/lines.json) returned 58, and [DataCite](queries/datacite.json) returned 107 records for 2024–2026, including duplicates and unrelated fields. Additional web and arXiv searches covered the numerical triples, minimum lengths, six-dimensional codes, $(59,15)$-arcs in $\mathrm{PG}(5,5)$, sets with every six points independent in $\mathrm{PG}(8,5)$, MacWilliams constraints, extension and modular projective arcs. Relevant precedents include [Maruta's bibliography](https://mars39.lomo.jp/opu/papers.html), [the geometry of modular arcs](https://doi.org/10.1007/s10623-023-01290-w) and [the quinary minimum-length paper](https://doi.org/10.1016/j.disc.2015.01.010). No matching earlier exclusion for the 24 candidates was located. Publication priority, unindexed results, alternate parameterizations and more elaborate implications of earlier work remain open.

## Reproduction

Run these commands from the project root.

```sh
python3 -I -B -W error prior_art/five/compare.py
python3 -I -B -W error prior_art/five/citations.py
python3 -I -B -W error prior_art/five/small_lines.py
```

The first script rebuilds the CSV from the [parsed tables](tables.jsonl). The second checks all GF(5) claim labels against the CSV and matches the N1 list to both sets of echoed search terms. The receipts retain raw byte counts, URLs, retrieval times and SHA-256 values. The original response bytes are omitted. Rechecking a raw hash requires a fresh identical response. To refresh separately, give `compare.py --fetch` or `citations.py` a new directory as an argument. The former requires curl and pdftotext. The latter uses curl via the shared bibliographic query script.

The final script tests 1,190 nonzero GF(5) subspaces of lengths one through four by enumerating reduced row echelon forms. It checks orbit sizes, projective partitions and the residue sum at all 39,066 point-line incidences. It also independently verifies every record of [the residue search](qr.jsonl) using integer binomial coefficients and a five-step minimization over possible residue sums. Sixteen direct exclusions survive this search, five of which also have selected split proofs. The main verifier checks the selected certificate for each claim. To repeat the proposals after generating the ordinary GF(5) sweep, run `python3 -B prior_art/five/qr.py work/base5.jsonl work/residues.jsonl` with the same solver environment. This search uses the comparison table to select targets.
