# Numerical prior bounds

On 29 December 2026 UTC we compared every open Grassl dimension interval in scope with [MinT](http://mint.sbg.ac.at/table.php?i=c) and with the overlapping sources below. The comparison contains **28,085 open cells** and **9,908** have a prior upper bound below Grassl. This counts the comparison data independently of the subset reproduced or improved by the new certificates.

[Comparison rows](bounds.csv) · [Source receipts](snapshots/receipts.jsonl) · [Numerical tables](snapshots/tables.jsonl) · [Offline reconstruction](compare.py) · [Claim list](../certificates/claims.csv)

| Number of cells with a lower ceiling | GF(2), 129–256 | GF(7), 1–100 | GF(8), 1–130 | GF(9), 1–130 |
|---|---:|---:|---:|---:|
| Open Grassl intervals examined | 11,307 | 3,627 | 6,501 | 6,650 |
| MinT | 0 | 541 | 2,440 | 2,402 |
| Sambale web tables | 0 | 44 | 43 | 13 |
| Sambale supplementary files | 420 | 395 | 1,143 | 1,498 |
| VerifyHash | 2,502 | 76 | 1,040 | 1,026 |
| Feulner | 0 | 112 | 33 | 0 |
| Maruta | 0 | 11 | 2 | 52 |
| Ball plane arcs | 0 | 0 | 0 | 49 |
| Projective 3-space cap bound | 0 | 8 | 0 | 0 |
| Thornburgh | 2 | 0 | 0 | 0 |
| Gökdemir | 27 | 0 | 0 | 0 |
| Levenshtein | 3,731 | 65 | 1,206 | 1,109 |
| Derived by closing the combined bounds | 1,796 | 0 | 0 | 0 |
| **Union** | **4,111** | **702** | **2,532** | **2,563** |

Rows overlap. A zero includes cases outside a source's range. The binary comparison uses the entire shorter range for auxiliary implications, including Grauman's results and 90 binary exclusions from PR #35. No binary cell below length 129 is a claim of this study.

## Reading a classification

In [claims.csv](../certificates/claims.csv), `prior` is the minimum of Grassl's upper endpoint and all recorded ceilings at that field, length and distance. A proved bound is **N0** if some comparison ceiling is as strong or stronger. The `matches` column lists those sources. **N1** means a strict improvement over the numerical comparisons located in this audit. It is provisional. For ordinary LP in particular the classical method already implies the bound whenever the computation succeeds. A missing numerical table entry does not make the method new. Different parameterizations, inaccessible datasets, unpublished work and additional deductions from the literature could change the classification. No literature record enters a mathematical exclusion proof.

## Tables and published exclusions

* The [Grassl grids](../data/) and [Sambale web tables](https://sambale.be/codebounds/) give distance ceilings at fixed length and dimension. Take the largest dimension permitting the requested distance. Sambale tabulates binary lengths through 128 and the other three fields through 32. We also converted all relevant rows from [four supplementary change lists](https://github.com/BenjaminSambale/codebounds/tree/7f423dc37a6f4aed8e827b40a57a55e330a087c5/paper) in the paper directory, `lp_sweep`, `lp_dual` and `lp_large`. They include 626 binary, 440 septenary, 1,244 octary and 1,539 nonary rows with possible overlaps. The [paper](https://github.com/BenjaminSambale/codebounds/blob/7f423dc37a6f4aed8e827b40a57a55e330a087c5/paper/codetables.pdf) also discusses which entries use earlier literature. For example, its larger-length theorem already excludes $[54,8,41]_7$, $[60,8,46]_7$, $[61,9,47]_8$, $[68,9,53]_8$ and $[49,4,42]_9$.
* [MinT](http://mint.sbg.ac.at/table.php?i=c&b=7&col=2&mode=bd&opt=&de=1&p=sdn&minx=1&miny=1&dx=100&dy=25) supplies dimension bounds directly. Its variables $s,n,d$ denote length, dimension and distance. The 30 requests cover each of the 54,976 pairs across the four full grids exactly once after discarding entries with distance above length. The server uses HTTP. Its page reported a database update on 2024-09-05. [Brouwer's separate table of unrestricted binary codes](https://aeb.win.tue.nl/codes/binary-1.html) ends at length 28. Many linear bounds from Brouwer also enter via Grassl and MinT.
* The [VerifyHash releases](https://github.com/verifyhash/coding-theory-records/tree/v1.33.0/releases) checked were [447](https://doi.org/10.5281/zenodo.25441085), [449](https://doi.org/10.5281/zenodo.25441638), [452](https://doi.org/10.5281/zenodo.25442280), [453](https://doi.org/10.5281/zenodo.25442330) and [454](https://doi.org/10.5281/zenodo.25442377). Their respective counts of relevant roots are 85, 215, 35, 33 and 74. The capture script evaluates their rational polynomials, checks signs and converts the exact bound $B$ to the *least* $k$ with $q^k>B$. Six roots exclude a smaller dimension than their labels suggest. For instance at $(q,n,d)=(2,197,66)$ one excludes dimension 54 in place of the printed 55. These corrections leave the combined comparison unchanged because of overlapping results. We retain only numerical exclusions. Rechecking the source polynomials requires a fresh fetch.
* [Feulner, Table 2](https://www.algorithm.uni-bayreuth.de/en/team/Feulner_Thomas/icmcta_preprint.pdf#page=8) gives upper distances. We add one to get the first excluded distance for the three binary, eight septenary and four octary entries. The column $[30,23,6]$ is octary, as is clear from the $[30,23,7]_8$ exclusion in Table 1.
* [Maruta's dimension-three exceptions](https://mars39.lomo.jp/opu/griesmer.htm) supply 60 exclusions at Griesmer length. For dimension four, use the lower endpoint $L$ of each shortest-length interval to exclude length $L-1$. The [GF(7)](https://mars39.lomo.jp/opu/bound7_4-1.htm), [GF(8)](https://mars39.lomo.jp/opu/bound8_4.htm) and [GF(9)](https://mars39.lomo.jp/opu/bound9_4-1.htm) extracts cover distances 1–140, 1–160 and 1–225. The parser recomputes the Griesmer column as an alignment check.

## Geometry and binary exceptions

[Ball's plane arc table](https://web.mat.upc.edu/simeon.michael.ball/codebounds.html) gives the maximum $m_r$ for $2\le r<q$ in each of the three nonbinary fields. Set $n=m_r+1$. In a hypothetical $[n,3,n-r]_q$ generator matrix, replacing a zero column by a nonzero one cannot decrease any weight or rank. Each line then contains at most $r$ columns, with multiplicity. If a point occurs twice, the sum over its $q+1$ lines is at least $n+2q$, which the script checks exceeds $(q+1)r$ in each case. Thus the columns are distinct projective points, contradicting the table. This accounts, for example, for the exclusions $[18,3,15]_9$, $[29,3,25]_9$, $[56,3,49]_9$ and $[66,3,58]_9$ also obtained from Maruta.

The [cap bound summarized by Edel](https://www.yvesedel.de/Matritzen/CAPs/CAPMatIndex.html) gives $m_2(3,q)=q^2+1$ for $q>2$. A distance-four code with four check rows has every three check columns independent. Its projective points form a cap. This excludes length $q^2+2$ at dimension $q^2-2$, in particular $[51,47,4]_7$.

For binary distance five and redundancy $m$, adjoin zero to the check columns. Any repeated pair sum of distinct points would produce a dependence of size at most four. Hence a Sidon ceiling $s$ excludes $[s,s-m,5]_2$. [Czerwinski and Pott, Table 2](https://arxiv.org/pdf/2411.12911#page=14) records upper bounds 179 and 254 in dimensions 14 and 15, both already reflected in Grassl. [Thornburgh, Theorems 1.1 and 3.6](https://arxiv.org/pdf/2609.27731) improves the latter to 253, so both $[253,238,5]_2$ and $[254,238,6]_2$ have a precedent. The comparison includes Theorem 3.6 for $6\le m\le15$ via the first $r\equiv2\pmod6$ satisfying $(r+2)^2>2^{m+1}-8$, which gives $s\le r-1$. We also used [Grauman, Table 1](https://arxiv.org/pdf/2612.35052v1#page=2) for dimensions 11–13, and [Gökdemir's two binary exclusions](https://doi.org/10.5281/zenodo.25091871) at lengths 252 and 253 with dimension 20.

## Closed-form comparison

The audit additionally evaluates the finite Levenshtein upper bound, as stated by [Boyvalenkov et al., equations (4)–(6) and (11)](https://arxiv.org/pdf/1510.03406v1#page=7). This is a classical analytic formula. A claim gets N0 credit for its consequence even if no numerical source tabulates that instance. After elementary implications it lowers **2,340** combined binary ceilings compared with the same audit omitting that formula. Of these, 786 had no other recorded improvement over Grassl. For the three nonbinary fields every consequence was already covered by other sources.

For distance $d>2$, scan $(i,b)=(1,0),(1,1),(2,0),(2,1),\ldots$ up to degree $2i-1+b\le n$. Set $N=n-b$. In the notation of the report take the first pair with $i\le N-1$ and $K_i(d-1;N-1)\le0$. By the cited interlacing of greatest adjacent roots in the inner product variable, this identifies the Levenshtein interval. Put $m_j=\binom Nj(q-1)^j$ and $t=K_i(d;N)$. On this interval $t<0$. Substitution into (11) gives the following bound on cardinality.
$$
q^b\left(\sum_{j=0}^{i-1}m_j -
\frac{m_i K_{i-1}(d-1;N-1)}{t}\right).
$$
Take its floor and then the greatest admissible dimension by integer comparisons. If the scan finds no pair, the script retains the trivial ceiling $n$ for this source. It also checks binary length 257 for the parity extension of odd distances at length 256. As a cross-check, for all **202** applicable cases at lengths 3–12 over the four fields, the script independently builds the polynomial in equation (10) using binomial sums, tests all signs and compares the dimension thresholds. No external formula supplies a certificate in the proof graph.

## Elementary implications

If $[a,k,b]_q$ is excluded and $d\ge b$, the comparison uses
$$
U_q(n,d)\le k-1+\max(0,n-a-(d-b)).
$$
A putative larger dimension would survive puncturing up to $d-b$ excess coordinates and shortening at the remaining excess coordinates. Padding with zero coordinates reaches length $a$ when needed. For binary odd $d$, adding a parity coordinate raises the distance to $d+1$.

The comparison iterates these rules, monotonicity and two further deductions to stability. For a true minimum $t\ge d$, restricting to the complement of its support leaves dimension one less and distance at least $\lceil t/q\rceil$ by averaging over the $q$ translates by that word. Pad to length $n-d$ to get $U_q(n,d)\le1+U_q(n-d,\lceil d/q\rceil)$, using zero for impossible positive distances. For a putative dimension $k<n$, let $j$ be the greatest distance still admitting dimension $n-k$ at length $n$. Some nonzero dual word has weight at most $j$. Enlarge its support to $j$ positions. Their generator columns have rank at most $j-1$ by that dependence. Shortening there leaves dimension at least $k-j+1$. Failure at length $n-j$ excludes $k$. This is the Construction $Y_1$ test described by [Sambale](https://github.com/BenjaminSambale/codebounds/blob/7f423dc37a6f4aed8e827b40a57a55e330a087c5/paper/codetables.pdf).

## Bibliographic searches

We used [OpenAlex](https://openalex.org/) to search titles and abstracts, including a byline query for Brouwer, Bouyukliev, Edel, Grassl, Kiermaier, Kurz, Landjev, Maruta, Rousseva and Wassermann. This query returned 70 records. Separate searches covered binary bounds (92), the other fields (11, 10 and 8 respectively), geometric interpretations (39), Sidon sets (40) and algebraic methods (58). Seven yearly [DataCite](https://datacite.org/) title and description queries for 2020–2026 returned 395 records, including 102 arXiv DOIs. Counts include duplicates, revisions and unrelated hits.

* [Bouyukliev and Jacobsson](https://doi.org/10.1109/TIT.2011.2162264) classify specific small codimensions at distances 8 and 10 and give length-33 exclusions, also recorded via Sambale. [Kiermaier, Wassermann and Zwanzger](https://arxiv.org/abs/1503.03394) give exclusions at distances at least 160. Directly applying those exclusions would require a binary target of distance at least 160, outside the open range. [The projective divisible-code results](https://arxiv.org/abs/1703.08291) require extra hypotheses on column multiplicities and weight divisibility.
* [Kurz, Landjev and Rousseva](https://arxiv.org/abs/2108.04871) resolve a quinary question. Their [work with Pavese](https://doi.org/10.1007/s10623-023-01290-w) gives a geometric precedent for residue restrictions. [Nomura and Maruta](https://doi.org/10.1109/ACCT51235.2020.9383246) give constructions in dimension four. [Cheon et al.](https://doi.org/10.1016/j.disc.2024.114324) state dimension-five exclusion families with distances above the nonbinary lengths here. The [Rousseva and Landjev](https://doi.org/10.1109/ACCT51235.2020.9383359) characterization in order seven treats a different length.
* [The recent linear-code dataset](https://doi.org/10.5281/zenodo.25636039) reports constructions, which do not by themselves lower a dimension ceiling. The [distance-six correction](https://doi.org/10.5281/zenodo.25397586) withdraws the proposed universal bound. Examples of recent methodological work include [Coregliano, Jeronimo and Jones](https://arxiv.org/abs/2112.09221), [exact LP hierarchy results](https://arxiv.org/abs/2211.01248) and [integer convolution kernels](https://arxiv.org/abs/2612.34344). This comparison does not attempt to optimize every published relaxation at every length.

### Per-cell parameter searches

For every row with proved upper dimension $u$ we searched the parameter triple $n,u+1,d$ together with a field term and “code” or “codes” in OpenAlex titles and abstracts. The [search records](queries.jsonl) cover all **10,637** final rows in 41 requests with up to 300 triples per request. They include 169 additional parameter triples searched during the preliminary sweep. Each request records the URL, UTC retrieval time, raw byte count and SHA-256, result count and the returned titles, years and identifiers. OpenAlex's query echo is retained to check for missing triples. This checks which parameters were submitted and acknowledged. Different notation, missing abstracts, indexing gaps, results expressed only as families or hidden in tables and search-engine parsing can all lead to missed results.

One target query returned a record. The [gfq-codes release](https://doi.org/10.5281/zenodo.24146083) and [its README](https://github.com/Foundation-0/gfq-codes/blob/b58d382eace31fd16bc9c70b74e4603ca433e597/README.md) exclude $[55,10,40]_7$ and describe the three consequences at $(n,d)=(56,40),(56,41),(57,41)$. All four rows are already N0 via MinT, Sambale's supplementary lists and VerifyHash. The separate control query returned four records including [Tang and Fan](https://arxiv.org/abs/2611.24997) for $[65,9,29]_2$ and [Grauman](https://arxiv.org/abs/2612.35052) for $[48,37,5]_2$. It missed Feulner's $[35,10,13]_2$, illustrating why the numerical comparisons matter.

### Targeted checks of the geometric consequences

A further DataCite search for binary Sidon sets, affine caps and related terms in 2020–2026 returned 36 records. Additional DataCite description searches for the two binary triples below and the two nonary triples returned none. We also checked web and preprint results for these parameters and the eight dimension-five exclusions that give N1 equalities. No tighter prior ceiling was located in those searches.

* **Binary.** [Grassl at length 178 and dimension 164](https://www.codetables.de/BKLC/BKLC.php?q=2&n=178&k=164) permits distances 4–5. The Czerwinski–Pott [published table](https://www.aimsciences.org/article/doi/10.3934/amc.2023054?viewType=HTML) and [revised preprint](https://arxiv.org/pdf/2411.12911#page=14) give 179 as the upper bound for a Sidon set in $\mathbb F_2^{14}$. Thornburgh's general theorem gives 181 at this dimension and his sharper family requires dimension $3\bmod 4$. Grauman's table ends at dimension 13. The [binary cube paper](https://doi.org/10.5281/zenodo.25639116) uses sums in $\mathbb Z^m$. Searches in [gfq-codes](https://github.com/Foundation-0/gfq-codes) and [quotient-lp-bounds](https://github.com/Foundation-0/quotient-lp-bounds) did not locate $[178,164,5]_2$ or $[179,164,6]_2$. The exclusion of the former implies a Sidon ceiling of **178**. Indeed any 179-point Sidon set could be translated to contain zero, leaving 178 nonzero check columns of rank at most 14 with every four independent.
* **Nonary.** [Grassl at length 128 and dimension 122](https://www.codetables.de/BKLC/BKLC.php?q=9&n=128&k=122) permits distances 4–5. For a 4-general set of size $s$ in $\mathrm{PG}(5,9)$, [Pavese, Proposition 3.1](https://arxiv.org/pdf/2305.13838#page=4) gives $s+8\binom{s}{2}\le 66430$, permitting 129. The exclusions $[128,122,5]_9$ and $[129,122,6]_9$ give a ceiling of **127** from the former alone. Representatives of any 128 points would give six check rows with every four columns independent.

## Replay

From the project root, run `python3 -I -B -W error prior_art/compare.py`. It verifies all parsed digests, reconstructs [bounds.csv](bounds.csv) byte for byte and checks each claim's comparison, matching sources and label. The MinT row is always present for an open pair. Other rows are stored only when stricter than Grassl. For every source table in [tables.jsonl](snapshots/tables.jsonl) the corresponding [receipt](snapshots/receipts.jsonl) hashes its headerless, comma-separated decimal integer rows with LF line endings, along with the raw response digest, byte count, URL and UTC retrieval time. MinT entries are $(n,d,U)$, Sambale web entries are $(n,k,d_{\rm max})$ and all other tables contain excluded $(q,n,k,d)$.

Optional refresh into a fresh directory requires curl, pdftotext and the earlier PR #35 claims CSV. Run `python3 -I -B prior_art/fetch.py NEW_DIRECTORY PR35_CLAIMS_CSV`. The PR #35 receipt has a logical local source name. Raw HTML, JSON payloads and PDFs from the network are omitted. Confirming a raw digest requires the original bytes or an identical new response. Refreshing sources can change the numerical comparisons.

Run `python3 -I -B -W error prior_art/literature.py` to check the subject query URLs, positive control, full result counts, echoed parameter triples and coverage against the final claims. A fresh network search via `python3 -I -B prior_art/literature.py --fetch NEW_QUERY_DIRECTORY` uses curl and groups just the final parameters. Public search quotas and live indexing may affect the results.
