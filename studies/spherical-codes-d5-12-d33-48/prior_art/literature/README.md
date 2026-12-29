# Prior art and comparison data

The [source manifest](sources.csv) and [Sloane coordinate manifest](sloane_sources.csv) record request and completion times in UTC, effective URLs, byte counts and SHA-256 hashes. For compressed files the manifest covers the decoded HTTP body before local gzip compression. Blank filenames mean the response was examined without being redistributed. The first four source pins preserve the original download times of the historical archives from the first search stage. The rest were fetched for this study. Source versions and dates matter because the tables change during a search.

## Which comparisons are available

[Henry Cohn's Table of spherical codes, DSpace@MIT](https://dspace.mit.edu/handle/1721.1/153543) archives the [live table](https://spherical-codes.org/). In the [plain export](../plain.txt) its largest regular dimension is 32. The two higher entries occur at 52 and 64. There is **no listed comparison in dimensions 33 through 48**. A construction using fewer coordinates and extra poles gives a valid derived benchmark in those dimensions. Beating such a benchmark alone cannot establish an improvement over an explicit entry.

For dimensions 5 through 12, the searches covered the table, contributor archives, Sloane's library and the literature linked below. They included searches for spherical code records and certificates on arXiv, GitHub and Zenodo. The Zenodo title query for “spherical codes” and description query for “spherical-codes.org” returned 22 and eight records respectively, with overlap. For higher dimensions the search included lattice shells, constant-weight and sign codes, generalized quadrangles, 320 points in dimension 48 and current kissing records. It did not locate an alternative general score table covering dimensions 33 to 48. This is a dated public-source screen. Unindexed results and later files could change the priority of any comparison.

## Historical numerical screen

For each source and target size $n$ with $2d<n\le1024$, take the smallest available score at any size $m\ge n$ in the same dimension. This permits deletions **by inheritance of the whole-file score**. It cannot rule out a better deliberately chosen subset or a better realization of the same combinatorial type. The comparison threshold is the least Cohn ceiling among all eligible sizes less one unit of $10^{-12}$. Every decimal token is read as a fraction. Precision and rounding conventions inside the sources vary.

| Source | Relevant rows | Data used |
|---|---:|---|
| [Ilmari Vahteristo](https://doi.org/10.5281/zenodo.23270586) | 8,056 | Combined table, field `cos`. The [dictionary](vahteristo-README.md) describes numerical evaluation. The [paper](https://arxiv.org/abs/2610.19988) covers all sizes in scope through 32 dimensions. |
| [Arhan Canli](https://github.com/arhancanli/quantavane-spherical-codes/blob/main/codes/MANIFEST.tsv) | 463 | Submission manifest, `uploaded_max_cos` |
| [Chance Kremer](https://doi.org/10.5281/zenodo.25018945) | 707 | December 9 ledger, `certified_upper` |
| [Joseph Ryan Crawford](https://github.com/jrc-exp/spherical-codes-records/blob/main/certified_audit.json) | 306 | December 18 audit, `our_cos_12_up`. The project also documents numerical refinement and independent integer checks. |
| [Benjamin Meadows](https://doi.org/10.5281/zenodo.25759798) | 1,860 | [December 29 ledger](https://github.com/TheBenMeadows/packing-records/blob/aa29245ea251af347f745ec4532796b9eba2bf39/cells.csv), `our_value` among 5,107 spherical codes. The branch and commit ledgers had identical digests. |
| [Christopher Smolen](https://doi.org/10.5281/zenodo.24299108) | 1,199 | `new_cosine` from the 3,650-entry improvements ledger |
| [Jordan D. Endres](https://doi.org/10.5281/zenodo.25193555) | 90 | Both sections of the version 1.2.0 catalogue, `our_ceil12_str` |
| [Uchral Nyam-Osor](https://doi.org/10.5281/zenodo.24414185) | 105 | 104 cells using the truncated score as printed, plus the [483-point ceiling](https://doi.org/10.5281/zenodo.24405609). The [484](https://doi.org/10.5281/zenodo.24343765), [485](https://doi.org/10.5281/zenodo.24344672) and [486 to 495](https://doi.org/10.5281/zenodo.24405618) releases overlap the cells. |
| [Antoine Olivier](https://doi.org/10.5281/zenodo.23776897) | 3 | The author's ceilings in the October release, at (11,82), (12,66) and (12,92) |
| [N. J. A. Sloane, R. H. Hardin, W. D. Smith and contributors](https://neilsloane.com/packings/) | 139 | One exact pair per coordinate file, as detailed below |
| **Combined** | **12,928** | Source rows can overlap in dimension and size. |

The Smolen and Endres ledgers matched the versions inside the Zenodo ZIP files byte for byte. The Vahteristo, Canli and Kremer datasets carry [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) terms, subject to the authors' exclusions of third-party material. The Endres data carry [CC0](https://creativecommons.org/publicdomain/zero/1.0/). The two comparison CSVs select and propagate source values. They do not redistribute the corresponding coordinate archives.

The [first screen](screen.txt) covers 9,226 rows and all 8,056 targets in [history.csv](history.csv). The [second screen](supplement.txt) covers another 3,702 rows and 7,985 targets in [additional.csv](additional.csv). **Zero screened scores lower the corresponding Cohn ceiling by a full tick.** The output columns identify dimension, target size, source, actual source size and score. A twelve-place prior ceiling can conceal a better unrounded value. A strict drop of a full tick clears that rounding interval when the prior ceiling was computed tightly. This historical screen does not certify all prior coordinates.

### Sloane files

The [catalogue](sloane.html) lists a systematic five-dimensional series and selected higher-dimensional codes. We fetched all 120 files for $11\le n\le130$ in dimension 5 and all 19 linked examples in dimensions 6 to 12. Their [witnesses](sloane_pairs.csv) use one-based point numbers. Each printed vector was cleared of denominators and divided by its positive coordinate gcd. For one pair, with positive dot product $p$ and squared norms $a,b$, the test compared $p^2/(ab)$ with the squared threshold. The file's maximum is at least $p/\sqrt{ab}$. Only for this historical CSV is the lower endpoint rounded down to 24 decimals. The two files above 1,024 points were compared at 1,024. The $A_9$ files use 10 ambient coordinates and Smith's 24-point example uses the equivalent first version in 14 coordinates. These calculations refer to the printed data.

Run the following from the project root for the offline screen. The first command also checks all included source digests. The second validates the saved pair statistics. To recompute them from the 139 original files, use the optional `--folder` argument with a directory containing the basenames in [the manifest](sloane_sources.csv). That mode checks the downloaded hashes first.

```sh
python3 -I -B -W error prior_art/literature/screen.py
python3 -I -B -W error prior_art/literature/supplement.py
```

## Exact constructions and energy

* [Cohn, Jiao, Kumar and Torquato](https://arxiv.org/abs/1102.5060), Tables 1 and 2 and §§4–7, discuss rigidity, kissing configurations from weight-four binary codes, laminated lattices and lifts from the Leech shell. Their historical bounds include 40, 72, 126 and 240 in dimensions 5 through 8. Current comparisons use the separate kissing table below.
* [Ballinger et al.](https://arxiv.org/abs/math/0611451), Tables 1 and 2, distinguish established and conjectural universal optima. Table 1 includes the 16-point hemicube in dimension 5, the 27-point Schläfli configuration in dimension 6, the 56-point code in dimension 7 and the 240 roots in dimension 8. [Cohn and Kumar](https://arxiv.org/abs/math/0607446), Theorem 1.2, prove universal optimality for sharp configurations and the 600-cell. Evaluating a potential on one configuration gives an upper bound for the minimum energy at that potential and cardinality. Universal optimality requires proving minimality for the entire class of potentials.
* The [325-point source](cgs.html) cites [Cameron, Goethals and Seidel](https://doi.org/10.1016/0021-8693(78)90220-X) and [Levenshtein](https://doi.org/10.1007/BF00053379). The listed optimum $1/16$ applies in dimension 52. A projection changes both the feasible dimension and the normalized inner products.
* [Hammons, Kumar, Calderbank, Sloane and Solé](https://arxiv.org/abs/math/0207208) describe quaternary Gray images, including Kerdock, Nordstrom-Robinson and a modified Preparata family, and distinguish the binary Golay case. [Edel, Rains and Sloane](https://arxiv.org/abs/math/0207291), §§2–3, combine constant-weight supports and sign codes, including BCH ingredients. [The Nebe-Sloane Barnes-Wall entry](KV32RM.html) records the Reed-Muller construction. The sign lift of a length-$d$ binary code of minimum distance $h$ has cosine $1-2h/d$. This identity alone establishes no improvement over an unrestricted spherical code.

### Lattices and high-dimensional comparisons

The entries below are published source values. They do not count as locally certified configurations. The labels K36 and K40 did not identify unique lattices in the [Nebe-Sloane catalogue](https://www.math.rwth-aachen.de/~Gabriele.Nebe/LATTICES/index.html). We retain the catalogue names to avoid conflating inequivalent constructions.

| Source | Dimension | Squared minimum | Size of first shell |
|---|---:|---:|---:|
| [Leech](https://www.math.rwth-aachen.de/~Gabriele.Nebe/LATTICES/Leech.html) | 24 | 4 | 196,560 |
| [Barnes-Wall](KV32RM.html) | 32 | 4 | 146,880 |
| [Kschischang-Pasupathy KP36](KP36.html) | 36 | 8 | 239,598 |
| [Extremal even unimodular lattices, Bouyuklieva, Bouyukliev and Harada, p. 23](https://www.math.is.tohoku.ac.jp/~mharada/Paper/dim40-odd.pdf) | 40 | 4 | 39,600 |
| [Extremal 3-modular L40](L40.html) | 40 | 8 | 360,360 |
| [P48p](P48p.html), [P48q](P48q.html), [P48m](P48m.html) and [P48n](https://arxiv.org/abs/2312.05121) | 48 | 6 | 52,416,000 each |

[Conway and Sloane](https://annals.math.princeton.edu/1982/116-3/p07) describe laminated lattices. [Dorofeev, Sun and Wang](https://arxiv.org/abs/2607.20359) and [the Qiushi Engine Team](https://arxiv.org/abs/2609.35051) study sections and exchanges. [Boyvalenkov and Cherkashin](https://arxiv.org/abs/2312.05121) give the four 48-dimensional shell sizes and a sharp result with antipodality and forbidden products. Those extra assumptions matter for the upper bound.

## Two-point bounds and unrestricted kissing numbers

[Henry Cohn's Table of kissing number bounds, DSpace@MIT](https://dspace.mit.edu/handle/1721.1/153312) is the citation for the [live kissing table](https://cohn.mit.edu/kissing-numbers/). The [HTML](kissing.html) fetched at 2026-12-29 19:23:15 UTC has SHA-256 `a9de00ce56bbd600fab61ec94f5a71c2f50ffa845eda4b8517941f68b70fe6fe`. The [MIT text](kissingbounds.txt) agrees on all 48 rows. [kissing.csv](kissing.csv) retains the 44 rows in the upper-bound scope. These are published comparisons at $c=1/2$.

The [Delsarte, Goethals and Seidel method](https://www.math.unipd.it/~alvise/PHD_2024/LEZIONI/SPHERE/PDF_SPHERE/DELSARTE%20Spherical%20codes%20and%20designs.pdf) has a long record. [Kuklin 2012, equation (1.4)](https://www.mathnet.ru/links/5dcb72250a0647f8e9da8c574e7d6bc7/timm881.pdf) credits D. V. Shtrom, 2002, with solutions to the Delsarte optimization problem in dimensions 5–7, 9–23 and 25–146, among others. See also [Kuklin's bibliography, item 13](https://geodesic.mathdoc.fr/item/TIMM_2012_18_4_a19/). The full text was checked through the web index. The manifest pins its bibliographic entry. The sharp 8- and 24-dimensional bounds are due to Levenshtein and to [Odlyzko and Sloane](https://doi.org/10.1016/0097-3165%2879%2990074-8). An all-degree certificate for the pure LP floor in this range is therefore a reproduction of an established result. [Kravatskiy's all-degree comparison for 49–96](https://github.com/alexlegeartis/KissingNumbers/blob/main/upper_bounds/BANDS.md#sharp-integer-comparison-for-the-two-point-lp) also uses a positive discrete measure and a tail estimate from the [Gegenbauer integral](https://dlmf.nist.gov/18.10.E4).

[Bachoc and Vallentin](https://arxiv.org/abs/math/0608426) and [Mittelmann and Vallentin](https://arxiv.org/abs/0902.1105) developed stronger semidefinite comparisons. [T. S. Tomar](https://doi.org/10.5281/zenodo.23638108) reports exact higher-level certificates giving 43, 76 and 132 in dimensions 5, 6 and 7. The 39 upper bounds in dimensions 9–23 and 25–48 agree with [A. Kravatskiy's table](krav.csv). The accompanying proofs use [projected neighbors](https://github.com/alexlegeartis/KissingNumbers/blob/main/upper_bounds/NEIGHBORS.md), [adaptive bisectors](https://github.com/alexlegeartis/KissingNumbers/blob/main/upper_bounds/ADAPTIVE.md) and [coupled inequalities](https://github.com/alexlegeartis/KissingNumbers/blob/main/upper_bounds/REFINED.md). Proofs reported by these sources were not rerun here. Optimizing a pure two-point bound and determining the unrestricted kissing number are different questions.
