# Classical code bounds and prior art

Review date 2026-12-30. The labels below identify the sources in the certificate tables. A citation to a method identifies the mathematics being checked. The fractions in this release come from the supplied proofs. They can differ from the numbers printed by the authors.

## How novelty was assessed

The comparison concerns unrestricted codes with the specified alphabet and optional constant weight. It uses integer upper bounds. A smaller dual objective with the same floor, a stronger bound than the plain Delsarte LP, or an improvement over a dated table alone gives no priority claim. Preprints and public certificate releases count as prior work here. Every entry is **N0**.

The checks below suffice to rule out a new record for this portfolio. They do not establish a complete bibliography or certify a current world record for any other work.

## Tables

- **B2** is [Brouwer's general binary table](https://aeb.win.tue.nl/codes/binary-1.html). Parity extension and puncturing give the entries with odd distance. The table credits Best, Brouwer, MacWilliams, Odlyzko and Sloane, *Bounds for binary codes of length less than 25*, IEEE Transactions on Information Theory 24 (1978), 81-93.

[Brouwer's follow-up on the linear constraints](https://aeb.win.tue.nl/codes/lpdetail.html) records the 341 to 340 odd-cardinality step for length 17, distance 6.

- **BJ** is [Brouwer's constant-weight table](https://aeb.win.tue.nl/codes/Andw.html), including its attribution key. Its historical sources include Brouwer, Shearer, Sloane and Smith, *A new table of constant weight codes*, IEEE Transactions on Information Theory 36 (1990), 1334-1380, and Agrell, Vardy and Zeger, *Upper bounds for constant-weight codes*, ibid. 46 (2000), 2373-2395.

See also [Agrell's tables](https://codes.se/bounds/).

- **B3** and **B4** are [Brouwer's general ternary table](https://aeb.win.tue.nl/codes/ternary-1.html) and [general quaternary table](https://aeb.win.tue.nl/codes/quaternary-1.html). In these tables the upper line precedes the lower line. A single number or an equality sign indicates a settled value.

For clarity about changing tables, the SHA-256 fingerprints of the HTML used for the manual comparison are below. No network connection or external table is used in proof verification.

| Table | SHA-256 of fetched HTML |
|---|---|
| B2 | `21dda8ab39fc20d696c77e1aa1c1cef94a7f1f6c4d45edd779c2d902404c678c` |
| BJ | `cef981d8ded2d2444e625c9f0a1cbc010db4782a8d43f75e1d7debe6ba07cd55` |
| B3 | `4a31b71f3e4c784fc735d736cdeab5e43c033e1bd3d23082a9c15082642b61d5` |
| B4 | `0f458d588012e0e3ff7df3ac1d65d1620fdc2fdbd3b9bd5fcf56140334fa80b4` |

## Methods and stronger published results

- **D**. Philippe Delsarte, [*An algebraic approach to the association schemes of coding theory*](https://users.wpi.edu/~martin/RESEARCH/philips.pdf), Philips Research Reports Supplements 10 (1973). The LP reference in this package uses only the association scheme inequalities, normalization, minimum distance and nonnegativity.

- **S**. Alexander Schrijver, [*New code upper bounds from the Terwilliger algebra and semidefinite programming*](https://homepages.cwi.nl/~lex/files/codes.pdf), IEEE Transactions on Information Theory 51 (2005), 2859-2866, [DOI](https://doi.org/10.1109/TIT.2005.851748). Equations (19)-(20) and (64)-(67) give the two schemes.

Tables I and II include the floors 142 and 274 for binary lengths 19 and 20 at distance 8, and 228 for the Johnson case (17,6,7).

- **GST**. Dion Gijswijt, Alexander Schrijver and Hajime Tanaka, [*New upper bounds for nonbinary codes based on the Terwilliger algebra and semidefinite programming*](https://doi.org/10.1016/j.jcta.2006.03.010), Journal of Combinatorial Theory A 113 (2006), 1719-1731. See the [open manuscript](https://ir.cwi.nl/pub/13374/13374D.pdf).

The implemented nonbinary orbit invariant counts coordinates with three different symbols.

- **GMS**. Dion Gijswijt, Hans Mittelmann and Alexander Schrijver, [*Semidefinite code bounds based on quadruple distances*](https://ir.cwi.nl/pub/20724), IEEE Transactions on Information Theory 58 (2012). Their [four-point results](https://arxiv.org/abs/1005.4959) include equality at 256 for (20,8) and upper bounds 673 for (18,6), 1237 for (19,6), 47 for (21,10) and 84 for (22,10).

- **LPS**. Bart Litjens, Sven Polak and Alexander Schrijver, [*Semidefinite bounds for nonbinary codes based on quadruples*](https://doi.org/10.1007/s10623-016-0216-5), Designs, Codes and Cryptography (2017). The [paper](https://arxiv.org/abs/1602.02531) includes the quaternary upper bound 155 for (7,4).

- **P**. Sven Polak, [*Semidefinite programming bounds for constant-weight codes*](https://doi.org/10.1109/TIT.2018.2854800), IEEE Transactions on Information Theory 65 (2019). The [quadruple programs](https://arxiv.org/abs/1703.05171) yield the exact sizes 616 and 672 for (22,8,10) and (22,8,11).

Also consulted his [thesis](https://arxiv.org/abs/2005.02945) and [nonbinary divisibility bounds](https://arxiv.org/abs/1606.05144), including the quaternary ceilings 120 and 480 at lengths 9 and 10 for distance 6.

- Other strengthening methods include Kang, Kim and Toan's [constant-weight inequalities](https://arxiv.org/abs/1108.5104), and Tseng, Lai and Yu's [split Terwilliger approach](https://arxiv.org/abs/2203.06568) for binary codes. This suite tests explicit linear cuts on three-point data. The four-point and split methods are comparison sources.

## Later records checked

- [Jiang Chang, *A new upper bound for A(19,6,8)*](https://arxiv.org/abs/2611.00173) (v1, 30 October 2026) certifies 673 using Polak's program; the abstract states 673, improving the 693 then listed in Brouwer's table. The BJ cell now shows 667 with the attribution "Cha". Our 718 is already covered by Schrijver.

- [Pin-Chieh Tseng and Wei-Hsuan Yu, *Integer projections and capacity*](https://arxiv.org/abs/2612.18146) (December 2026, v2) give stronger binary results than several entries of B2. This is another reason to distinguish the live table from the full literature.

- **K26**. KARMA Research released [*Improved upper bounds for general nonbinary codes*](https://github.com/karma012382/codetables-nonbinary-v1/releases/tag/v1.0.0) on 2026-12-25, [version DOI](https://doi.org/10.5281/zenodo.25627414).

The [accompanying comparison table](https://thebenchmarque.com/articles/2026-12-25-22-upper-bounds-nonbinary-error-correcting-codes) refers to release v1.0.1 and gives 2489 for the ternary (11,4), 1542 for the ternary (12,5), 2015 for the quaternary (10,5) and 1653 for the quaternary (11,6); the v1.0.0 release page itself does not list these cell values.

The same article gives earlier December values from [Hashimoto](https://doi.org/10.5281/zenodo.24912280) (December 7) and [Vander Galien](https://doi.org/10.5281/zenodo.25506338) (December 13): 2524, 1545, 2043 and 1754, which already beat three of the four strengthened floors here (1553, 2044 and 1760). This comparison uses their reported results. The external certificates were not executed.

All four K26 values suffice to disqualify the corresponding apparent improvements over B3 or B4. In every other tested cell a table entry already matches or improves upon the best certified floor here. No external work supplies proof data to the two verifiers.
