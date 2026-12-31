# Reconstructing the lower bounds

[core.json](core.json) records each generator as `[q,n,k,minimum,rows]`. A row digit is a field element. In GF(4), 2 denotes $w$ and 3 denotes $w+1=w^2$, where $w^2+w+1=0$. The rows are explicit, so the proofs require no trust in a website's reported distance.

Run `python3 -I -B -W error witnesses/build.py` from the repository root. This reconstructs the matrices from [coefficients.json](coefficients.json), checks their ranks, computes the first positive-weight coefficient and compares the regenerated file byte for byte. An optional output filename creates a new copy. The separate `python3 -I -B witnesses/capture.py NEW_DIRECTORY` refreshes the compact inputs. The archived [receipts](receipts.jsonl) record raw-body hashes and UTC times from the links below.

## Independent weight counts

| Grassl construction | Field | Exact minimum | Words at minimum |
|---|---:|---:|---:|
| [124,110](https://www.codetables.de/BKLC/BKLC.php?q=2&n=124&k=110) | 2 | 5 | 14,308 |
| [125,110](https://www.codetables.de/BKLC/BKLC.php?q=2&n=125&k=110) | 2 | 6 | 297,838 |
| [28,21](https://www.codetables.de/BKLC/BKLC.php?q=4&n=28&k=21) | 4 | 5 | 1,602 |
| [29,21](https://www.codetables.de/BKLC/BKLC.php?q=4&n=29&k=21) | 4 | 6 | 7,584 |
| [29,22](https://www.codetables.de/BKLC/BKLC.php?q=4&n=29&k=22) | 4 | 5 | 1,953 |
| [30,22](https://www.codetables.de/BKLC/BKLC.php?q=4&n=30&k=22) | 4 | 6 | 9,480 |
| [59,51](https://www.codetables.de/BKLC/BKLC.php?q=4&n=59&k=51) | 4 | 5 | 7,941 |
| [81,5](https://www.codetables.de/BKLC/BKLC.php?q=4&n=81&k=5) | 4 | 58 | 342 |
| [116,6](https://www.codetables.de/BKLC/BKLC.php?q=4&n=116&k=6) | 4 | 83 | 1,428 |
| [119,110](https://www.codetables.de/BKLC/BKLC.php?q=4&n=119&k=110) | 4 | 5 | 173,100 |
| [120,111](https://www.codetables.de/BKLC/BKLC.php?q=4&n=120&k=111) | 4 | 5 | 180,684 |
| [59,5](https://www.codetables.de/BKLC/BKLC.php?q=5&n=59&k=5) | 5 | 44 | 1,060 |
| [98,90](https://www.codetables.de/BKLC/BKLC.php?q=5&n=98&k=90) | 5 | 5 | 108,304 |
| [123,6](https://www.codetables.de/BKLC/BKLC.php?q=5&n=123&k=6) | 5 | 94 | 5,700 |

For $k\le n-k$ the script counts all projective messages, multiplying by $q-1$ and adding zero. Otherwise it constructs the Euclidean dual by elimination and applies the same enumeration there. Given these dual counts $B_j$, the script finds the first $i>0$ with $\sum_j B_j K_i(j)>0$ and divides that sum by $q^{n-k}$. Both checks enumerate at most 97,656 nonzero projective messages per matrix. The first nonzero message symbol is fixed to 1, selecting exactly one member of each scalar orbit.

## Construction details

All polynomial coefficient strings have the constant term first. Each recipe uses the corresponding Grassl entry linked above. Column permutations and changes of basis preserve the assertion.

* For the two binary codes start with the length-129 BCH construction. The class of $x$ modulo $P=x^{14}+x^9+x^7+x^5+1$ has order 129, checked by repeated doubling of the coefficient bits with reduction by $P$. Use the first 110 ordinary shifts of $(x+1)P$ with coefficient string `1100011111100011`, shortening on the final four positions of length 129. Delete coordinate 125 for the length-124 matrix. Restoring its parity bit recovers the shortened length-125 matrix since each shift of $(x+1)P$ has even weight.
* For lengths 28, 29 (dimension 22), 119, 120 and 98, use the first $k$ ordinary shifts of the listed polynomial. None wrap. These generate a shortening of the length-43 cyclic, length-171 constacyclic or length-124 cyclic code. At length 98 we use the indicated cyclic subcode directly.
* At length 59 over GF(4) the input triple describes Grassl's length-63 BCH ingredient with designed distance 42 and starting exponent 1. For its dual use exponents $0,1,4,5,16,17,20,21$, the complement modulo 63 of the negatives of the powers-of-four closure of $1,\dots,41$. Let $a$ be the class of $X$ modulo $X^6+X+1$ over GF(2). Its first 63 powers list the 63 distinct nonzero elements. Identify $w=a^{21}$. Multiplying $x-a^j$ over the displayed exponents gives coefficient string `213133111`. Use the first 51 ordinary shifts.
* At length 81 over GF(4) delete the final two coordinates of Axel Kohnert's length-83 matrix from the linked entry.
* At length 59 over GF(5) start with the two families of twelve length-five blocks. For each family form all five simultaneous shifts, multiplying each wrapped symbol by 3. Take a basis of the combined row span, then delete the last coordinate.
* At length 30, group the four polynomials into successive pairs. Take all 15 simultaneous cyclic shifts of each pair of length-15 blocks and row reduce. For the length-29 matrix of dimension 21, eliminate first on coordinate 30, discard its pivot row and delete this coordinate. At length 116, take all 13 simultaneous cyclic shifts of the nine length-13 blocks, row reduce, then delete the final coordinate.
* At length 123 start with the supplied length-126 vector. Rotate to the right with the wrapped symbol multiplied by 2, taking all 126 shifts. Delete position 126. Eliminate on positions 124, 125 first and drop those two pivot rows and those positions. This imposes two independent zeros before deleting the prescribed coordinates.
