# Explicit lower bounds

Each record in [core.json](core.json) is `[q,n,k,d,rows]`. Every matrix has rank $k$ and **true** minimum weight $d$. A matrix can be deliberately weaker than Grassl's best distance in order to attain exactly the specified threshold. In particular the two records at binary length 235 and dimension 12 have different minimum weights.

Run `python3 -I -B -W error witnesses/build.py` from the submission root to reconstruct the generators, check the parsed inputs and compare the regenerated JSON byte for byte. Each line of numerical output gives $q,n,k,d,A_d$ with $A_d$ counting all words of minimum weight. The optional argument is a fresh output filename. The separate command `python3 -I -B witnesses/capture.py NEW_DIRECTORY` retrieves the numerical inputs from Grassl again. [Receipts](receipts.jsonl) record the URLs, UTC times, byte counts and SHA-256 hashes of the response and of each Python `json.dumps` coefficient entry. Only the [coefficients](coefficients.json) and receipts are needed to rebuild the imported ingredients offline. The main proof verifier operates directly on the explicit generators and uses no code from this directory.

## Field and verification conventions

Digits in the prime fields are residues. In GF(8) the bits of a digit are the coefficients of $1,X,X^2$ modulo $X^3+X+1$ in increasing bit order. In GF(9) the digit $a+3b$ denotes $a+bu$ with $u^2=-1$. The primitive elements called $w$ in the Grassl recipes are $X$ and $2+u$ respectively. Indeed $(2+u)^2=u$ so $w^2+2w+2=0$ and $w^4=-1$. The coefficient tables list powers starting at exponent zero.

[build.py](build.py) row reduces each generator over its field, then enumerates projective messages of the smaller of the code and its dual. Fixing the first nonzero message coordinate to 1 takes one representative of each orbit. Multiplying the resulting counts by $q-1$ and adjoining the zero word gives the spectrum. For speed, symbols are packed in separate bytes. In characteristic two addition is XOR. At seven each sum fits in a byte, and at nine the two sums fit in the two nibbles of a byte. Carry bounds are checked before reducing the sums. For a high-rate generator the orthogonal row basis is obtained by solving for its pivot entries with each free coordinate vector in turn. The first positive primal count is recovered from the dual counts $B_i$ using
$$
 A_j=q^{k-n}\sum_i B_i\sum_{t=0}^j (-1)^t(q-1)^{j-t}\binom{i}{t}\binom{n-i}{j-t}.
$$
The independent verification of parity-check column independence is described in the main report.

## Binary matrices

The [large Sidon set ingredient](https://www.codetables.de/BKLC/BKLC.php?q=2&n=179&k=163) has 176 rows of length 191. Check that the first nonzero columns of the successive rows together form an identity submatrix. Shorten on the last 13 of these pivot positions. Put the remaining pivots first, so the generator is $[I_{163}\mid T]$. The 163 rows of $T$ are exactly the 15-bit entries under `2-179-163` in [coefficients.json](coefficients.json).

**Direct distance check.** The parity check $[T^\mathsf{T}\mid I_{15}]$ has rank 15. Read each column as a binary integer, top bit first. The empty sum, singles and pairwise XORs of distinct columns produce exactly $1+178+\binom{178}2=15932$ distinct integers. Any dependence of size at most four would make two of these sums equal. The one-based columns $1,2,3,150,164$ sum to zero, giving a weight-five word. Appending the parity bit therefore yields minimum six at length 179 without losing rank. The independent counts are 44,374 words of weight five and 1,323,966 words of weight six respectively.

For lengths 234–236 the [binary concatenation recipe](https://www.codetables.de/BKLC/BKLC.php?q=2&n=234&k=12) supplies an auxiliary matrix of length 78 over the four-element field. Use each row and its multiple by $w$ where $w^2+w+1=0$. Map each $a+bw$ to the binary triple $(a,b,a+b)$. This is an injective binary map and doubles every nonzero symbol's weight. Append zeros as needed and replace the first column by zero for the thresholds 111. For lengths 251–252 use the [Pace–Sonnino matrix](https://www.codetables.de/BKLC/BKLC.php?q=2&n=252&k=12) and its prefix of length 251.

## Distances four through six in the larger fields

* At $q=7$ use parity-check columns $(a,x,y,x^2+y^2,1-a)$ for $a=1,0$ in that order, taking $(x,y)$ in lexicographic order in each block. Retain the first $n$ columns, $51\le n\le58$. Two distinct columns are independent. For three from different blocks a dependence would force the coefficient of the singleton to vanish. Within one block three collinear affine points would have a direction $(s,t)$ in the first two affine coordinates with $s^2+t^2=0$, impossible since $-1$ is nonsquare. Indeed restriction of the graph to that direction has nonzero quadratic coefficient, so no affine line agrees in three places. The first four columns are dependent, all lying in a three-dimensional subspace. The columns span five dimensions by taking the two block origins and the differences from $(1,0),(-1,0),(0,1)$ within the first block. A kernel basis supplies the generator.
* For [GF(7)](https://www.codetables.de/BKLC/BKLC.php?q=7&n=29&k=23), [GF(8)](https://www.codetables.de/BKLC/BKLC.php?q=8&n=37&k=30) and [GF(9)](https://www.codetables.de/BKLC/BKLC.php?q=9&n=44&k=37) start with the degree-seven coefficient strings `62216551`, `16266261`, `27348651` respectively, constant coefficient first. Use rows obtained by shifting the string right by $0,\ldots,k-1$ places, zero filling to length $k+7$. At seven take $k=23,24$, at eight take $k=29,30$, at nine take $k=37$. These are shortenings of lengths 43, 57 and 73. Delete the final coordinate for distance five.

## Low-dimensional constructions

In the quasi-cyclic ingredients, pad each polynomial at the right with zeros to its block length. Simultaneously rotate all blocks one step at a time taking all shifts. Retain a row basis. The [length 66](https://www.codetables.de/BKLC/BKLC.php?q=7&n=66&k=4) and [length 80](https://www.codetables.de/BKLC/BKLC.php?q=7&n=80&k=4) GF(7) codes use block lengths six and eight. For [length 73](https://www.codetables.de/BKLC/BKLC.php?q=7&n=73&k=4) the two triples of blocks of length 24 give nested codes of dimensions three and four. Append zero to a basis of the smaller one, then append one to a vector of the larger outside the smaller. The new coordinate increases the weight of each word outside the smaller code by one.

For $q=8,9$, use a matrix $Q$ whose columns are $(1,x,y,f(x,y))$ over every field pair in lexicographic digit order, followed by $(0,0,0,1)$. Use $f=x^2+xy+y^2$ at eight and $f=x^2+(2+u)y^2$ at nine. Append $(0,1,t,t^2)$ for each $t$ in digit order and then $(0,0,0,1)$. At eight insert $(0,0,1,0)$ immediately before this last position. Repetitions are allowed. Use the following truncations and modifications.

| Field | Lengths | Recipe |
|---|---|---|
| 8 | 67, 74, 75, 76 | Use the length-75 matrix, truncating or padding with zeros. At 74 and 75 zero the first column. |
| 8 | 122, 130 | Use two copies of $Q$ in sequence. Keep the first 122 columns or zero the first column of the full length 130. |
| 9 | 74, 83, 84 | Truncate the length-92 matrix. At 74 and 83 zero the first column. |

The other dimension-four matrices are prefixes of stored Grassl matrices or of a basis built from stored polynomials. The exact input keys in the receipts are as follows.

| Field | Lengths | Source |
|---|---|---|
| 8 | 82–85 | [Braun–Kohnert–Wassermann](https://www.codetables.de/BKLC/BKLC.php?q=8&n=85&k=4) |
| 8 | 90–93 | [Kohnert](https://www.codetables.de/BKLC/BKLC.php?q=8&n=94&k=4) |
| 8 | 98–101 | [Length 103](https://www.codetables.de/BKLC/BKLC.php?q=8&n=101&k=4) |
| 8 | 106–111 | [Length 112](https://www.codetables.de/BKLC/BKLC.php?q=8&n=109&k=4), quasi-cyclic with block length seven |
| 9 | 31–33 | [Hristov](https://www.codetables.de/BKLC/BKLC.php?q=9&n=33&k=4), also shortened on the first pivot for dimension three at lengths 30–32 |
| 9 | 91–94 | [Length 94](https://www.codetables.de/BKLC/BKLC.php?q=9&n=94&k=4) |
| 9 | 100–102 | [Length 102](https://www.codetables.de/BKLC/BKLC.php?q=9&n=100&k=4) |
| 9 | 109, 118 | [Kohnert 109](https://www.codetables.de/BKLC/BKLC.php?q=9&n=109&k=4) and [Kohnert 118](https://www.codetables.de/BKLC/BKLC.php?q=9&n=118&k=4) |

### Lines and Baer subplanes at nine

For every dimension-two target with $r=n-d$, order the ten projective directions as $(0,1)$ and then $(1,a)$ in digit order. List each direction $r$ times and take the first $n$ columns. A nonzero linear form vanishes on one direction and the maximum multiplicity is $r$. This proves distance $n-r$ directly.

For dimension three, write $S=\mathrm{PG}(2,3)\subset\mathrm{PG}(2,9)$. Put $A(x,y,z)=(z,x+z,y)$. Its characteristic polynomial $T^3-T-1$ has no ternary root, hence is irreducible. The maps $I\pm uA$ are invertible since neither eigenvalue $\pm u$ can have this cubic as its minimal polynomial. The three Baer subplanes $S,(I+uA)S,(I-uA)S$ are disjoint as checked by normalizing the 13 column directions of each. Every ambient line meets each Baer subplane. Indeed a homogeneous linear relation over GF(9) pulls back to two homogeneous ternary equations in three unknowns, with a nonzero common solution.

Delete the first $m$ of the three subplanes. The remaining $91-13m$ columns have at most $10-m$ points on any line. In digit order choose the first $a$ for which $x+y+az=0$ meets the remainder in exactly $10-m$ points, and keep those points first. Break ties lexicographically among normalized columns. Prefixes of lengths 68–72 for $m=1$, 58–62 for $m=2$ and 49 for $m=3$ retain the full intersection, so their minimum weights are exactly $n-(10-m)$. These are constructions from the subfield geometry. The [separate plane proof](PLANE.md) gives upper bounds for several smaller dimensions.
