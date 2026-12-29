# Structured witnesses in dimensions 33 through 48

[Five-coordinate supports](packs.json) · [Two-shell codes](splice.json) · [Binary sign codes](binary.json) · [UTC and SHA-256 inventory](sources/pins.csv)

These 39 configurations are constructive lower bounds on code size. Several of the smaller configurations follow from other bounds by deleting points or increasing the dimension. The count measures explicit constructions only. The Cohn pin has no same-dimension rows in this range. No public record or new optimality claim is attached to these examples.

## Five-coordinate supports

[Cohn's 704-point construction](https://spherical-codes.org/code/32/704) supplied the pattern. Its [saved coordinates](sources/704.csv) use all 16 even sign patterns on each of 44 five-subsets. We use the same rule. Two different signs on one support disagree at least twice, so their dot product is at most 1. Two different supports share at most one coordinate, giving the same upper bound. Norm squared is 5 and equality is realized by changing exactly two signs. It suffices to check the 16 sign patterns once and the distinctness of all ten coordinate pairs per support.

All 16 block counts attain the lower endpoints in the [pinned Brouwer table](sources/Andw.html), section [Values of A(n,8,5)](https://aeb.win.tue.nl/codes/Andw.html). The intervals in this column apply only to support packings. They do not bound arbitrary spherical codes. The elementary estimate for the number of blocks is $\lfloor d\lfloor(d-1)/4\rfloor/5\rfloor$, since each point accounts for four new pairs in each incident block.

| d | Brouwer A(d,8,5) | Blocks | N at 1/5 | Construction or archived input |
|---:|---:|---:|---:|---|
|33|48 to 51|48|768|[Cyclic starters](sources/i33.5) and one fixed point|
|34|52 to 54|52|832|[Binary incidence](sources/a34.8.5.52)|
|35|56|56|896|Cyclic search with three fixed points|
|36|57|57|912|Remove one point from the nine added to dimension 28|
|37|65|65|1040|Nine parallel classes and two extra blocks|
|38|67 to 68|67|1072|[Eli Krenzke](sources/a38.8.5.67H)|
|39|70|70|1120|[Curtis Doering](sources/a39.8.5.70H)|
|40|72|72|1152|Remove a point from the 41-point design|
|41|82|82|1312|Two cyclic starters|
|42|84|84|1344|Four orbits of length 21|
|43|86|86|1376|Two cyclic starters|
|44|88|88|1408|Two cyclic starters|
|45|99|99|1584|[Krčadinac catalogue](sources/steiner.des), second design|
|46|101|101|1616|[Robert Łojewski](sources/a46.8.5.101H)|
|47|103|103|1648|[Curtis Doering](sources/a47.8.5.103H)|
|48|105|105|1680|[Jordan Boisclair](sources/a48.8.5.105H)|

For 38 points, the filename linked from the table returned HTTP 404. The corresponding hexadecimal file with suffix H was available. The [older 66-block example](sources/a38.8.5.66) was also screened. The 45-point data come from the [older catalogue](https://web.math.pmf.unizg.hr/~krcko/results/steiner-oldoldold.html) of 30 examples. The [expanded catalogue](https://web.math.pmf.unizg.hr/~krcko/results/steiner.html) uses a different archive.

In dimension 35, simultaneous rotation of four eight-cycles fixes three points. Each fixed point completes a parallel class of eight four-subsets. Two initial classes determine unused cyclic pair differences. A search fills these with a third class and four orbits of five-subsets. For 42 points the [C11 search](orbit.c) instead uses two 21-cycles. The four representatives meet the first cycle in 1, 4, 2 and 3 points. All intra-cycle differences are unsigned and all inter-cycle differences are oriented from the first cycle to the second. Bit masks enforce disjointness. Both searches are replayed by the builder.

For 37 points, index a set of 27 points by triples over the ternary field in base-three order and adjoin point 27. The first parallel class consists of $\{0,9,18,27\}$ and the translates of $\{3,4,6,17\}$ and $\{2,16,19,23\}$ by the subgroup $\{0,9,18\}$. Translate this class by elements 0 through 8, fixing point 27. Adjoin a distinct new point to each class, then put two blocks on the nine new points sharing a single point. This realizes the resolvable construction indicated in Brouwer's table.

## Two-shell augmentation

Use the 99-block design on 45 points for both dimensions. Its binary incidence kernel consists of words with even intersection with each block. The builder searches it for a five-dimensional subspace of minimum weight at least 20 and a coset of minimum weight at least 16. Complementing any word changes its parity on every five-subset in the design. Let bit 1 indicate a minus sign.

* In 45 dimensions use the 32 complemented subspace words as dense sign vectors. Scale the 1584 sparse vectors by 3. Both shells have squared norm 45. The dense pair dot products are at most $45-40=5$ and the mixed products are at most $3(5-2)=9$. The result has **1616 points**.
* In 46 dimensions append $+2$ to the first dense shell and $-2$ to the 32 complemented coset words. Zero-pad the sparse vectors and multiply by $7\sqrt{5}/5$. Both shells have squared norm 49. At equal heights the dense products are at most $45-40+4=9$. At opposite heights they are at most $45-32-4=9$. Mixed products are at most $21\sqrt{5}/5$, which is below $49/5$. The result has **1648 points**.

The two constructions add 32 and 64 points to the common sparse base. In dimension 46 the independent 101-block support design already gives 1616 points. Both splices have maximum cosine exactly $1/5$ from sparse pairs. Targeted searches on 29 December 2026 used the dimensions and sizes 45/1616 and 46/1648 with “spherical codes”, “1/5”, “Steiner” and “parity”. They located no direct match for the dense augmentation. The absence of a same-dimension benchmark leaves its novelty unresolved. The sparse rule and the underlying designs have public precedents.

## Binary sign codes

Each list of integers gives generator rows, with coordinate zero in the least significant bit. Take all XOR sums and replace each bit $b$ by $(-1)^b$. Norm squared is $d$. Translation by XOR permutes the code and acts on sign vectors by coordinate sign changes, so the minimum weight $h$ of a nonzero sum gives the exact maximum $1-2h/d$. The generator includes only cases below the twelve-place ceilings of the equal-size 32-dimensional reference after embedding. This comparison alone confers no priority. Some cases are weaker than deletion from the block constructions above.

| d | N | Maximum cosine | Provenance |
|---:|---:|---:|---|
|35|128|3/35|Shorten [36,8,16](sources/g36-8.html)|
|35|256|1/7|Puncture the same code|
|36|256|1/9|[Stored matrix](sources/g36-8.html)|
|37|256|5/37|Shorten the length-38 extension|
|37|512|7/37|Puncture the length-38 extension|
|38|512|3/19|Parity-extend [37,9,15](sources/g37-8.html)|
|39|512|7/39|Shorten the length-40 construction|
|40|1024|1/5|Quadratic evaluation with an affine suffix|
|41|1024|9/41|Append one linear functional to length 40|
|42|256|1/7|[Stored matrix](sources/g42-8.html)|
|42|512|4/21|Puncture [Kohnert's code](sources/g43-9.html)|
|43|512|7/43|[Kohnert](sources/g43-9.html)|
|44|256|3/22|Shorten and puncture [Kurz's code](sources/g46.html)|
|44|512|2/11|Puncture twice|
|45|256|1/9|Shorten|
|45|512|7/45|Puncture|
|45|1024|1/5|[Three cyclic blocks](sources/g44-10.html)|
|46|512|3/23|[Kurz](sources/g46.html)|
|46|1024|5/23|Puncture the length-48 code twice|
|47|1024|9/47|Puncture once|
|48|1024|1/6|[Gulliver and Bhargava](sources/g48.html)|

Matrix and polynomial references are pinned extracts from [Markus Grassl's code tables](https://www.codetables.de/). For lengths 45 and 48 take the first ten simultaneous cyclic shifts of the listed generating polynomials. The length-40 variant follows the idea of [Construction X](sources/g40-10.html). Represent $\mathbb F_{32}$ modulo $x^5+x^2+1$. Evaluate all binary affine functions on this field and add any combination of the four low bits of the cube map. Append the eight evaluations of an affine function on three bits using the four quadratic selectors as coefficients. The first 32 coordinates alone serve as an intermediate block. The result is verified directly by weight enumeration.

## Replay

From the study root, this command regenerates all three JSON files offline. It uses a temporary C11 executable, standard Python and the saved sources. The separate verifier needs no compiler. The optional [fetch script](fetch.py) skips saved files.

```bash
(cd lifts && CUDA_VISIBLE_DEVICES="" python3 -I -B -W error build.py)
```
