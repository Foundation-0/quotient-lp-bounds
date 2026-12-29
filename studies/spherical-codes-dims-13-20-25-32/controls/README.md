# Analytic controls

The [screen](screen.py) compares **46** dimension and size pairs with the [original benchmark expansion](../prior_art/benchmarks.csv). [Eleven ceilings tie, 35 are higher, and none improve](results.csv). The calculations use exact Gram values for structural starting shapes. The main study excludes all of these comparisons from the certificate count and pair total. No public coordinate file is an input to this screen.

The program requires Python 3.12 or later for integer `math.sumprod`. From the study root, run

```bash
export CUDA_VISIBLE_DEVICES="" OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python -I -B -W error controls/screen.py | cmp - controls/results.csv
```

The CSV gives the exact maximum cosine, the smallest listed size at least as large as the tested size, its original decimal token, the candidate ceiling, and the signed reduction in units of $10^{-12}$. For a code with positive maximum, adding both signs of each axis in its orthogonal complement preserves that maximum. The only new products are 0 and $-1$.

| Family | Cases | Equal ceilings | Construction |
|---|---:|---:|---|
| Coxeter–Todd | 6 | 0 | Whole shell or projected cap, then signed poles in dimensions 13–15 |
| Barnes–Wall | 5 | 0 | Projected cap and signed poles in dimensions 16–20 |
| Nordstrom–Robinson | 13 | 8 | Four shortenings including the original, five signed-axis variants and four simplex latitudes |
| Golay | 16 | 1 | Two constructions each with signed poles in dimensions 25–32 |
| Quadratic binary subcode | 6 | 2 | Five shortenings and one pole extension in dimensions 27–32 |

## Shells and projections

The reference shell sizes are from Nebe and Sloane's [Coxeter–Todd](https://www.math.rwth-aachen.de/~Gabriele.Nebe/LATTICES/K12.html) and [Barnes–Wall](https://www.math.rwth-aachen.de/~Gabriele.Nebe/LATTICES/BW16.html) catalogue entries. The [Sloane catalogue](../prior_art/sloane.html#DIM16) also lists the latter shell. The script constructs the directions as follows.

* For $K_{12}$ take the inverse image of the hexacode in six Eisenstein coordinates modulo two. With $w^2+w+1=0$ over the binary field, use columns $a,b,c,a+b+c,a+wb+w^2c,a+w^2b+wc$. There are 36 doubled units on single axes and $45\cdot16=720$ unit lifts of weight-four words. With the complex unit $\omega=(-1+i\sqrt3)/2$, encode the representatives $1,\omega,\omega^2$ by $(2,0),(-1,1),(-1,-1)$ with weights $1,3$. The code checks all 756 directions against squared norm 16 in this scale.
* For $\mathrm{BW}_{16}$ use [Construction B with the first-order Reed–Muller code](https://magma.maths.usyd.edu.au/magma/pdf/examples.pdf). The unscaled representatives of squared norm 8 comprise 480 pairs of signed twos and $30\cdot128=3840$ sign choices with even minus parity on the affine hyperplanes of $\mathbb F_2^4$.
* In each shell the verified maximum is $1/2$. Fix the first point $p$ and select all $x$ with $2\langle x,p\rangle=\|p\|^2$. Replace them by $2x-p$, perpendicular to $p$ with squared norm $3\|p\|^2$. The caps have 82 and 280 points respectively and both projected maxima are $1/3$.

## Binary codes and latitudes

At length 16, [Nordstrom–Robinson](https://errorcorrectionzoo.org/c/nordstrom_robinson) is the common small Kerdock and extended Preparata example. A clique search among the 64 homogeneous square-free quadratic forms in four variables selects eight with pairwise bent differences. Adding every affine function to each form gives 256 words. A Hamming distance $h$ at length $d$ corresponds to cosine $1-2h/d$ for normalized sign vectors. Shortening fixes leading zero bits and deletes those positions. The full 256 words give maximum $1/4$, unchanged by adding the 32 signed coordinate vectors.

Within each affine coset the vectors form a signed orthonormal basis. Between two cosets the absolute cosine is $1/4$. For $k=2,3,4,5$, attach to the first $k$ bases the vertices of a unit regular simplex in $k-1$ additional dimensions. Scale each original component by $\sqrt{1-s}$ and each simplex component by $\sqrt{s}$. Balancing the within-basis and cross-basis maxima gives
$$s=(1-s)/4-s/(k-1)=(k-1)/(5k-1).$$
All four ceilings match the table, including $(18,96)$ at $1/7$. The [asymmetric construction](../designs/README.md) starts from the same type of base.

At length 32 evaluate $L(x^3)+A(x)$ for every binary linear functional $L$ and affine functional $A$ on $\mathbb F_{32}$ in the polynomial basis modulo $x^5+x^2+1$. Squaring is linear, so the 2,048 words belong to $\mathrm{RM}(2,5)$. The script checks all Hamming distances. Shortening once gives 1,024 words with maximum $7/31$. Retaining 1,022 of these and adding two poles in dimension 32 gives the same maximum. Both ceilings match the [Kevin Li entry](https://spherical-codes.org/code/31/1024) and its [extension](https://spherical-codes.org/code/32/1024).

## Golay constructions

The binary generator $1+x+x^5+x^6+x^7+x^9+x^{11}$ and an overall parity bit give the extended Golay code. The script checks the weight enumerator and the intersection sizes $0,2,4$ of its 759 octads. These account for all five-subsets because $759\binom85=\binom{24}5$, recovering the [Witt Steiner system](https://aeb.win.tue.nl/2WF02/Witt.pdf). Centered octad incidence vectors have maximum $1/4$.

For the second variant use the signed-line formula also used in Wave 1. Removing the last letter from octads through it gives 253 heptads $H$ on 23 letters. Use $(23\chi_H-7\mathbf1,1)$ and $(46e_i-2\mathbf1,-3)$ with last weight 69. The first block sums to zero, leaving a space of dimension 23. Each squared norm is $5\cdot23^2$. Taking both signs gives 552 points at maximum $1/5$. With four additional poles at $(25,556)$ this matches the inherited 562-point ceiling. With six at $(26,558)$ it misses the inherited 571-point ceiling by one unit.
