# Lifting an affine plane

The [59 directions in dimension 27](wins/d27_n59.csv) come from the affine plane of order five, two new coordinates and four poles. The maximum cosine after numerical search is about 0.039966671415666. The pinned [59-point entry](https://spherical-codes.org/code/27/59) credits A. Canli and displays 0.039966730086. A better packing would be compatible with local optimality of another configuration.

[Henry Cohn's 25-dimensional code with 55 points](https://spherical-codes.org/code/25/55) suggested the construction. Its pair products have the point and line incidence pattern below. The [saved file](inspect/25-55.csv) and [download record](inspect/sources.tsv) are for attribution. The radial groupings and poles were also motivated by inspecting the Gram matrices of [Henry Cohn's 26,57](../prior_art/seeds/26-57.csv) and [Joseph Ryan Crawford's 27,58](../prior_art/seeds/27-58.csv). These are structural influences. The replay generates all initial positions analytically without loading public coordinates.

## Construction

Use coordinates indexed by $p\in\mathbb F_5^2$. Take all 25 point vectors and 30 line vectors
$$
v_p=\sqrt{24/25}\,e_p+a\mathbf1,\qquad
v_L=\frac{(1/25+a)\mathbf1-(12/25)\chi_L}{\sqrt{24/25}},\qquad
a=(7/5-\sqrt{24/25})/25 .
$$
Each parallel class consists of five equations $ax-by=k$ for a direction $(b,a)$, with coefficients here interpreted in the finite field. Distinct point vectors have product $1/25$. Incidence gives $-11/25$, and parallel lines give $-1/5$. All remaining distinct pairs have product $1/25$.

Group by the action of the four nonzero scalar multipliers of the plane. The origin and six lines through it are fixed. The other 48 vectors split into six point orbits and six line orbits of four vectors each. Use the seven-dimensional subspace spanned by the origin coordinate and the six normalized indicators of the nonzero radial classes. Subtract each orbit mean, leaving a regular tetrahedron in the 18-dimensional orthogonal complement. Preserve its shape and orientation. Vary its scale and center, taking every center in the seven-dimensional subspace augmented by two new axes. The seven fixed points and the four initial poles on the new axes move individually in this nine-dimensional space.

For center $u_i$ the tetrahedral radius is $s_i=\sqrt{1-\|u_i\|^2}$. The product within its orbit is $(4\|u_i\|^2-1)/3$. Across orbits the maximum is $u_i\cdot u_j$ except between a point orbit and a line orbit of different directions. In that case the maximum gains $s_i s_j/(3\sqrt5)$ since each line meets one of the four radial points, leaving three nonincidences. These constraints reduce the numerical search to 23 rows. The final proof expands all 59 rows and uses all 1,711 pairs.

## Search and replay

[affine_plane.py](affine_plane.py) perturbs the six through-lines in the new coordinates with NumPy seed 5 and standard deviation 0.15. L-BFGS-B first penalizes squared excess above 0.0399997. With $f$ the vector of contact values and $J$ its Jacobian, the next stage approximately minimizes $\max_i(f_i+J_i h)+\lambda\|h\|^2/2$. It solves the dual quadratic over nonnegative weights summing to one by changing the set of positive weights. It adjusts the damping after each trial and sometimes corrects the residuals on the active constraints. The search allows 600 such steps. A [local replay](replay.txt) reproduced the saved decimal rows. Numerical drift is possible on other machines. Run from this directory with NumPy and SciPy installed.

```bash
export CUDA_VISIBLE_DEVICES=""
python -I -B affine_plane.py
python -I -B controls.py
```

Related trials at $(26,57),(27,58),(28,61),(29,63)$ failed to lower the pinned ceilings. For example, calling `attempt(26,57,12,5000)` produced about 0.03999977678634 versus 0.039999775883. The saved search directions are only inputs to the separate rational conversion.

## Two structure screens

[controls.py](controls.py) checks the [listed comparisons](controls.txt) with integers and fractions. None is counted as an improvement.

* Extend the Wave 1 signed lines built from the 253 binary Golay heptads and 23 letters. The centered integer rows with one additional coordinate of weight 69 have squared norm 2645 and absolute cross product 529 before adding negatives. The centering constraint leaves dimension at most 23. Adding both signs of each of $d-23$ orthogonal axes preserves maximum $1/5$. This ties the inherited ceiling at $(25,556)$ and misses at higher dimensions.
* Evaluate $a\cdot x+b\cdot x^3$ over the 31 nonzero elements of the binary field defined by $X^5+X^2+1$, using binary coordinate dot products. Squaring is linear and multiplication is bilinear, so these are punctured second-order Reed–Muller words. The 1,024 distinct words form a linear code of minimum weight 12. Mapping bits to signs gives maximum $7/31$, including after zero extension to dimension 32. This matches both ceilings. The table credits Kevin Li in dimension 31.
