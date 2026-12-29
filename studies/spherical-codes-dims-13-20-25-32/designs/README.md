# Two algebraic starts for seven rational codes

[triangle.py](triangle.py) and [hadamard.py](hadamard.py) generate the search directions under [wins](wins/). They do not load public coordinates. The dimension 19 search uses explicit latitude equations. Dimension 26 starts from a finite design and uses numerical optimization. The public sources that informed both choices are listed below. Only the rational coordinates in the parent study's JSON files enter the final geometric checks.

## Dimension 19

The [18-dimensional 96-point code](https://spherical-codes.org/code/18/96) is credited to T. Ericson and V. Zinoviev, *Codes on Euclidean spheres* (2001). The [19-dimensional 102-point extension](https://spherical-codes.org/code/19/102) is credited to Henry Cohn (2023) enlarging their code. All four target sizes inherit that extension's $1/7$ bound by deletion. We reconstruct the base using three real mutually unbiased bases and replace the common latitude on one of them by a decreasing sequence of signed heights. Each target size uses distinct parameters.

Index coordinates by $j\in\mathbb F_2^4$. Use the standard basis and the two bases

$$
 B_i(j)=(-1)^{i\cdot j}/4,\qquad
 C_i(j)=(-1)^{i\cdot j+j_1j_2+j_3j_4}/4.
$$

With both signs these last two are the sign images of $\mathrm{RM}(1,4)$ and one quadratic coset. The two independent binary products in the exponent make the sum of each quadratic character with a linear term equal to $\pm4$, so the absolute transition products are $1/4$. Giving the three signed bases equilateral latitude vectors of norm $1/\sqrt7$ and equatorial radius $\sqrt{6/7}$ produces the 18-dimensional seed.

For the lift let $t=1/7-\epsilon$, $a=\sqrt{1-t}$, $c=\sqrt{(9t-1)/8}$ and $d=\sqrt{t-c^2}$. The two dense blocks are

$$
 (\pm a B_i,-c,d,0),\qquad (\pm a C_i,-c,-d,0).
$$

Different indices in one block have product $t$. The largest possible cross product is $a^2/4+2c^2-t=t$. On the coordinate axes use

$$
 (\pm\sqrt{1-b(h)^2-h^2}\,e_j,b(h),0,h),\qquad
 \frac a4\sqrt{1-b(h)^2-h^2}=t+c b(h).
$$

Choose the positive quadratic root. The second equation ensures maximum cross product $t$ with the dense blocks. For each sign of height, start a separate sequence of magnitudes. A pole is $(0^{16},q,0,\pm p)$ with $q=-0.7559$ and $p=\sqrt{1-q^2}$. With a pole on that side choose the largest starting height $h$ from $qb(h)+ph=t$. At odd sizes omit the positive pole and use $2(b(h)^2+h^2)-1=t$ for the positive start. This saturates the product between the two points over a single axis and allows a larger initial displacement. Given magnitude $h$, solve $b(h)b(u)+hu=t$ for the next magnitude $0<u<h$. The radial function is even. The code uses 55 decimal digits and 150 bisections per root.

| Size | $10^{12}\epsilon$ | Heights per sign | Extra height | Poles |
|---:|---:|---:|---:|---:|
| 95 | 7.95 | 7 | $1.85\times10^{-6}$ | 1 |
| 96 | 4.50 | 7 | 0 | 2 |
| 97 | 1.35 | 8 | none | 1 |
| 98 | 0.75 | 8 | none | 2 |

Each height is used on a separate axis and gives two points. This accounts for all rows, with 64 more from the dense blocks. The recurrence fixes only selected contacts. The independent verifier checks the remaining pairs as well. Equal-height and random small perturbations did not yield a useful clearance in the initial trials.

## Dimension 26

The reference for the [25-dimensional 72-point bound](https://spherical-codes.org/code/25/72) is Drew Garman, *Exact contact parameters and machine-verified certificates for spherical codes* (2026). The [26-dimensional 72-point file](https://spherical-codes.org/coordinates/26/72) is credited to Henry Cohn and the [74-point file](https://spherical-codes.org/coordinates/26/74) to Antoine Jay. Their snapshots are [here](../prior_art/seeds/26-72.csv) and [here](../prior_art/seeds/26-74.csv). Inspection of their inner products and of a small singular direction in the 72-point file suggested lifting a single distinguished vertex per triangle, with the distinguished vertices sharing a common negative neighbor. This insight informed the search after lifting all three members together fell short. No coordinates, row order, or optimized displacements were copied from these files.

We enumerate a dephased Butson matrix $H$ of size 12 with entries in the cube roots of unity. With $\omega=e^{2\pi i/3}$ write $H_{ij}=\omega^{A_{ij}}$. The first column and row of $A$ vanish. Each other row has four entries of each residue, and each difference of distinct rows does too. Backtracking through balanced rows with this test gives $HH^*=12I$. The 72 complex vectors in $\mathbb C^{12}$ before embedding are

$$
 \omega^k e_j,\quad -\omega^k H_j/\sqrt{12},\qquad k=0,1,2.
$$

Here $H_j$ denotes a row. Concatenate the real and imaginary coordinates, scale by $\sqrt{1-t_0}$, and append $+\sqrt{t_0}$ on the first block and $-\sqrt{t_0}$ on the second, where $t_0=1/(1+8\sqrt3)$. Different triangles within a block give product $t_0$. Between blocks the largest product is $(1-t_0)/(2\sqrt{12})-t_0=t_0$. In the first ten coordinate triangles, select $k=0$, so these vertices are all negative neighbors of $-H_0/\sqrt{12}$ before adding the latitude.

Following the multiscale tangent method of Wave 1, give the ten selected vertices alternating height signs. For each sign, start with scale $s_+$ or $s_-$ and multiply by $0.15$ after each pair. Assign every other point scale $0.4$ times the smallest selected scale, with initial height zero. For base row $Y_i$ let $D_i=s_i^2(I-Y_iY_i^T)u_i$, $h_i=s_i v_i$ and $L_i=\sqrt{1+\|D_i\|^2+h_i^2}$. The search directions are $(Y_i+D_i,h_i)/L_i$.

On the original positive contacts use target $t=t_0-\epsilon$. Minimize the sum of squared positive parts of

$$
 \frac{\epsilon+D_i\cdot Y_j+D_j\cdot Y_i+D_i\cdot D_j+h_i h_j-t(L_iL_j-1)}
      {\max(s_i^2,s_j^2)}
$$

plus the squared positive parts of $|v_i|-1$. The code evaluates $L_i-1$ by rationalization and uses SciPy L-BFGS-B for up to 1,500 iterations. For each needed pole, minimize the largest dot product with $(z,\pm1)$ over $z\in[-1,1]^{25}$ by linear programming, then normalize the pole. At 73 points retain the better sign. All three searches have independent parameters.

| Size | $s_+$ | $s_-$ | $10^{12}\epsilon$ | Poles |
|---:|---:|---:|---:|---:|
| 72 | 0.65 | 0.65 | 100 | 0 |
| 73 | 0.50 | 0.26 | 30 | 1 |
| 74 | 0.26 | 0.26 | 20 | 2 |

## Optional CPU replay

Run from this directory. These commands rewrite the seven direction files. The standard library suffices for the first generator. The second was run using CPython 3.14.8, NumPy 2.6.0 and SciPy 1.18.1. Different numerical libraries may change the search output. The parent study's exact verification is independent of both generators.

```sh
export CUDA_VISIBLE_DEVICES="" OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
python -I -B triangle.py
python -I -B hadamard.py
```
