# Two-sided certificates for the classical kissing LP

[Polynomials](../certificates/kissing.json) and [measures](../certificates/moments.json) bracket the infimum of the **two-point Delsarte linear program** in every dimension from 5 through 48. Each bracket has width below $10^{-18}$ and gives an exact integer floor. Dimensions 8 and 24 have equal endpoints. The lower endpoint constrains the power of this LP. It supplies no construction of a spherical code.

## Upper endpoint

Use the normalized Gegenbauer polynomials for $S^{d-1}$, with $P_0=1$, $P_1=t$ and

$$
(k+d-2) P_{k+1}(t)=(2k+d-2)t P_k(t)-k P_{k-1}(t).
$$

The addition theorem for spherical harmonics expresses the matrix $[P_k(x_i\cdot x_j)]$ as a positive multiple of a Gram matrix. Summing its entries gives a nonnegative number. Each row of the polynomial file stores the coefficients of $f=\sum_k a_kP_k$ in increasing order. They are nonnegative integers with $a_0>0$ and no common divisor above one. The independent verifier converts to the power basis and checks $f\le 0$ by subdivision in Bernstein form on $[-1,1/2]$. On each accepted interval the Bernstein basis functions are nonnegative and the coefficients are nonpositive.

For any nonempty kissing configuration of $N$ vectors, summing $f$ over all ordered pairs yields

$$
a_0 N^2 \le \sum_{i,j} f(x_i\cdot x_j) \le N f(1).
$$

Hence $U=f(1)/a_0=\sum_k a_k/a_0$ gives an upper bound and the stored integer is $\lfloor U\rfloor$.

## Lower endpoint for the LP

A measure row gives a list of pairs $(t_j,w_j)$ with $-1\le t_j\le 1/2$ and $w_j>0$. Add a mass of one at 1. The resulting functional $F(g)=g(1)+\sum_j w_j g(t_j)$ has $F(P_k)\ge 0$ at every positive degree, as proved below. Put $L=F(1)=1+\sum_j w_j$, where the argument 1 denotes the constant function. For **any** feasible two-point polynomial $g=\sum b_kP_k$,

$$
g(1)\ge F(g)=\sum b_k F(P_k)\ge b_0 L.
$$

This also holds for convergent nonnegative Gegenbauer expansions with $g(1)<\infty$ by absolute convergence. Thus the LP infimum lies in $[L,U]$. The exact comparison $\lfloor U\rfloor\le L$ establishes the optimal integer floor for any degree. Stronger bounds using additional geometric constraints or higher-point methods remain possible.

### Checking all degrees with a finite calculation

Degrees 1 through 31 use the recurrence. For the tail, let $Z$ have density proportional to $(1-z^2)^{(d-4)/2}$ on $[-1,1]$. Put $r=\sqrt{1-t^2}$ and $W=t+irZ$. The [Laplace integral for the normalized Gegenbauer polynomial](https://dlmf.nist.gov/18.10.E4) gives $P_k(t)=\mathbb E W^k$.

One can also verify the integral directly. Integrating the derivative of $(1-z^2)^{(d-2)/2}h(z)$ gives

$$
(d-2)\mathbb E[Zh(Z)]=\mathbb E[(1-Z^2)h'(Z)].
$$

Choosing $h(z)=(t+irz)^k$, multiplying by $ir$ and using $r^2(1-Z^2)=W^2-2tW+1$ gives the recurrence above, with initial values $1,t$. Choosing $h(z)=z^{2j+1}$ gives $u_0=1$ and $u_{j+1}=u_j(2j+1)/(2j+d-1)$ for $u_j=\mathbb E Z^{2j}$.

Since $|W|\le 1$, for $k\ge32$ the verifier uses the rational bound

$$
|P_k(t)|\le \mathbb E |W|^{32}
=\sum_{j=0}^{16}\binom{16}{j}t^{32-2j}(1-t^2)^j u_j = H(t).
$$

In 42 dimensions the weighted sum $\sum_j w_jH(t_j)$ is at most 1. The other two measures have unit mass at $-1$ and equal weights at opposite interior nodes. Odd degrees cancel by symmetry. At even degrees the two endpoints contribute 2 and the interior weighted sum of $H$ is at most 2.

## Reproduction

Run `CUDA_VISIBLE_DEVICES="" python3 -I -B lp/kissing.py` from the package root to regenerate both JSON files. Output columns give dimension, degree, atom count before adding the unit mass at 1, and integer floor. Run the independent verifier after regeneration.

For the 42 nonexceptional dimensions the generator maximizes total mass with the first 26 moment constraints on a changing dyadic grid. A simplex basis gives both weights and the coefficients for the upper endpoint. The starting grid has step $2^{-5}$. Each refinement halves the step and prices the neighboring nodes of the current basis, down to $2^{-64}$. Intermediate arithmetic uses signed integers with 320 fractional bits. To make room for rounding, the generator reduces the constant coefficient from 1 by $10^{-27}$ and scales the weights by $1-10^{-29}$ before exporting rational data. These heuristics have no role in acceptance. The proof covers the entire interval and all degrees without a root finder.

For dimensions 8 and 24 the generator multiplies $(t+1)(t-1/2)$ by squares at $-1/2,0$ and, in dimension 24, also at $\pm1/4$. It uses the standard distance distributions associated with the $E_8$ and Leech shells as measures. The moment proof checks these directly without relying on shell enumeration.

## Prior art and scope

The integer LP bounds are N0. Levenshtein and Odlyzko–Sloane obtained the sharp cases in dimensions 8 and 24. [Kuklin, section 1 and equation (1.4)](https://www.mathnet.ru/eng/timm881) credits D. V. Shtrom with solving the other LP cases in this range. See also [Afkhami-Jeddi, Cohn, Hartman, de Laat and Tajdini, section 5](https://doi.org/10.1007/JHEP12%282020%29066). [Kravatskiy’s comparison in dimensions 49 to 96](https://github.com/alexlegeartis/KissingNumbers/blob/main/upper_bounds/BANDS.md#sharp-integer-comparison-for-the-two-point-lp) uses the same integral estimate with a different cutoff. [Cohn’s kissing table](https://cohn.mit.edu/kissing-numbers/) includes stronger bounds beyond the two-point LP.

## Numerical display of exact brackets

The two decimal columns round the rational endpoints outward to 18 decimal places. The width guarantee applies to the exact JSON fractions. The last column gives the best possible integer upper bound from this LP.

| Dimension | Degree | Atoms | Lower display | Upper display | Floor |
|---:|---:|---:|---:|---:|---:|
| 5 | 10 | 7 | 46.337572561085512677 | 46.337572561085512678 | 46 |
| 6 | 10 | 7 | 82.631215291306733619 | 82.631215291306733620 | 82 |
| 7 | 10 | 8 | 140.162445467013321970 | 140.162445467013321971 | 140 |
| 8 | 6 | 4 | 240.000000000000000000 | 240.000000000000000000 | 240 |
| 9 | 11 | 9 | 380.099072364521113916 | 380.099072364521113917 | 380 |
| 10 | 11 | 8 | 595.828789490024903506 | 595.828789490024903507 | 595 |
| 11 | 11 | 8 | 915.389529900941647684 | 915.389529900941647685 | 915 |
| 12 | 11 | 8 | 1416.090276855960981049 | 1416.090276855960981050 | 1416 |
| 13 | 12 | 9 | 2233.633215588043792337 | 2233.633215588043792338 | 2233 |
| 14 | 12 | 10 | 3492.215428860413041869 | 3492.215428860413041870 | 3492 |
| 15 | 12 | 10 | 5431.025879228945724869 | 5431.025879228945724870 | 5431 |
| 16 | 13 | 11 | 8313.780840927505482796 | 8313.780840927505482797 | 8313 |
| 17 | 13 | 11 | 12218.673076953898438027 | 12218.673076953898438028 | 12218 |
| 18 | 13 | 10 | 17877.063321916803994029 | 17877.063321916803994030 | 17877 |
| 19 | 13 | 10 | 25900.782642950502245743 | 25900.782642950502245744 | 25900 |
| 20 | 13 | 10 | 37974.000585833333119032 | 37974.000585833333119033 | 37974 |
| 21 | 13 | 10 | 56851.688039585287651114 | 56851.688039585287651115 | 56851 |
| 22 | 14 | 12 | 86537.482976773273236293 | 86537.482976773273236294 | 86537 |
| 23 | 14 | 12 | 128095.853771600657411835 | 128095.853771600657411836 | 128095 |
| 24 | 10 | 6 | 196560.000000000000000000 | 196560.000000000000000000 | 196560 |
| 25 | 15 | 13 | 278364.372586791944875151 | 278364.372586791944875152 | 278364 |
| 26 | 15 | 13 | 396976.994173923787264476 | 396976.994173923787264477 | 396976 |
| 27 | 15 | 12 | 560690.420135127021494517 | 560690.420135127021494518 | 560690 |
| 28 | 15 | 12 | 790708.662965012708431720 | 790708.662965012708431721 | 790708 |
| 29 | 15 | 12 | 1130873.532818048335050445 | 1130873.532818048335050446 | 1130873 |
| 30 | 15 | 12 | 1653914.179426555309599065 | 1653914.179426555309599066 | 1653914 |
| 31 | 16 | 13 | 2438559.595241242545977208 | 2438559.595241242545977209 | 2438559 |
| 32 | 16 | 14 | 3522526.822382310029372404 | 3522526.822382310029372405 | 3522526 |
| 33 | 16 | 12 | 5218244.641688254068386368 | 5218244.641688254068386369 | 5218244 |
| 34 | 17 | 15 | 7519512.626862907575409368 | 7519512.626862907575409369 | 7519512 |
| 35 | 17 | 15 | 10510137.831239557163955736 | 10510137.831239557163955737 | 10510137 |
| 36 | 17 | 14 | 14712728.172256816922693494 | 14712728.172256816922693495 | 14712728 |
| 37 | 17 | 14 | 20307210.872178877744219731 | 20307210.872178877744219732 | 20307210 |
| 38 | 17 | 14 | 28368884.220932851619132430 | 28368884.220932851619132431 | 28368884 |
| 39 | 17 | 14 | 40378936.865022652223486042 | 40378936.865022652223486043 | 40378936 |
| 40 | 18 | 15 | 58577700.226397299269697600 | 58577700.226397299269697601 | 58577700 |
| 41 | 18 | 15 | 83058041.988182694486659474 | 83058041.988182694486659475 | 83058041 |
| 42 | 18 | 15 | 118523067.869823282358272636 | 118523067.869823282358272637 | 118523067 |
| 43 | 19 | 15 | 173139805.954250454979166889 | 173139805.954250454979166891 | 173139805 |
| 44 | 19 | 17 | 245781827.961670090004322050 | 245781827.961670090004322051 | 245781827 |
| 45 | 19 | 17 | 341653123.763446811475858396 | 341653123.763446811475858397 | 341653123 |
| 46 | 19 | 16 | 473143583.122001758354280555 | 473143583.122001758354280556 | 473143583 |
| 47 | 19 | 16 | 646517419.165934109629469346 | 646517419.165934109629469348 | 646517419 |
| 48 | 19 | 16 | 895493993.063274276938946433 | 895493993.063274276938946435 | 895493993 |

## Exchange trials at other angular cutoffs

Use `CUDA_VISIBLE_DEVICES="" python3 -I -B lp/additional.py input.csv output.json --workers 3` on a CSV with columns `d,c`. A cutoff $0\le c<1$ may be a fraction or an exact decimal. The generator removes duplicate requests, retaining their first occurrences. For each row it adds the exact endpoint $c$ to the dyadic grid, then runs the same exchange with target degree 12 when $c\le 1/5$, 18 when $1/5<c\le 2/5$, or 26 otherwise. The `--degree` argument overrides that choice.

The output is a list of polynomial rows with the same fields as the kissing certificates. Here the sign interval is $[-1,c]$. A polynomial that fails the preliminary Bernstein test is omitted, as is a failed simplex search. An optional `atoms` field supplies a lower endpoint for this LP only if the ordinary tail test $\sum w_j H(t_j)\le 1$, all 31 finite tests, the width test and the integer floor test pass. The symmetric exception described above is reserved for the dedicated kissing certificates. For rows without a measure the exported polynomial alone provides an upper bound. The independent verifier must check each retained claim separately.
