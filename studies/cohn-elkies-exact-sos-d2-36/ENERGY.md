# Gaussian energy at unit number density

The nine degree-159 certificates give positive rational lower bounds for the
mean energy per point, counting ordered pairs and omitting the self term.
The largest relative shortfall against the corresponding lattice is about
$6.08 \times 10^{-10}$, in dimension 24 at $\alpha=2$.

## Normalization and proof (N0)

Write $C=\bigcup_{i=1}^M(v_i+L)$ with distinct cosets and
$\operatorname{covol}(L)=M$. For $g_\alpha(x)=e^{-\alpha\pi\|x\|^2}$ use

$$
E_\alpha(C)=\frac1M\sum_{i,j=1}^M\ \sum_{u\in L}'g_\alpha(u+v_i-v_j),
$$

where the prime omits only $i=j,u=0$. For a Schwartz function
$h\le g_\alpha$ with $\widehat h\ge0$, Poisson summation gives

$$
E_\alpha(C)\ \ge\
\frac1{M^2}\sum_{y\in L^*}\widehat h(y)
   \left|\sum_i e^{2\pi i y\cdot v_i}\right|^2-h(0)
\ \ge\ \widehat h(0)-h(0).
$$

The last inequality retains the zero frequency. The density assumption matters.
With arbitrarily sparse configurations the infimum would be zero. For
unordered pairs divide every bound by two. For broader context and the known
universal optimality results in dimensions 8 and 24, see
[Cohn, Kumar, Miller, Radchenko and Viazovska (2022)](https://annals.math.princeton.edu/2022/196-3/p03).

## The rational witnesses (N1)

Put $m=d/2$, $s=2\pi\|x\|^2$, $a=\min(\alpha,1/\alpha)$, and let
$T=1$ for $a=1$, or $T(s)=\sum_{j=0}^{159}(s/4)^j/j!$ for $a=1/2$.
In either case $T(s)\le e^{(1-a)s/2}$ for $s\ge0$ by the nonnegative
series tail. The JSON provides a polynomial $P$ and its Laguerre sign flip
$Q$. The two rational SOS identities prove $T-P\ge0$ and $Q\ge0$ for
$s\ge0$. Thus $f(x)=P(s)e^{-s/2}\le g_a(x)$ and

$\widehat f(x)=Q(s)e^{-s/2}\ge0$.

* For $\alpha=1/2,1$, use $h=f$. The lower bound is $B=Q(0)-P(0)$.
* For $\alpha=2$, use the same polynomial pair as for $1/2$ and take
  $h=2^{-m}\widehat{(g_{1/2}-f)}=g_2-2^{-m}\widehat f$.
  This gives $h\le g_2$ and $\widehat h=2^{-m}(g_{1/2}-f)\ge0$.
  Now the bound is $(1+B)/2^m-1$. This argument works for arbitrary
  periodic configurations without assuming a dual configuration exists.

Each file records the rational bound in its lower field. The finite
polynomial checks use no numerical evaluation of exponentials. These
nine bounds do not establish universal optimality.

## Construction

The search adapts the perturbed shell interpolation of
[Cohn and Miller, §3](https://arxiv.org/abs/1603.04759).
Take the first $K=40$ distinct positive shell values $s_i$ of the unit
covolume comparison lattice, and replace each by

$$
s_i\left(1+\frac15\max\left(0,\frac{5i-3K}{2K}\right)^2\right).
$$

Write $P=P_e+P_o$ by parity of Laguerre index, so $Q=P_e-P_o$.
Interpolate $P_e$ to $T/2$ and $P_o$ to $T/2-2\epsilon$, in both
value and first derivative at every node, where
$\epsilon(s)=10^{-50}\sum_{j=0}^{159}(s/2)^j/j!$.
The two 80 by 80 systems give candidate coefficients, rounded to multiples
of $10^{-130}$. The search repeats at 480 and 540 decimal digits.

For each $R$ equal to $Q$ or $T-P$, take numerical roots $z_j$ of
$R-\epsilon$, with leading coefficient $\ell$. Form the candidate
$F(t)=\sqrt{\ell}\prod_j(t+\sqrt{-z_j})$ with principal square roots.
The identity $F(t)F(-t)=(R-\epsilon)(-t^2)$ suggests writing
$F(t)=A(-t^2)+tB(-t^2)$. After rational rounding, compute
$R-A^2-sB^2$ **exactly**. Every coefficient is positive, so the

remaining terms are positive multiples of $(s^j)^2$ or $s(s^j)^2$.
The independent verification depends only on the resulting identities.

## Theta comparison

The energy of a lattice $L$ is $U=\Theta_L(i\alpha)-1$. For the unit
covolume triangular lattice the norm form is
$2(x^2+xy+y^2)/\sqrt3$. Splitting $y$ into even and odd values gives
$\Theta_{A_2}(i\alpha)=\theta_3(\tau)\theta_3(3\tau)+
\theta_2(\tau)\theta_2(3\tau)$ for $\tau=2i\alpha/\sqrt3$.
For $E_8$ use $E_4=(\theta_2^8+\theta_3^8+\theta_4^8)/2$,

and for the Leech lattice use $E_4^3-720\Delta$, evaluated at $i\alpha$.
Here $\theta_j$ are the Jacobi constants and $\Delta$ is the modular
discriminant. See [de Laat and Vallentin](https://ir.cwi.nl/pub/24759/24759D.pdf#page=4)
and the [Leech theta identities](https://mathworld.wolfram.com/LeechLattice.html).

| Dimension | $\alpha$ | Bound (rounded) | $U$ (rounded) | $(U-\mathrm{bound})/U$ |
|---:|---:|---:|---:|---:|
| 2 | 1/2 | 1.008477918597920 | 1.008477918597920 | 7.52e-48 |
| 2 | 1 | 0.1595952669639284 | 0.1595952669639284 | 3.98e-47 |
| 2 | 2 | 0.004238959298959991 | 0.004238959298959991 | 8.95e-46 |
| 8 | 1/2 | 15.013391814955802 | 15.013391814955803 | 4.03e-17 |
| 8 | 1 | 0.4557628922687065 | 0.4557628922687093 | 6.24e-15 |
| 8 | 2 | 0.0008369884347376214 | 0.0008369884347376592 | 4.51e-14 |
| 24 | 1/2 | 4095.009794302024 | 4095.009794302030 | 1.45e-15 |
| 24 | 1 | 0.7996528094195895 | 0.7996528094472891 | 3.46e-11 |
| 24 | 2 | 2.391187017598611e-6 | 2.391187019051797e-6 | 6.08e-10 |

[The CSV](results/gaussian_energy_bounds.csv) contains the exact fractions
and Arb comparison intervals for $U$ of width $10^{-68}$. [check_theta.py](check_theta.py) independently encloses these values by
integer interval arithmetic using Machin’s identity, alternating Taylor
bounds for exponentials, a direct triangular lattice sum, and the
divisor-sum and product expansions of $E_4$ and $\Delta$. It verifies

the reported intervals and rounded shortfalls. These comparisons are
unnecessary for the proof of the lower bounds.

## Reproduction

With Python 3.13 and python-flint 0.9.0, run the following in this directory.

~~~sh
CUDA_VISIBLE_DEVICES="" python generate_energy.py
~~~

The script sets FLINT to one thread and rebuilds the nine energy JSON
files and the CSV. The standalone verifier needs only the Python standard
library.
