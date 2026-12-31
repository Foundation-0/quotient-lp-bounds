# Rational Cohn–Elkies certificates

All **16 packing bounds** and **nine Gaussian energy bounds** passed exact
coefficient checks. Nine additional packing certificates show how the bounds
change with degree in dimensions 2, 8 and 24. The largest relative excess
over a published numerical LP estimate among the 14 degree-255 results is
about $9.43\times10^{-12}$ in dimension 36. There the certified bound is

still about 29 times the density of the record packing. This distinction
matters when interpreting convergence to an LP estimate.

[Atlas CSV](results/sphere_packing_atlas.csv) · [Degree comparisons](results/convergence.csv) · [Energy CSV](results/gaussian_energy_bounds.csv) · [Verification instructions](STAGING.md)

## Packing atlas

Click a dimension for its witness. $B$ is the certified density bound,
$D$ the record packing density and $e=B/D-1$. **$B$ and $e$ are rounded
upward** from the checked intervals. All other display decimals are
approximations. Excess is a fraction, so $0.05$ means 5%.

CE03 uses thresholds from [Cohn–Elkies, Table 4](https://arxiv.org/pdf/math/0110009#page=24),
with the refined values from [§7](https://arxiv.org/pdf/math/0110009#page=17)
for 8 and 24. AJ20 uses the largest available truncation $N$ in each
dimension in [Afkhami-Jeddi et al.’s data](https://dspace.mit.edu/handle/1721.1/125646).
The last column is $B/\mathrm{AJ20}-1$ computed before display rounding.

“Same N” means the optimization used the same truncation, so the table
omits that subtraction.

| $d$ | Degree | Record | $D$ | $B$ | $e$ | CE03 | AJ20 | vs. AJ20 |
|---:|---:|:---|---:|---:|---:|---:|---:|---:|
| [2](certificates/d02.json) | 131 | A2 | 0.9068996821 | 0.906899682118 | 8.01075e-75 | 0.906900000 | 0.90689968212 | same N |
| [3](certificates/d03.json) | 127 | D3 | 0.7404804897 | 0.779746760785 | 0.0530281 | 0.779759786 | 0.77974676078 | same N |
| [4](certificates/d04.json) | 255 | D4 | 0.6168502751 | 0.647704965844 | 0.0500198 | 0.647725433 | 0.64770496584 | 6.83e-21 |
| [5](certificates/d05.json) | 255 | D5 | 0.4652576133 | 0.524980021684 | 0.128365 | 0.525011547 | 0.52498002168 | 1.26e-20 |
| [6](certificates/d06.json) | 255 | E6 | 0.3729475456 | 0.417673415869 | 0.119926 | 0.417720904 | 0.41767341587 | 3.16e-20 |
| [7](certificates/d07.json) | 255 | E7 | 0.2952978731 | 0.327455610940 | 0.108900 | 0.327523598 | 0.32745561094 | 8.82e-20 |
| [8](certificates/d08.json) | 255 | E8 | 0.2536695079 | 0.253669507902 | 2.49469e-19 | 0.253669761 | 0.25366950790 | 2.49e-19 |
| [9](certificates/d09.json) | 255 | Lambda9 | 0.1457748758 | 0.194555338892 | 0.334629 | 0.194594100 | 0.19455533889 | 6.83e-19 |
| [10](certificates/d10.json) | 255 | Best P10 | 0.09961578281 | 0.147953478462 | 0.485242 | 0.148001230 | 0.14795347846 | 1.79e-18 |
| [11](certificates/d11.json) | 255 | Cohn (577) | 0.06635302358 | 0.111690765348 | 0.683281 | 0.111747378 | 0.11169076535 | 4.48e-18 |
| [12](certificates/d12.json) | 255 | Coxeter-Todd K12 | 0.04945417662 | 0.0837758308511 | 0.694010 | 0.0838397156 | 0.083775830851 | 1.07e-17 |
| [16](certificates/d16.json) | 255 | BW16 | 0.01470816440 | 0.0251941307214 | 0.712936 | 0.0252696746 | 0.025194130721 | 2.44e-16 |
| [20](certificates/d20.json) | 255 | Chen et al. | 0.004024165063 | 0.00712705360338 | 0.771064 | 0.00718840699 | 0.0071270536034 | 3.53e-15 |
| [24](certificates/d24.json) | 255 | Lambda24 | 0.001929574309 | 0.00192957430941 | 3.63671e-14 | 0.00193093862 | 0.0019295743094 | 3.64e-14 |
| [32](certificates/d32.json) | 255 | Quebbemann Q32 | 1.104074931e-5 | 0.000128843288760 | 10.6698 | 0.000137965930 | 0.00012884328876 | 1.80e-12 |
| [36](certificates/d36.json) | 255 | Kravatskiy | 1.110316197e-6 | 3.21530553316e-5 | 27.9585 | 3.58840225e-5 | 3.2153055331e-5 | 9.43e-12 |

For AJ20, a first scaling dimension $u$ gives $s_0=4\pi u$ and the density
estimate $V_d(u/2)^{d/2}$, where $V_d=\pi^{d/2}/\Gamma(d/2+1)$.
These finite values approximate the optimized bound. The
[paper, §§2.3–3.1](https://arxiv.org/pdf/2006.02560#page=10) discusses
the odd-eigenfunction problem, its relation to the full LP and exceptional
root patterns in dimension 3. No infinite-degree LP limit or optimality of

the finite searches is assumed here. Each witness directly proves both
sign conditions. All 16 final thresholds are smaller than the corresponding
CE03 thresholds above.

### Record and named comparisons

The record column uses Table 1 of [Cohn’s density tables](https://dspace.mit.edu/handle/1721.1/153311),
snapshot dated 29 December 2026. Let $C$ be the **squared** center density
of a reference packing. The exact excess and its interval are obtained from

$$
D=V_d\sqrt C,\qquad e=\sqrt{\frac{(s_0/8)^d}{C\pi^d}}-1.
$$

The [reference file](references.json) gives $C$ as a fraction, source links,
archive hashes, AJ20 gaps and truncations. The verifier recomputes the
$10^{-100}$-wide enclosures for $D$ and $e$ conditional on these inputs.
Six requested names differ from the record comparisons. The other ten
appear in the atlas above. For the ambiguous $P_{36}$ this report uses

[Pless’s P36p](https://neilsloane.com/doc/Me14.pdf#page=17) and includes
[KP36](https://www.math.rwth-aachen.de/homes/Gabriele.Nebe/LATTICES/KP36.html)
separately. See also the [Nebe–Sloane catalogue](https://www.math.rwth-aachen.de/homes/Gabriele.Nebe/LATTICES/index.html).

| $d$ | Named comparison | Density | Excess rounded up |
|---:|:---|---:|---:|
| 10 | Lambda10 | 0.09202111843 | 0.6078210 |
| 11 | Lambda11 | 0.05887824623 | 0.8969785 |
| 12 | Lambda12 | 0.04172696153 | 1.007715 |
| 20 | Lambda20 | 0.003225861424 | 1.209349 |
| 32 | BW32 | 4.303069587e-6 | 28.94219 |
| 36 | P36p | 6.939476231e-8 | 462.3355 |
| 36 | KP36 | 6.161466095e-7 | 51.18410 |

## Finite convergence checks

Each column gives the degree and an upward-rounded excess over, respectively,
$\pi/\sqrt{12}$, $\pi^4/384$ and $\pi^{12}/12!$. The verifier checks strict
decrease of the four rational thresholds in each column. These finite
sequences supply evidence of convergence. They cannot establish an
asymptotic limit or equality at any of these degrees.

| $A_2$ | $E_8$ | Leech |
|:---|:---|:---|
| degree 23 · 2.13999e-8 | degree 23 · 0.000355634 | degree 23 · 0.0413203 |
| degree 55 · 2.81756e-23 | degree 55 · 1.90113e-7 | degree 55 · 0.000206172 |
| degree 95 · 6.20869e-50 | degree 127 · 1.13847e-12 | degree 127 · 1.60523e-8 |
| degree 131 · 8.01075e-75 | degree 255 · 2.49469e-19 | degree 255 · 3.63671e-14 |

[Cohn–Kumar (2009), §§4.1 and 11](https://arxiv.org/pdf/math/0403263)
gave rigorous excess ceilings of $10^{-14}$ for $E_8$ and
$1.65\times10^{-30}$ for the Leech lattice. Here the $E_8$ excess is
smaller than that historical ceiling, and the Leech excess is larger.
The exact packing results for [dimension 8](https://arxiv.org/abs/1603.04246)

and [dimension 24](https://arxiv.org/abs/1603.06518) already give zero excess.

## Why the checks prove bounds

**N0 · Analytic input.** Use the Fourier kernel $e^{-2\pi i x\cdot t}$,
$s=2\pi\|x\|^2$, $a=d/2$ and $L_k=L_k^{(a-1)}$. The Laguerre generating
function times the Gaussian is
$(1-z)^{-a}\exp[-\pi\|x\|^2(1+z)/(1-z)]$.
The Gaussian transform replaces $z$ by $-z$, giving the sign $(-1)^k$.
Thus $P=\sum c_k L_k$ and $Q=\sum(-1)^k c_k L_k$ produce a Schwartz

Fourier pair after multiplication by $e^{-s/2}$. All packing witnesses
satisfy $P(0)=Q(0)=1$. The two exact weighted-square identities prove
$Q\ge0$ on $[0,\infty)$ and $-P\ge0$ on $[s_0,\infty)$.

For $M$ translates of a lattice of covolume $v$ with minimum distance
$r_0=\sqrt{s_0/(2\pi)}$, the sum of $f$ over all ordered differences in
a period, including self, is at most $M f(0)$. Poisson summation and
nonnegative Fourier terms give a lower bound $M^2\widehat f(0)/v$.
Hence $M/v\le1$. Scaling and periodic approximation give the
[Cohn–Elkies bound](https://arxiv.org/pdf/math/0110009#page=6) for all packings,

$$
\Delta(d)\le B=V_d(r_0/2)^d=\frac{(s_0/8)^{d/2}}{\Gamma(d/2+1)}.
$$

For $d=2m$ the JSON stores $(s_0/8)^m/m!$ exactly. For odd $d$ use
$B^2=2^{d+1}(s_0/8)^d/((d!!)^2\pi)$. The verifier brackets $\pi$ by
alternating series for $16\arctan(1/5)-4\arctan(1/239)$ and takes integer
square roots with outward rounding. The upper endpoint is a rational bound.

**N1 · Construction.** For degree $4N-1$, start with rounded AJ20 nodes.
Use high-precision Newton iteration with the masses eliminated in the
linearized equations
$L_k(0)+\sum_i w_i e^{-x_i/2} L_k(x_i)=0$ for $k=1,3,\ldots,4N-1$.
The two columns per node are $L_k(x_i)$ and $L'_k(x_i)-L_k(x_i)/2$.
Divide the second solved coefficient by the first to update the node.

The generator uses 400–560 decimal digits. At every node impose
$Q(x_i)=\eta e^{x_i/2}$ and $Q'(x_i)=0$. For $i>1$ also impose
$P(x_i)=-\eta e^{x_i/2}$ and $P'(x_i)=0$. Together with the two origin
conditions this is a square linear system. In the plane $\eta=10^{-115}$,
elsewhere $10^{-76}$. Round $c_k$ to rationals, correct $c_0,c_1$ exactly,
and take $s_0$ two grid steps above the nearest rounded $x_1$ with step

$10^{-80}$ in the plane and $10^{-34}$ elsewhere.

For $R=Q$ or $-P$ let $h=0$ or $s_0$, respectively. Reserve the small
polynomial $J=10^{-20}\eta\sum_{k=0}^{4N-1}(s/2)^k/k!$. With $z_j$ the
numerical roots of $R-J$ and $b$ its leading coefficient, form

$$
U(t)=\sqrt b\prod_j(t+\sqrt{h-z_j}),\qquad
U(t)U(-t)=(R-J)(h-t^2).
$$

Splitting even and odd powers, translating and rounding suggests rational
$A,B_1$. Compute $r=R-A^2-(s-h)B_1^2$ **exactly**. Every $r_k>0$.
The remaining squares follow from
$r_{2j}s^{2j}+r_{2j+1}s^{2j+1}
=[r_{2j}+hr_{2j+1}+(s-h)r_{2j+1}]\,(s^{j})^2$.
The final proof needs no information about numerical roots, Newton
convergence, solver accuracy or positivity between samples.

## Gaussian energy and verification scope

At **unit number density**, the energy is the mean per point over ordered
pairs, excluding self. For $u=\min(\alpha,1/\alpha)$ the energy witnesses
prove $Q\ge0$ and $T-P\ge0$ on the nonnegative ray, with
$T=1$ or $T=\sum_{j=0}^{159}(s/4)^j/j!\le e^{s/4}$. The direct bound is
$L=Q(0)-P(0)$ for $\alpha=1/2,1$. For $\alpha=2$ the dual minorant
$g_2-2^{-d/2}\widehat f$ gives $(1+L)/2^{d/2}-1$ using the half-scale

witness. The largest relative shortfall to a lattice energy is below
$6.08\times10^{-10}$, in dimension 24 at $\alpha=2$.
[ENERGY.md](ENERGY.md) gives the proof and all nine comparisons.
Three potentials give no general universal-optimality conclusion.

**Law 4.** N0 includes the analytic theorems, optimization ideas, recorded
packings, published numerical data and theta identities. CE03 §7
already used rational arithmetic and Sturm root counts. N1 denotes the
explicit rational SOS artifacts generated here, the energy witnesses,
independent checks and Lean source. No priority claim or new packing
record follows.

[The standalone verifier](verify_cohn_elkies_exact.py) expands
$[s^j]L_k=(-1)^j\binom{k}{j} L_k(0)/(a)_j$ and checks all square
convolutions. It accepted 34 witnesses and rejected 32 planted faults.
[The theta audit](check_theta.py) checked the nine comparison intervals
independently. [All three modes](R4-parity.txt) produced identical stdout
for each checker. [CohnElkiesSOS.lean](CohnElkiesSOS.lean) compiles under

Lean 4.37.1 with only `Init`; `lake build` exits 0 with zero warnings and
`leanchecker --fresh` exits 0. It covers rational polynomial operations,
the algebraic Fourier involution, sign implications in ordered targets
with explicit hypotheses, and three separate cubic kernel goals. The
analytic theorems and high-degree JSON files are outside the Lean module.
