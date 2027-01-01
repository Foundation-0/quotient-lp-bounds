# Future-back unlocks: a Toeplitz LP inside Tao's cyclic chain

Source: T. Tao, *A motivated explanation of the negative solution to the invariant subspace problem*,
[arXiv:2612.21477v1](https://arxiv.org/abs/2612.21477), §15. Study thread:
[Foundation-0/math0#135](https://github.com/Foundation-0/math0/issues/135).

Why it belongs here. The dimension cost of one step of Tao's cyclic nilpotent extension reduces, after the
operator vocabulary is stripped away, to a trigonometric moment LP with an exact Toeplitz dual: the same kind of
primal/dual pair with a zero gap that this repository certifies for quotient graphs and Delsarte bounds. This file
records what that reduction gives, where the LP stops being the right model, and what to build next. It is a
ledger, not a certificate: the exact checks were run with a standalone rational-arithmetic verifier (no floating
point in any exact step, three isolated replays bit-identical) that is not yet in this repository. **Exact** means
a rational polynomial identity, an exact rational comparison or a complete proof; **sampled** means numerics;
**open** means unsettled.

## 0. The problem in bare form

Fix $d\ge2$ and $0<\varepsilon$, and write $r=\varepsilon^{-2}$, $t=\varepsilon^2$, $M=\lfloor(d-1)/2\rfloor$. One step needs middle
multipliers $u_1,\dots,u_n$ with $|u_j|\le\varepsilon$ and

$$(1-z^2)\prod_{j=1}^n(1-u_jz)\equiv1\pmod{z^d},$$

that is, Newton power sums $p_k(u)=-2$ for even $k$ and $0$ for odd $k$, $1\le k\le d-1$. The extension dimension is
$D=n+2$, and $D^*_{\mathrm{int}}(d,\varepsilon)$ is its integer minimum. In the plane this is exterior multipole screening:
$n$ unit charges in the $\varepsilon$-disc cancel the moments of the anchor pair $\pm1$ up to order $d-1$. Over any
ordered field the case $k=2$ is impossible ($\sum u_j^2=-2$), which is why real scalars fail once $d\ge3$.

Sweeping charges to the boundary circle and symmetrising gives the continuous relaxation

$$W^*(M,\varepsilon)=\inf\Big\{\nu(S^1):\nu\ge0,\ \int\cos(m\phi)\,d\nu=-2r^m,\ 1\le m\le M\Big\}
=\lambda_{\max}(A_{M,r}),\qquad A_{M,r}=2(K_{M,r}-I),$$

where $(K_{M,r})_{ij}=r^{|i-j|}$ is the Kac–Murdock–Szegő kernel and the dual is the Fejér–Riesz cone
$1-\sum_mc_mt^m\cos(m\phi)\ge0$.

## 1. All-$M$ KMS quadrinomial and Blaschke weights (exact)

$K_{M,r}^{-1}$ is tridiagonal, so the Perron equation is a constant-coefficient recurrence and the whole
$(M+1)\times(M+1)$ SDP closes in one variable. Let $u\in(0,t)$ solve $t=u(1+u^M)/(1+u^{M+2})$ and $x=(u+u^{-1})/2$. Then

$$W^*(M,\varepsilon)=2\big(U_M(x)-1\big),\qquad v_k=u^k+u^{M-k},$$

with $U_M$ the Chebyshev polynomial of the second kind and $v$ the Perron vector. Both the dual and the primal
live in one four-term polynomial,

$$P_{M,t}(z)=t\,z^{M+2}-z^{M+1}-z+t=0:$$

its real reciprocal pair $\{u,u^{-1}\}$ gives $W^*$ and $v$, and its $M$ unit-circle roots, solutions of the
Blaschke equation $z^{M+1}(1-tz)/(z-t)=-1$, are the optimal charge positions. The weights have the closed form

$$w_j=\big(W^*+2\big)\frac tu\frac{|z_j-u|^2}{|z_j-t|^2}\frac1{M+1-P_t(\phi_j)},\qquad P_t(\phi)=\frac{1-t^2}{|e^{i\phi}-t|^2},$$

where $M+1-P_t(\phi_j)>0$ is the Blaschke phase velocity. Checked as exact polynomial identities over $\mathbb{Q}$ for
$M=1,\dots,6$ (eigen-equation, degree $1+\lfloor M/2\rfloor$, the weight formula modulo $V(z)$), with an independent
40-digit spot check of the weights.

Further consequences:

- **Leading constant $C_M=\lim\varepsilon^{2M}W^*=2$ for every $M$**, because averaging a dual certificate over $\mathbb{Z}_M$
  leaves $1+a_M\cos(M\phi)\ge0$, hence $|a_M|\le1$. The extremal is $1+\cos(M\phi)$, zeros at $z^M=-1$.
- At $M=2$, $W^*=r^2+\sqrt{r^4+8r^2}$; rational $u$ give rational pairs, e.g. $r=49/36$, $W^*=49/8$.
- **Discrete optimum at $M=2$.** For even integer $r\ge4$ the integer optimum is $D^*=2+2(r^2+2)$; at $\varepsilon=1/10$ this
  is $20{,}006$, against a continuous value $2+20{,}003.9992$.

## 2. Pure-$\mathbb{Q}$ companion-block shielding (exact)

The scalar construction factors $Q(z)=\prod(1-u_jz)$ because it puts $1\times1$ blocks $u_jT$ on the diagonal. Nothing
else needs roots. Put any factorisation $Q=\prod_bg_b$ over $\mathbb{Q}$ into scaled Frobenius companion blocks
$C_\varepsilon(g_b;T)\in\mathrm{Mat}_k(\mathbb{Q}[T]/(T^d))$ with subdiagonal $\varepsilon$ and last column
$-a_j\varepsilon^{-(j-1)}T^j$, coupled only through the subdiagonal. Then $\det(\lambda I-Y)\equiv\lambda^D\pmod{T^d}$, so
$Y^D=0$ by Cayley–Hamilton over a commutative ring; the subdiagonal is non-zero on every row, so the Krylov family
has full rank $dD$; and every entry is rational. No $\mathbb{Q}[i]$, no fundamental theorem of algebra, no square roots,
and over a real Hilbert space $D_{\mathbb{R}}=D_{\mathbb{C}}$.

| $(d,\varepsilon)$ | Construction | $D$ | Norm budget |
|---|---|---:|---|
| $(6,1/2)$ | nine quartic blocks $1-2x_k\varepsilon^2z^2+\varepsilon^4z^4$, $x=(-\tfrac1{18},-\tfrac7{18},-\tfrac29\times7)$ | **38** | roots on $\lvert u\rvert=\varepsilon$; integer optimum under the root-disc constraint |
| $(6,1/2)$ | nine copies of $1+\tfrac19z^2+\tfrac5{81}z^4$, no root finding | 38 | entries at most $40/81$ |
| $(6,1/2)$ | ten copies of $1+\tfrac1{10}z^2+\tfrac{11}{200}z^4$ | **42** | strict $\lVert Y_{\mathrm{mid}}\rVert_{\mathrm{op}}<2\varepsilon=1$ (column $\ell^2$ squared $146/625<1/4$) |
| $(4,1/2)$ | naive real skew block with $\varepsilon$ inside | — | control: $Y^{10}\ne0$, as it must |

For comparison, Gaussian-rational four-orbits give $D=170$ at $(6,1/2)$ and the padded benchmark
$d(d-1)q^d+2d+1$ gives $1{,}933$. At $M=2$ the quartic-block system has rational solutions for every even $r\ge4$ by a
four-square argument (argued; machine-checked at $r=4$).

## 3. Non-normal companions go below $W^*$ for $M\ge4$ (exact at the listed points)

$W^*$ bounds the scalar model, where every multiplier satisfies $|u_j|\le\varepsilon$. As I read it, the norm
estimate in §15 only uses $\lVert Y_{\mathrm{mid}}\rVert_{\mathrm{op}}\le2\varepsilon$ for $\lVert T\rVert\le1$, and a companion block
meets that whenever its scaled last column has $\sum_k(a_kr^k)^2\le1$, even with roots slightly outside the disc. Take
$\mu$ copies of the unfactored $2M\times2M$ companion of $g_\mu=\mathrm{Tay}_{\le2M}\big((1-z^2)^{-1/\mu}\big)$. Then

$$W^{\mathrm{strict}}_{\mathrm{comp}}=2r^M+\Big(\frac M{M-1}\Big)^2r^{M-2}+O(r^{M-3})\quad\text{against}\quad W^*=2r^M+2r^{M-2}+O(r^{M-3}),$$

and $(M/(M-1))^2<2$ iff $M\ge4$.

| $M$ | $q=\varepsilon^{-1}$ | $W^*$ | $W^{\mathrm{strict}}_{\mathrm{comp}}$ | Difference |
|---:|---:|---:|---:|---:|
| 3 | 10 | 2,000,204.0196 | 2,000,238 | companion worse by 33.98 |
| 4 | 4 | 131,591.9919 | 131,552 ($\lVert Y_{\mathrm{mid}}\rVert_{\mathrm{op}}=0.499696$) | 39.99 |
| 4 | 10 | 200,020,007.9998 | 200,017,800 | 2,208.00 |
| 5 | 10 | 20,002,000,208.0196 | 20,001,562,740 | 437,468.02 |
| 6 | 10 | 2,000,200,020,011.9998 | 2,000,144,017,356 | 56,002,656.00 |

Scope. This does not contradict the LP; it leaves the LP's model. The improvement is in the subleading term only
and the leading constant $2$ is untouched. The whole section rests on the reading of §15 above, which should be
checked by someone other than me before anything is built on it.

## 4. Discrete walls (exact)

- **$M=1$ parity collapse.** A Bauer extreme-point argument on $\sum y_j^2$ over $[-1,1]^n\cap\{\sum y_j=0\}$ gives
  $D^*_{\mathrm{int}}(3,\varepsilon)=D^*_{\mathrm{int}}(4,\varepsilon)=2+2\lceil\varepsilon^{-2}\rceil$ for every $\varepsilon>0$.
- **Schur–Cohn odd wall, every $M$.** At $\varepsilon=1$, $n=2M$ suffices. For every $\varepsilon<1$, $n=2M+1$ never does:
  $Q=1+z^2+\dots+z^{2M}-\gamma z^{2M+1}$ would have all roots outside the closed unit disc with $|\gamma|<1$; one
  Schur–Cohn step $Q+\gamma Q^*$ keeps them there by Rouché, yet has degree $2M$, leading coefficient $1$ and constant
  term $1-|\gamma|^2<1$. Hence $D^*_{\mathrm{int}}(2M+1,\varepsilon)\ge2M+4$, a jump of two just below $\varepsilon=1$
  (coefficients checked for $M=1,\dots,6$).
- **$M=2$, $n=6$.** $r_{\max}=2/\sqrt3$ at $c_6=3/8$, against $W^*(2,2/\sqrt3)=\tfrac43(1+\sqrt7)\approx4.861$.

## 5. Next strikes

| Target | Question | Kill gate and null control |
|---|---|---|
| KMS verifier | Port §1 under `studies/`: the quadrinomial, Chebyshev degree and Blaschke-weight identities for $M=1,\dots,12$ | Exact identity modulo $V(z)$ for every $M$; three isolated replays bit-identical |
| Breaking $C_M=2$ | **Answered in §6: yes, the sharp constant is $2/4^M$.** Can a non-normal Hessenberg, tridiagonal or comrade realisation reach $D/r^M\to c<2$ under the same operator-norm budget, or is $2$ a wall for every block shape? | A realisation with $c<2$; restricted to $1\times1$ blocks it must reproduce $W^*$ exactly |
| Norm-budget LP/SOCP | Minimise $D$ subject to $\sum_k\lvert a_k\rvert^2r^k\le1$ per block | Must beat $W^*$ for $M\ge4$ and must not beat it with $1\times1$ blocks |
| Odd-dimension sharpness | $n=3$ is settled ($2M+4=6$ is attained). Is $2M+4$ attained just below $\varepsilon=1$ for $n=5,7$, and does $D^*_{\mathrm{int}}(2M+1,\varepsilon)=D^*_{\mathrm{int}}(2M+2,\varepsilon)$ hold for $M\ge2$? (For $n=7$, $d=5$, global numerics return to $c_5=c_7=0$, $c_6=3/8$; sampled.) | A configuration on either side of the wall |
| Lean 4, pure `Init` | `PureQCompanionShielding.lean` (Cayley–Hamilton $Y^D=0$, rank $dD$, $D=38$ and $D=42$), `BauerVertexM1.lean`, `SchurCohnOddWall.lean`; names provisional | No `sorry`; axioms within `propext` and `Quot.sound`; the skew-block control must fail |

## 6. Beyond companion blocks (exact, verifiers in math0#135)

The [beyond-companion study](https://github.com/Foundation-0/math0/tree/ec2f363fc18001c99240999467dda27345257672/studies/tao-isp-fejer-riesz-companion/beyond-companion)
and its [independent cross-check](https://github.com/Foundation-0/math0/blob/ec2f363fc18001c99240999467dda27345257672/studies/tao-isp-fejer-riesz-companion/beyond-companion/CROSSCHECK_AND_D9.md)
now sit in math0#135 with two standalone rational verifiers. Three isolated replays of each are bit-identical, at
certificates `75c4f8ff…` and `3c2d6753…`. They settle the first strike in §5 and move the discrete walls of §4 to
$d=9$.

- **$C_M=2$ is not a wall.** In the strict benchmark $\lVert Y-A_0\rVert<2\varepsilon$, required uniformly over nilpotent
  contractions, the ring trace of $F^{2M}$ gives $n>2(2\varepsilon)^{-2M}=(2/4^M)\,r^M$. Balanced packets with arbitrary
  nonzero links meet it, so $\lim_{\varepsilon\to0}(D_{\min}-2)/r^M=2/4^M$. With every link pinned at $\varepsilon$, an overlapping
  two-band construction works for any $c>2/(3M)$, which still beats 2. The constant 2 belongs to the scalar disc and
  hence to this LP, not to the operator problem. The §3 column test is sufficient but not necessary; it rejects every
  balanced packet count on the grid.
- **Tao's strong pair, read exactly.** Definition 14.3 needs a gap of two in the Krylov chain, $R_+-L\ge2$. Tao's
  example after the definition puts it as $i<j-1$. The study had three in one sentence. With exact anchors
  $R_+-L=d(D-2d+2)-1\equiv-1\pmod d$, so for $d\ge4$ the minimum is $2d-1$ either way, and at $d=6,\ \varepsilon=1/2$ the
  ladder is 8 for the algebraic core, 11 for the strong pair, 13 for the whole-row test of §15 and 38 for the scalar disc.
- **Odd $d$ at $\varepsilon=1/2$.** $D^*_{\mathrm{int}}(3,5,7)=10,38,146$ on the closed disc and $12,38,146$ just below it.
- **$d=9$, new.** $554\le D^*_{\mathrm{int}}(9,1/2)\le558$. The lower end is this repository's dual in disguise. For real
  $c$, the harmonic extension of $|\sum c_as^a|^2$ is nonnegative on the disc, so the Toeplitz bound $n\ge W^*(4,1/2)=551.7978\ldots$
  holds for every complex configuration, symmetric or not, and symmetrisation loses nothing. An integer Rayleigh vector and a
  Collatz–Wielandt cap bracket it exactly. The upper end is a 278-node witness in $w=z^2$, made of 74 and 63 conjugate pairs on the
  circle and four interior nodes placed by Newton's identities, with Schur–Cohn exact. 554 through 557 are **open**.
- **Growth at fixed radius.** At $0<t=\varepsilon^2<1$ write $a_i=t^i$, $b_i=t^{M-i}$, $K_{ij}=t^{|i-j|}$ and $C_{ij}=r^{|i-j|}$ off the diagonal with $C_{ii}=0$. The exact identity $t^MC=ab^t+ba^t-t^M(K+I)$ leaves a rank-two term whose positive eigenvalue is $\sum_{i=0}^M t^{2i}+(M+1)t^M$. The Poisson kernel bounds the last term in norm by $2t^M/(1-t)$. Therefore **$\varepsilon^{2M}W^*\to2/(1-\varepsilon^4)$**. At half radius the ratio starts at 2, peaks at $M=2$ and decreases strictly to $32/15$. At $2/3$ the peak moves to $M=3$. The [proof](https://github.com/Foundation-0/math0/blob/e0f3d6e239562ca2340baf8896d6c123b906e033/studies/tao-isp-fejer-riesz-companion/DISK_LIMIT.md) includes bounds for every order and the [certificate](https://github.com/Foundation-0/math0/blob/e0f3d6e239562ca2340baf8896d6c123b906e033/studies/tao-isp-fejer-riesz-companion/DISK_LIMIT_CERT.json) gives 60 rational brackets through $M=20$ at $1/3,1/2,2/3$.
- **The open half disc at $d=9$.** Keep the same 74 and 63 pairs and recompute the residual quartic at $r=40001/10000$. All four Schur inequalities remain strict. Hence $554\le D^*_{\rm int}\le558$ holds even with $|u|<1/2$. A search allowing 276 or 277 squared nodes did not improve the upper bound. The continuous limit leaves the integer gap open.

| Next | Question | Kill gate and null control |
|---|---|---|
| $d=9$ integer cover | Exclude 552–555 middle slots by a sign cover in the style of the six-group $d=7$ certificate, or find a witness | Zero padding makes feasibility upward closed, so excluding 555 suffices; the cover must reproduce the 143 exclusion at $d=7$ |
| Lean, chain gap | Formalise $R_+-L=d(D-2d+2)-1$ under exact anchors and Definition 14.3 as a flag separation | The gap-three reading must fail on the right shift exactly at $j=i+2$ |
