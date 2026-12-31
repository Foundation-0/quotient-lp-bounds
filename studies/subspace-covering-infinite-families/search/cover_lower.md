# Unrestricted covering codes · exact duals

## Three improved floors

Let \(C\) be any radius-\(r\) covering code of size \(M\) in a \(q\)-ary Hamming space of length \(n\). Set \(N=q^n,\ T=N/M\), and let \(y_j\) be the number of ordered pairs of centers at distance \(j\), divided by \(M\). In particular \(y_0=1\). The argument allows nonlinear codes.

| \(q,n,r\) | Special row in coordinates \(1,y_1,\ldots,T\), with zero tails suppressed | Upper bound on \(T\) | \(\lceil N/T_{\max}\rceil\) |
|---|---|---|---:|
| 2,27,2 | \(35159300892-14285993(y_1+y_2)-1415921(y_3+y_4)+87765(y_5+y_6)-99999993T\ge0\) | \(105754368200/300004389\) | 380750 |
| 4,8,1 | \(8438+42y_1+26y_2+6y_3-374T\ge0\) | \(6443/269\) | 2737 |
| 4,10,1 | \(297667-382y_1-640y_2+21y_3-9997T\ge0\) | \(254920957/8516227\) | 35031 |

The special rows have ID \(-4\). Each is combined with the nonnegative rows described below. The three respective duals use 25, 8 and 11 terms. All indices, weights, local cuts and exact quotients are in [dual.json](../certificates/covering/dual.json). The three files named `lean*.json` give integer row vectors and positive integer multipliers after clearing denominators.

## Root counts

For binary codes extend every center to even parity in \(m=n+1\) coordinates. Extend each test vector, called a root, to parity \(r\bmod 2\). This is a bijection onto that parity class. An original distance \(r\) stays \(r\), and a smaller distance increases by at most one, so coverage persists. The extended center distance associated with original distance \(j\) is \(d=j+(j\bmod 2)\). For other alphabets work directly in length \(m=n\), with \(d=j\).

At a root the support of a center is the set of coordinates on which it differs from the root. Count centers with support size below \(r\), equal to \(r\), or equal to \(s\) by \(h,k,a\), respectively. Here \(s=r+2\) for binary codes and \(s=r+1\) otherwise. There are \(k\) size-\(r\) supports counted with multiplicity. Let \(w\) be the size of their union, \(v=m-w\), and call the remaining \(v\) coordinates free. Suppose \(h=0\), so \(k\ge1\).

* In binary, flipping two free positions forces a size-\(s\) support containing both. Each free position needs at least \(\lceil\max(0,v-1)/(r+1)\rceil\) such supports.
* Over other alphabets change one free position to any of its \(q-1\) other symbols. A covering center must have size \(r+1\) and match that changed symbol. This needs at least \(q-1\) incidences per free position.

Write \(p\) for \(v\) times this minimum. Thus \(sa\ge p\) and at most \(sa-p\) incidences of size-\(s\) supports lie outside the free set. Each occupied coordinate belongs to at most \(b_*=\min(k,rk-w+1)\) size-\(r\) supports, since all \(w-1\) other occupied coordinates require at least one incidence. For the number \(Y\) of disjoint ordered support pairs of sizes \(r,s\), we get
\[
Y\ge\max(0,ka-b_*(sa-p)).
\]
Write \(J\) for the number of disjoint ordered pairs of distinct size-\(r\) supports. The normalized sums of \(Y,J\) over all roots are \(\binom{r+s}{r}\sum_{j:d=r+s} y_j\) and \(\binom{2r}{r}\sum_{j:d=2r} y_j\). Indeed, the differing positions of the centers must partition into the two supports, and each such partition determines the root.

## The refined rows

In all three improved cases \(h\) is the indicator of a center. Let \(L=\binom mr(q-1)^r\). We use
\[
P=(1-h)(Bk+Ca-A)+DY+EJ+Fka-Gk(k-1)+G(L-1)hk+H U.
\]
For \(h=1\) this is nonnegative since \(k\le L\). For \(h=0\) the following choices make it nonnegative by the checks below.

| \(q,n\) | \(A\) | \(B\) | \(C\) | \(D\) | \(E\) | \(F\) | \(G\) | \(H\) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 2,27 | 99999993 | 14285993 | 1447127 | 5851 | 5201 | 0 | 0 | 348455 |
| 4,8 | 374 | 0 | 32 | 0 | 25 | 2 | 0 | 0 |
| 4,10 | 9997 | 1219 | 620 | 0 | 0 | 7 | 24 | 0 |

### Binary tight configurations

Define \(U=4\) for a noncenter with \((k,w,a)=(2,4,48)\) and zero otherwise. The crucial global bound is
\[
\sum_x U(x)\le84M.
\]
Indeed, such a root has \(v=24,\ p=192=4a\), so every size-four support is wholly free. Flipping any one of its four occupied positions produces an odd root with exactly one center at distance one and one at distance three. The first comes from the two-set containing that position, the second from the other two-set. Conversely, an odd root of this type has only three even neighbors with \(h+k\ge2\). The center at distance one covers all neighbors, and the one at distance three covers only the three neighbors obtained by flipping its support positions. No farther center can cover a neighbor. There are at most \(28M\) odd roots of this type, by counting incidences with their distance-one centers. Consequently at most \(21M\) even roots can be tight.

The local check uses \(14B\ge A\) for \(k\ge14\). For \(1\le k<14\) it enumerates \(2\le w\le2k\), uses the lower bound on \(Y\) and takes \(J\ge k(k-1)\) if \(w=2k\), zero otherwise. Starting at \(a=\lceil p/4\rceil\), check through \(a=p\), extending through \(\lceil b_*p/(4b_*-k)\rceil\) if \(4b_*>k\) and this is larger. Beyond that endpoint the bound on \(Y\) cannot decrease and \(U=0\). Summing \(P\) and substituting \(84M\) for the upper bound on the \(U\) sum gives the first row.

### Quaternary symbol counts

Here \(U=0,\ L=3n\). For each occupied position \(i\) let \(t_i\in\{1,2,3\}\) count its one-symbol changes that are centers. The number of intersecting ordered pairs is \(\sum_i t_i(t_i-1)\), at most both \(2k\) and \(3(k-w)\). Hence
\[
J\ge \max(0,k(k-3),k(k-1)-3(k-w)).
\]
Check every \(1\le k\le 3n,\ \lceil k/3\rceil\le w\le\min(k,n)\) using this estimate and \(a\ge\lceil3(n-w)/2\rceil\). The coefficient of \(a\) is nonnegative. At length ten one may also check directly that
\[
1219k+(620+7k)\left\lceil3\max(0,10-k)/2\right\rceil-24k(k-1)\ge9997.
\]

## Other support cuts in the sweep

### ID \(-2\)

The coefficients are \((b,\alpha,\beta,\eta,\xi,\delta,\rho,\gamma_1,\ldots,\gamma_5)\), dropping all five \(\gamma\)'s outside binary codes. Let \(I\) be the sum of intersection sizes over ordered pairs of distinct size-\(r\) centers. Put \(e=1\) when \(h\) can count only size-zero supports, \(e=0\) otherwise. We certify
\[
b(h-1)+(1-eh)(\alpha k+\beta a)+\eta Y+\xi I+
 \delta k(k-1)+\rho ka+\sum_\ell\gamma_\ell U_\ell\ge0.
\]
All coefficients are nonnegative. For \(h>0\) this is immediate. The verifier checks the increasing tail \(\alpha k+\delta k(k-1)\ge b\) from \(k=\lceil m/r\rceil\). For smaller positive \(k\), disjoint size-\(r\) supports have \(v=m-rk,\ b_*=1\). Otherwise take the lower estimates \(v\ge m-rk+1,\ I\ge2\), and use \(k\) as an upper bound on \(b_*\). This gives two simple checks for each \(k\).

For the extra binary terms take a root with \(h=0\) and disjoint size-\(r\) supports. Each of its \(rk\) occupied coordinates \(i\) leads, on flipping, to a root of opposite parity with exactly one support of size \(r-1\), none shorter, and \(V=k-1+a_i\) supports of size \(r+1\), where \(a_i\) counts size-\(s\) supports through \(i\). Thus if \(k\le\ell+1\), at most \(\lfloor(sa-p)/(\ell+2-k)\rfloor\) of those coordinates have \(V>\ell\). Set
\[
U_\ell=(k-1)\max\left(0,rk-\left\lfloor\frac{sa-p}{\ell+2-k}\right\rfloor\right)
\]
under these hypotheses and zero otherwise. Each such opposite root with \(V\le\ell\) sees total excess \(h+k-1\) across its \(m\) neighbors equal to \((r+1)V\), since the unique short support covers every neighbor and the size-\((r+1)\) supports each cover \(r+1\). There are at most \(\binom m{r-1}M\) such roots. Consequently \(\sum U_\ell\le(r+1)\ell\binom m{r-1}M\). Use this upper bound in the summed inequality. The verifier checks every \(a\) from \(\lceil p/s\rceil\) through \(p+rk(1+\#\gamma)\). Beyond that endpoint all \(U_\ell\) vanish and the two lower estimates for \(Y\) are zero or nondecreasing.

### ID \(-3\)

For binary \(r=2\), an odd root has \(u\) centers at distance one and \(v'\) at distance three. If \(u=0\), all coordinates must occur in the triples to cover the even neighbors, so \(3v'\ge m\). The verifier checks the supplied quadratic in \(1,u,v',u(u-1),uv',v'(v'-1)\) for \(0\le u\le m,\ 0\le v'\le\binom m3\) with that restriction. For fixed \(u\), check the endpoints and, if convex, the two integers surrounding the vertex.

## From local polynomials to global rows

Linear terms count shell volumes per center. Products count roots relative to ordered pairs of centers. For center distance \(d\) use
\[
(1+(q-1)XY Z)^{m-d}(X+Y+(q-2)XY Z)^d.
\]
The \(X^iY^j\) coefficient at \(Z=1\) counts roots of the given two distances. Its derivative in \(Z\) counts support intersections with multiplicity. This follows by choosing each root coordinate independently. In the binary case the first distance already enforces root parity. Remove the \(d=0\) contribution when counting distinct centers. The verifier uses this coordinate recurrence, independently of the generator's Hamming shell recurrence.

## Radial inequalities and exact cancellation

Write \(A_i(x)\) for the number of centers at distance \(i\) from the original length-\(n\) root, \(v_i=\binom ni(q-1)^i\), and \(e_i\) for the distance-\(i\) shell indicator. Convolution is on \((\mathbb Z/q\mathbb Z)^n\). A local slack \(L\cdot A(x)-b\) is nonnegative at every \(x\). IDs 0 to 3 are \(1,A_0,1-A_0,\sum_{i\le r}A_i-1\). Each additional cut is one of the following.

* A pair cut with coefficients \(s',u',b\) gives \(bh+s'k+u'a\ge b\) for binary roots by the incidence estimate above, taking \(v=\max(0,m-rk)\).
* For a shell cut of divisor \(d'\) take the indicated nonnegative sum of translates over shells, replacing \(L,b\) by \(L*e_j,bv_j\) for shell \(j\). Divide through by \(d'\), round each coefficient upwards, then round the right side upwards. The counts are nonnegative integers. In particular this includes van Wee type excess inequalities obtained from the first two shells.

For a dual term with IDs \(i,j\ge0\) and distance \(l\), multiply the two slacks \(L\cdot A(x)-b,H\cdot A(z)-c\) and sum over ordered roots at distance \(l\). On dividing by \(M\) and expanding, the result is
\[
(L*H*e_l)\cdot y-v_l(bH\cdot v+cL\cdot v)+v_lbcT\ge0.
\]
ID \(-1\) uses \(\sum_j y_j K_l(j)\ge0\), with \(K_l(j)=[z^l] (1-z)^j(1+(q-1)z)^{n-j}\). This is the normalized sum of squares of absolute character sums over characters of weight \(l\). Summing over each nontrivial coordinate character gives \(q-1\) on equal symbols and \(-1\) on unequal ones. This also diagonalizes radial convolution. The inverse transform is the same transform divided by \(N\), since applying the character transform twice multiplies by \(N\) and reflects coordinates, preserving weight.

The verifier checks all positive rational weights with common denominators cleared. Every weighted row sum must equal exactly \((t,0,\ldots,0,-1)\) before clearing denominators. It follows that \(T\le t\) and \(M\ge\lceil N/t\rceil\). Each weight in every dual is separately perturbed in the negative suite. The exact verification needs only the Python standard library. The search uses SciPy HiGHS for candidate supports and rational elimination or exact residual repair to obtain certificates. No numerical optimality assumption enters any floor.

The slack-product and pair-cut baseline follows the read-only notes and the pair-covering discussion in [Struik, §2.7](https://pure.tue.nl/ws/files/2274131/425174.pdf). For the stronger published SDP comparison see [Gijswijt and Polak, Tables 5, 7, 8](https://arxiv.org/pdf/2504.01932). The SDP values serve only as comparators.

Regenerate the lower sweep from the project root with CPU-only discovery. The three compact signed-moment cuts are supplied as fixed integer coefficients in the generator. Their proofs do not depend on rerunning discovery. The output CSV and full dual JSON can be verified with the checked-in integer extracts.

```sh
export CUDA_VISIBLE_DEVICES="" OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
uv run --isolated --python 3.13 --with numpy==2.6.0 --with scipy==1.18.1 python3 -B search/cover_lower.py
python3 -I -B verify_cover.py
```
