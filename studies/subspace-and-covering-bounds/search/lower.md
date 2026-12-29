# Exact lower certificates for unrestricted covering codes

For a cover of size \(M\) let \(N=q^n\), \(T=N/M\), and \(v_i=\binom ni(q-1)^i\). Write \(A_i(x)\) for the number of codewords at distance \(i\) from \(x\), and \(y_i=M^{-1}\sum_{x\in C}A_i(x)\). In particular \(y_0=1\). No linearity assumption is used.

## Local inequalities

A row \((L,b)\) says \(L\cdot A(x)\ge b\) everywhere. Its slack is the difference of these two sides. The first four slacks have IDs 0 through 3 and equal \(1,A_0(x),1-A_0(x),\sum_{i\le R}A_i(x)-1\). The last is the local covering excess. Further IDs follow in the order of the JSON array `cuts`.

For radial functions, \(*\) denotes convolution on \((\mathbb Z/q\mathbb Z)^n\) and \(e_j\) is the indicator of the weight-\(j\) shell. Summing a row over the distance-\(j\) shell about each point gives \((L*e_j,bv_j)\). For a cut `[d, [[w,id,j],...]]`, form the indicated positive integer combination of shell sums and divide both sides by \(d\). Round each coefficient upwards. This preserves the inequality because the counts are nonnegative. Round the right side upwards as well because the new left side is integral. For example, in the binary case applying this to the excess on shells 0 and 1 with divisor \(R+1\) gives the van Wee type inequality
\[
\left\lceil\frac{n+1}{R+1}\right\rceil\sum_{i<R}A_i(x)+A_R(x)+A_{R+1}(x)
\ \ge\ \left\lceil\frac{n+1}{R+1}\right\rceil.
\]

### Binary pair cuts

For `["pair",s,u,b]` the inequality is
\[
 b\sum_{i<R-1}A_i+s(A_{R-1}+A_R)+u(A_{R+1}+A_{R+2})\ge b.
\]
This is a Zhang type pair-covering argument. Extend each codeword by one bit to even parity. Extend each test vector to parity \(R\bmod 2\). The resulting test vectors are all vectors of that parity in length \(m=n+1\). Every such vector is covered within distance \(R\) since an original distance \(R\) remains unchanged and smaller distances increase by at most one. At the test vector, a support means the set of coordinates on which a particular extended codeword differs from it.

A support shorter than \(R\) contributes to the first sum and proves the claim immediately. Otherwise there are \(k=A_{R-1}+A_R\ge1\) supports of size \(R\). Choose \(v=\max(0,m-Rk)\) coordinates outside their union. Flipping any pair of these coordinates leaves the test parity unchanged and moves away from every size-\(R\) support. A cover of the flipped vector must therefore correspond to an original support of size \(R+2\) containing both coordinates. Each chosen coordinate must occur in at least \(\lceil\max(0,v-1)/(R+1)\rceil\) such supports. Counting incidences gives
\[
 A_{R+1}+A_{R+2}\ge F(k)=
 \left\lceil\frac{v\lceil\max(0,v-1)/(R+1)\rceil}{R+2}\right\rceil.
\]
The verifier checks \(sk+uF(k)\ge b\) for \(1\le k\le\lceil m/R\rceil\). Beyond that range \(F=0\) and \(s>0\).

## Dual rows

Every `[weight,i,j,l]` with nonnegative IDs denotes the sum of products of two slacks over all ordered pairs of test vectors at distance \(l\), divided by \(M\). For rows \((L,b),(H,c)\) this is
\[
 (L*H*e_l)\cdot y-v_l\left(b H\cdot v+c L\cdot v\right)+v_lbcT\ge0.
\]
This follows by expanding the product. For each ordered pair of codewords at distance \(d\), the quadratic term sums to the convolution evaluated at weight \(d\). The linear terms use \(\sum_x A_i(x)=Mv_i\).

IDs \((-1,-1)\) give the Krawtchouk inequality
\[
 \sum_i y_i K_l(i)\ge0,\qquad
 K_l(i)=[z^l](1+(q-1)z)^{n-i}(1-z)^i .
\]
The left side is the sum, over characters of weight \(l\), of the squared absolute value of their sums on the code, divided by \(M\). Indeed, summing the characters coordinatewise gives the displayed generating function. The generator uses the tridiagonal sphere recurrence for convolution. The independent verifier diagonalizes the radial operators with Krawtchouk polynomials.

## The extra inequality for \(K_2(27,2)\)

The one row with IDs \((-2,-2)\) and \(l=0\) uses disjoint supports. In the binary parity extension to length 28 take each even test vector \(x\) in turn. Let \(h,k,a\) count supports of sizes 0, 2, 4 respectively and let \(Y\) count the ordered pairs \((P,Q)\) of supports at \(x\) with \(|P|=2, |Q|=4\) and \(P\cap Q=\varnothing\). We claim
\[
 (1-h)(2623k+242a-16958)+Y\ \ge\ 0. \tag{1}
\]

If \(h=1\), this is immediate. Otherwise \(k\ge1\), and \(k\ge7\) alone suffices. For \(1\le k\le6\), choose \(v=28-2k\) free coordinates outside the union of the two-element supports. As in the pair argument above, at least \(p=v\lceil(v-1)/3\rceil\) incidences of the four-element supports are on the free coordinates. Thus \(a\ge\lceil p/4\rceil\). If \(z\) four-element supports are wholly free then \(p\le 4z+3(a-z)\), so \(z\ge\max(0,p-3a)\). Each of those \(z\) supports is disjoint from all \(k\) two-element supports, giving \(Y\ge k\max(0,p-3a)\).

The function \(2623k+242a+k\max(0,p-3a)\) increases in \(a\) since \(242>3k\). Evaluating at \(a_0=\lceil p/4\rceil\) proves (1).

| \(k\) | \(v\) | \(p\) | \(a_0\) | Lower bound on \(2623k+242a+Y\) |
|---:|---:|---:|---:|---:|
|1|26|234|59|16958|
|2|24|192|48|16958|
|3|22|154|39|17418|
|4|20|140|35|19102|
|5|18|108|27|19784|
|6|16|80|20|20698|

Sum (1) over the \(2^{27}\) even roots and divide by \(M\). The normalized sums of \(h,k,a\) are \(1,\binom{28}{2},\binom{28}{4}\). A root with \(h=1\) is a codeword, so the normalized sums of \(hk,ha\) are the distance-2 and distance-4 frequencies of the extended code. Original distances \(d-1,d\) both extend to \(d\) for each even \(d>0\). A disjoint pair contributing to \(Y\) requires distance 6 between the ordered codewords. Conversely, at distance 6 each choice of two of their six differing coordinates determines one such root by flipping those two positions of the first codeword. The normalized sum of \(Y\) is therefore \(15(y_5+y_6)\). With \(2623\binom{28}2+242\binom{28}4+16958=5963402\), the resulting valid row is
\[
 5963402-2623(y_1+y_2)-242(y_3+y_4)+15(y_5+y_6)-16958T\ge0.
\]

## Exact combination and reproduction

In each entry of [the certificate](../certificates/cover_lower.json), the weighted sum after substituting \(y_0=1\) is exactly \(t-T\), where the string `t` is rational. Every weight is positive. It follows that \(M\ge\lceil N/t\rceil\). For \((q,n,R)=(2,27,2)\) the 24 terms include the extra row with weight \(1/16958\), nineteen Krawtchouk terms and four nonnegative slack products. The exact result is
\[
 T\le\frac{17937191}{50874},\qquad
 M\ge\left\lceil\frac{6828192694272}{17937191}\right\rceil=380673.
\]

The search uses SciPy HiGHS only to locate promising dual supports. It then reconstructs the solution by rational elimination. If that fails, rational weights are repaired by adding nonnegative multiples of \(y_i\) and \(v_i-y_i\), then normalized. Neither method requires trusting the numerical solver or its optimality. The independent verification requires only Python's standard library.

Run the following command from the artifact root to regenerate the 159 certificates. The recorded versions are CPython 3.13.18, NumPy 2.6.0 and SciPy 1.18.1.

```sh
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
export UV_CONCURRENT_DOWNLOADS=1 UV_CONCURRENT_BUILDS=1 UV_CONCURRENT_INSTALLS=1 RAYON_NUM_THREADS=1
uv run --isolated --python 3.13 --with scipy==1.18.1 --with numpy==2.6.0 python3 -B search/lower.py
```

Historical context for the linear and pair inequalities is in [M. Struik, *Covering codes* (1994), Chapter 2, especially §2.7](https://pure.tue.nl/ws/files/2274131/425174.pdf). The proof above includes all counting steps required for the emitted rows.
