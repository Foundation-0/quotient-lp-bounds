# Exhaustive checks and discarded identities

Run `python3 -I -B -W error audit/exhaustive.py` from the project root. This separate integer test generates every reduced row echelon matrix at the indicated lengths, including dimension zero, and checks the total at each dimension against the Gaussian binomial coefficient obtained by counting ordered bases. It enumerates the dual by testing the dot products of all ambient vectors. The quaternary and binary phase tests use integer component pairs. The script reads no files. The mathematical arguments apply at arbitrary length.

| Field | Lengths | Subspaces | Strict residuals | Ordered pairs of projective points | Shifted moments |
|---|---:|---:|---:|---:|---:|
| GF(4) | 1–4 | 582 | 1,033 | 50,840 | 580 |
| GF(5) | 1–4 | 1,194 | 2,341 | 195,330 | none |
| GF(2) | 1–6 | 3,289 | 8,582 | 277,722 | 1,875 |

The common tests include scalar orbits, MacWilliams, projection congruences, Griesmer, sphere packing, puncturing, shortening on a dependent coordinate set, line sums and the strict residual lemma. Shifted moments cover every $1\le i<d$ where $d$ is the minimum weight of the orthogonal code, with $d=n+1$ for the zero code.

## Counterexamples

* At $(q-1)w=qd$ the residual dimension can drop by two. Evaluate all affine linear functions on $\mathbb F_q$ to obtain $[q,2,q-1]$. The constant function 1 has full support. The exhaustive checks find 54 quaternary and 2,276 binary code and point pairs exhibiting a drop at equality. The length-five quinary example is checked separately.
* The quaternary space $\mathbb F_4^2$ has ten even words including zero. The two guesses 16 and 4 both fail.
* A single quinary symbol 2 contributes 4 to the square sum and 1 to the weight. The square sum records the count of symbols $\pm1$ minus the count of $\pm2$, modulo five. There are 1,190 positive-dimensional quinary spaces in the test and each has at least one failure of the proposed square identity.
* A direct sum of repetitions of lengths $m$ and $m+1$ has minimum distance $m$ and a word of weight $m+1$. Distance divisibility alone gives no such divisibility of the spectrum. For binary even codes even the mod-four Gauss sum can vanish, as it does on the span of 11.

## Two quinary restrictions

Write $B_w$ for the weight counts of a dimension-$h$ space $D$, including $B_0=1$. The projection onto any $j$ positions has fibers of size divisible by $5^{\max(h-j,0)}$. Counting members nonzero on all the selected positions proves the same divisibility for $C_j=\sum_w B_w\binom wj$. Expand $\sum_w B_w t^w=\sum_j C_j(t-1)^j$ modulo $t^5-1$. Here $(t-1)^5$ is a multiple of $5(t-1)$, so $(t-1)^j$ has all coefficients divisible by $5^{\lfloor(j-1)/4\rfloor}$ for $j>0$. Combining factors shows that each weight residue count is divisible by $5^{\lfloor(h-1)/4\rfloor}$ for $h>0$. This first becomes nontrivial beyond the exhaustive range. The full spaces in dimensions 5, 6, 9, 10 provide additional checks.

Suppose $s$ of the five residues occur. Each occurring residue has at least $5^{h-s+1}$ words. Indeed weight modulo five is the sum of fourth powers of the coordinate forms. Lagrange interpolation on the $s$ residues gives each indicator by a polynomial of degree at most $4(s-1)$. A nonzero polynomial function of degree at most $t$ on $\mathbb F_5^h$ has support at least $5^{h-t/4}$. Reduce individual degrees to at most four using $x^5=x$. With $z$ identically zero slices in the last variable, divide out their $z$ linear factors. The other $5-z$ slices have degree at most $t-z$. Induction from dimension zero now uses $(5-z)^4\ge5^{4-z}$ for $0\le z\le4$.

## Binary and quaternary divisibility

The integer weight of a binary sum of rows equals the sum over nonempty subsets $S$ of those rows of $(-2)^{|S|-1}$ times their common support size. Expand the product of the coordinate signs to get this formula. Inclusion and exclusion isolates each term from weights of subsums. Thus divisibility of every weight by $2^a$ is equivalent to common support sizes divisible by $2^{a+1-j}$ for every $j$ distinct basis rows with $1\le j\le a$. The tests cover $a=1,2,3$. For GF(4), expand a symbol $(x,y)$ to $(x,y,x+y)$ over GF(2), doubling the weight. Use the original basis and its multiples by a primitive element to generate the binary image and apply the same criterion with $a+1$.

## Signed shift checks

For a row generator $G$ of $D$, let $r$ be its Gram rank, using conjugation $a\mapsto a^2$ for GF(4). Write $f(c)=(-1)^{\mathrm{wt}(c)}$ over GF(4) and $f(c)=\mathrm i^{\mathrm{wt}(c)}$ over GF(2). The shift
$$
F(Ge)=\sum_{c\in D} f(c)(-1)^{\operatorname{Tr}(c\cdot e)}
$$
uses the absolute trace. Summing over weight-$i$ vectors $e$ gives $\sum_c f(c)K_i(\mathrm{wt}(c))$ by the one-coordinate character sums. The code computes both sides directly.

The phase ratio $f(x+y)/(f(x)f(y))$ is $(-1)^{\operatorname{Tr}(x\cdot\bar y)}$, by the norm identity in GF(4) or binary support intersections. Expanding $|F|^2$ by differences $y$ therefore gives $q^h$ times the sum of $f(y)(-1)^{\operatorname{Tr}(y\cdot e)}$ on the Gram radical. This character sum vanishes unless the character there is trivial, in which case $|F|^2=q^{2h-r}$. Hence exactly $q^r$ shifts contribute, forming an affine coset of the Gram image. In GF(4) the phase is 1 on the radical. In the binary case a nontrivial restriction gives a coset missing zero, whose span has dimension $r+1$.

When the phases are real, put $A=\sqrt{q^{2h-r}}$. The count of shifts of sign $u\in\{-1,1\}$ is $(q^r+u q^h/A)/2$ since $\sum_s F(s)=q^h$. For $i<d$ exclude shift zero from its sign. Each remaining shift occurs on the sphere at most $J(n,i)$ times, with $J(N,w)=1$ for $2w<d$, otherwise $J(N,w)=\lfloor(q-1)N J(N-1,w-1)/w\rfloor$. Indeed fixing the most frequent nonzero symbol and its position keeps at least a fraction $w/((q-1)N)$, and deleting it preserves distances. For a contributing span of dimension at most $b$, if $(b+1)i<d$ then the original contributing sphere vectors span at most $b$ dimensions too. Otherwise a dependence of $b+1$ images would give a nonzero orthogonal word below distance $d$. Projecting onto information positions gives a further cap $\sum_{j=1}^i\binom bj(q-1)^j$.

The binary test also separates signs by parity when $D$ contains the all-ones vector. Translating by it gives $F(Ge)=\mathrm i^{n+2i}\overline{F(Ge)}$. For even $n$ the values are real or imaginary according to $n/2+i$ modulo two. For odd $n$ their two component magnitudes agree. Since the squared magnitude is $2^{2h-r}$, these integer components force $n\equiv r\pmod2$. For an odd-weight word in $D$, the all-ones vector pairs nontrivially with $D$, so its parity functional on the contributing coset splits that coset in half. If $D$ is even all contributions are real. The sums over shifts of parity $p$ are $2^{h-1}(1+(-1)^p\mathrm i^n)$ by character orthogonality. Together these facts determine the signed component counts checked in `binary_signs`.

For the binary rotated phase let $z=a+\mathrm i b=(1+\mathrm i)^n/2^{\lfloor n/2\rfloor}$. The real projection $\Re(\bar z F)$ uses weights $a,b,-a,-b$ in order modulo four. It vanishes on odd shifts and equals $\pm A'$ on contributing even shifts, where $A'=2^{h-\lfloor r/2\rfloor}$. At shift zero, MacWilliams gives $F(0)=2^{h-n}(1+\mathrm i)^n\sum_{x\in D^\perp}(-\mathrm i)^{\mathrm{wt}(x)}$. The two Gram radicals have the same dimension since both equal $D\cap D^\perp$, so the primal rank is $r+n-2h$. Dividing the projected dual sum and real primal sum by their respective amplitudes gives identical signs, including zero. The total number of contributing even shifts is bounded by $L=2^r$ when $4\mid n$, and $L=\lfloor 2^r/2\rfloor$ otherwise. This follows from the preceding parity split, since an even $D$ can only contribute at parity $n/2$ modulo two. Summing the projection therefore bounds the number of shifts of sign $u$ by $\lfloor (L+u a 2^h/A')/2\rfloor$. Exclude shift zero from its own sign before multiplying by the constant-weight bound.

For odd shifts project instead along $\mathrm i z=(-b,a)$, using $Y=\Im(\bar z F)=a\Im F-b\Re F$. Translation by the all-ones vector gives $\bar z F=(-1)^i\overline{\bar z F}$, so $Y=0$ on even shifts and $Y=\pm A'$ on contributing odd shifts. If $D$ is even then $Y$ can be nonzero only for $n\equiv2\pmod4$ because $F$ is real. Otherwise parity splits the contributing coset equally. Consequently the total count of nonzero $Y$ is at most $L'=2^r$ for $n\equiv2\pmod4$, and at most $L'=\lfloor2^r/2\rfloor$ otherwise. The sum of $Y$ over all shifts is $-b2^h$, as $\sum_s F(s)=2^h$. Hence at most $\lfloor(L'-u b2^h/A')/2\rfloor$ shifts have sign $u$. The zero shift never contributes. The exhaustive test checks both this count bound and its constant-weight consequence for both signs.
