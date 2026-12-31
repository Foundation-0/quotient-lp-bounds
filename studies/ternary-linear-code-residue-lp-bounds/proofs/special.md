## A projective-line certificate for the length-79 table gap

At length 79, the pinned ternary table gives distances 52, 50–51 and 49 at dimensions 5, 6 and 7, respectively. We prove that $k_3(79,51)\le5$. Together with the table's lower bound this gives equality. **This is a table correction with published precedent.** Hamada and Watamori's [1998 article, Theorem 1.2](https://www.sciencedirect.com/science/article/abs/pii/S0378375898000408) already proves the nonexistence result. The abstract and theorem statement were checked in the publisher preview. The local Crossref and OpenAlex receipts preserve bibliographic metadata. The following argument is self-contained and does not rely on the article or the table for a nonexistence premise.

### The linear inequalities

Write $[n,k,d]$ for a ternary linear code of dimension $k$ and minimum distance at least $d$. Work with projective messages, so each pair $\{c,-c\}$ contributes once and $a_i=A_i/2$ is an integer for $i>0$. A generator matrix is projective here if each column is nonzero and any two columns are independent. In that case the zeroth, first and second weight sums are
$$
T_k=(3^k-1)/2,\qquad U=n3^{k-1},\qquad Z=U+2n(n-1)3^{k-2}.
$$
A fixed coordinate is nonzero on $3^{k-1}$ projective messages. Two specified coordinates are both nonzero on $2\cdot3^{k-2}$. These are the first two MacWilliams moments for $B_1=B_2=0$. Put $E=U-dT_k$ and $V=Z-2dU+d^2T_k$. Thus $E$ and $V$ sum the excess $i-d$ and its square.

Fix a projective codeword $[c]$ of weight $w$. The lines through it partition all the other projective messages into $T_{k-1}$ triples, with weights $a,b,e$ on a typical triple. Each line corresponds to a projective message modulo the span of $c$. Write $t$ for the weight of that message restricted to the $N=n-w$ coordinates where $c$ vanishes. On the support of $c$, two of the three representatives $z,z+c,z-c$ are nonzero at each position. Consequently
$$
a+b+e=2w+3t,\qquad 0\le t\le N.
$$
The $N$ column functionals descend to the quotient, still nonzero and pairwise independent. Thus the sums of $1,t,t^2$ over the triples have the same formulas $T_{k-1},U',Z'$ with parameters $(N,k-1)$. This holds even if the projected code has a kernel, since the count is over messages. Only when $2w<3d$ do we invoke the usual dimension-$k-1$ residual lemma. Indeed every independent $z$ has $3t\ge3d-2w>0$ by the displayed identity.

For $F=(a-d)^2+(b-d)^2+(e-d)^2$, the required sum is $V-(w-d)^2$. A polynomial $P(t)=p_0+p_1t+p_2t^2$ majorizing $F$ for each admissible triple gives the LP dual inequality
$$
V-(w-d)^2\le p_0T_{k-1}+p_1U'+p_2Z'.
$$
Equivalently, take the nonnegative triple counts as primal variables and the four equality rows $1,t,t^2,F$. The multipliers $(p_0,p_1,p_2,-1)$ give nonnegative column evaluations. A negative evaluation on the required moments is a Farkas contradiction. The universal majorant $P(t)=(3t+2w-3d)^2$ follows by squaring the sum of three nonnegative excesses.

### Two prior impossibilities

* A $[77,5,51]$ must be projective. A zero column would give length 76 with $g_3(5,51)=77$. A dependent pair would yield a shortened code of length 75 and dimension at least 4, while $g_3(4,51)=76$. Its moments are $E=66,V=792$. For each weight $51\le w\le76$ impose $77-w\ge g_3(4,51-\lfloor2w/3\rfloor)$. Only $51,54,63$ survive. For $w=77$ the line majorant gives $792-26^2=116\le40$, impossible. On the remaining weights $(i-51)^2\le12(i-51)$, with equality only at 51 and 63. Since $V=12E$, only these two weights can occur. Then $12a_{63}=66$, contradicting integrality.
* A $[13,5,7]$ must have a word of weight 7 since $g_3(5,8)=14$. Its residual would be $[6,4,3]$. Disjoint radius-one balls require $3^4(1+2\cdot6)\le3^6$, which fails.

### The final exclusion

In a putative $[79,6,51]$, any dependent column pair, including a pair containing a zero, would yield a $[77,5,51]$ by shortening and taking a subcode. Hence $E=633,V=6111$. The single-step residuals at weights $61,62,67$ have $(N,d')=(18,11),(17,10),(12,7)$, respectively. The required dimension-5 Griesmer lengths are $19,18,13$. Weights $64,65,66$ would yield $[15,5,9],[14,5,8],[13,5,7]$ respectively, each puncturable to $[13,5,7]$ without losing dimension.

For $68\le w\le79$ use the universal majorant. The separation is
$$
6111-(w-51)^2-\big[9\cdot27N(1+2N)+6(2w-153)81N+121(2w-153)^2\big]\ge256.
$$
The minimum occurs at 68. This leaves 63 as the largest possible weight.

For $w=63$ the residual has parameters $[16,5,9]$. It cannot have weight $t=13$ because a second residual would be $[3,4,1]$. Put $x=t-9\in\{0,1,2,3,5,6,7\}$. The three excesses lie between 0 and 12 and sum to $3x$. Moving mass towards the largest excess until it reaches 12 can only increase their sum of squares. Thus $F\le9x^2$ for $x\le3$ and $F\le144+9(x-4)^2$ for $x\ge5$. Evaluating the seven integers gives the common majorant
$$
F\le(9x^2+108x)/5=(9t^2-54t-243)/5.
$$
The projected moments are $\sum x=207$ and $\sum x^2=729$. The majorant sums to $28917/5$, strictly below the required $6111-12^2=5967$ by $918/5$. This excludes weight 63. All remaining weights are at most 60, so $(i-51)^2\le9(i-51)$ and $V\le9E$. The strict contradiction is $6111-9\cdot633=414>0$.

The decisive step is excluding $t=13$. At $x=4$ a triple of excesses $(12,0,0)$ would need a majorant of at least 144, while the refined polynomial gives $576/5$. The secondary Griesmer exclusion removes precisely that obstruction. All proof inputs precede their use. The table contributes only the historical comparison and the complementary lower bound.
