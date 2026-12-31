## A finite residual leaf from projective caps

There is no ternary $[n,k,d]$ with $n\ge21$, $n-k\le5$ and $d\ge4$. In a parity-check matrix, any set of at most three columns must be independent. Pad with zero rows to five rows if needed. Any 21 columns would define 21 distinct points of $\mathrm{PG}(4,3)$ with no three collinear, called a cap. We exclude such a set by the following small finite computation, reproduced by `verify_cap()`. In particular it proves the exclusions $[22,17,4]$ and $[28,23,4]$.

**A large hyperplane section is forced.** For each hyperplane let $i$ denote its intersection size with a hypothetical 21-cap. Write $i^{\underline j}$ for the falling factorial. For $0\le j\le3$, each ordered $j$-tuple of distinct points is independent and lies in $(3^{5-j}-1)/2$ hyperplanes. Counting the incidences gives
$$
\sum i^{\underline j}=21^{\underline j}(3^{5-j}-1)/2.
$$
The four sums are $121,840,5460,31920$. The cubic
$$
(8-i)(i-3)(i-4)=96-54i+12i^{\underline2}-i^{\underline3}
$$
is nonnegative at all integers from 0 to 8 but its sum is $-144$. Hence some hyperplane meets the cap in at least nine points.

**The checker enumerates all possible sections.** Take the chosen hyperplane as the hyperplane at infinity. A cap in a projective plane has at most five points, since there are four lines through one point and each contains at most one more cap point. Thus the section spans its hyperplane. Choose four independent representatives as coordinate basis vectors of $\mathbb F_3^4$. Normalize each additional vector by making its first nonzero entry 1. Of the 40 projective points, discard the basis and all other points on lines between basis points. Recursively add points in increasing order, discarding the two remaining points of each newly formed line. For independent representatives $u,v$, these are $[u+v]$ and $[u-v]$. Prune only when the chosen points and all remaining candidates together cannot reach nine. This yields 144 sections of size nine, 24 of size ten and none larger. Acting with all signed coordinate permutations partitions these sections into two orbits of size-nine sections and one orbit of size-ten sections. Each transformation extends to the ambient projective space by fixing the fifth coordinate.

**No affine extension completes a 21-cap.** For each of the three representatives $H$, the remaining points have unique affine representatives $(x,1)$ with $x\in\mathbb F_3^4$. Translation fixes all points at infinity and makes one affine point the origin. Two distinct affine points $x,y$ are admissible together only when $[x-y]\notin H$. The only other affine point on their line is $-x-y$. The checker starts with the origin and tries the remaining points in increasing order, removing inadmissible differences and the third points from every newly formed pair. It prunes only if the current size plus all remaining candidates cannot reach $21-|H|$. This covers every affine completion because each completion has an increasing ordering. In 348,449 recursive calls across the three cases none reaches the required size. The incidence contradiction and both enumerations use integer arithmetic.
