# Exact certificate conventions

The checker imports no search code. A fixed-size refutation at M proves the ceiling M−1 because any larger code has a subset of exactly M words. Every polynomial inequality below applies to actual integral code counts. The verifier never imposes integrality on an average distance distribution.

## Witnesses

The length of a binary mask is its declared ambient width, with leading zeroes allowed. Require 0 ≤ x < 2ⁿ, the stated population count for a constant-weight word, distinct masks and the stated cardinality. For distance four, index the target words by bit position in a Python integer. For each byte-sized coordinate chunk, group those bits by the target's chunk value.

For a given source chunk, form four disjoint masks for distances 0 through 3. Starting with the first chunk, the new mask at h is the union over i+j=h of the intersection of old mask i and chunk mask j. Induction gives precisely the distances below four on the processed coordinates. Distances can only increase, so discarding the other masks is exact.

At the end the zero mask must contain precisely the source index and masks 1, 2 and 3 must be empty. This evaluates every ordered pair, including the diagonal. The log counts unordered distinct pairs once. Other binary distances use population counts of XORs for every unordered pair. Permutations must be bijections of the entire zero-based alphabet, and the verifier counts disagreements in every pair.

## Three-point variables

For unrestricted binary codes with even d, replace the last coordinate by the parity of the preceding n−1 coordinates. Puncturing loses at most one unit of distance, and the new distances are even. Thus the resulting code has the same size and minimum distance at least d. This reduction justifies using the even half of the cube in upper proofs.

Let i, j, k be the distances XY, XZ, YZ. In the Johnson case measure them in units of two, and put l = |X ∩ Y ∩ Z|. In the binary case use ordinary Hamming distance and put l = 0. For each ordered type let T be the number of ordered triples divided by M. Permuting X,Y,Z gives equal counts for all distinct permutations of the distance list at fixed l.

Store a single variable per sorted key, equal to the count for **one** ordering. Repeated-word types give the pair distribution Aᵢ, with A₀=1 and sum M. For three distinct words the sum of T, counting every ordering, is (M−1)(M−2).

For sorted i ≤ j ≤ k the triangle inequality is required. In the Johnson case nonnegative Venn region sizes give

\[
\max(0,w-i-j)\le l\le\min(w-k,n-i-j-k).
\]

For the binary case i+j+k ≤ 2n is also required. These checks exhaust the types. With X as origin, the Y and Z difference sets have sizes i and j in each block. In the binary case the one block has length n and the common size is (i+j−k)/2. In the Johnson case use the removals inside X and additions outside, with block lengths w and n−w. The common sizes are l+i+j−w and w−l−k.

## Positive kernels and dual factors

On an m-set choose r ordered disjoint coordinate pairs. For a subset Y use the product of the r indicator differences on those pairs. Sum the products of this feature on Y and Z over all pair choices, dividing by 2ʳ to remove pair orientations. This is a Gram kernel. With sizes i,j, common size c and e=m−i−j+c, the value is

\[
H_r(m,i,j,c)=r!\sum_{v=0}^r(-1)^v(r-v)!v!
 {c\choose r-v}{e\choose r-v}{i-c\choose v}{j-c\choose v}.
\]

There are v pairs joining opposite exclusive regions, and the other pairs join the intersection to the exterior. At a fixed center sum the features in each distance shell and form the Gram matrix of these sums. Tensor the features across blocks in the Johnson case.

Averaging the Gram matrices over code centers gives a PSD matrix whose (i,j) entry is the sum of T times the product of the indicated kernels. Only shells satisfying r ≤ i ≤ m−r are used in each block.

For an `outside` binary block first sum over all even origins, dividing by M, then subtract the code-center sum. This leaves a PSD sum over nonmembers. For a codeword pair at distance k, an origin differs from the first word on u of the differing coordinates and v of the common ones. It contributes to shells u+v and k−u+v, with intersection v and multiplicity C(k,u)C(n−k,v).

Only positive even shells occur in these blocks.

For ordinary Johnson pair rows the checker independently evaluates the Eberlein polynomial

\[
E_r(i)=\sum_{a=0}^i(-1)^{i-a}{w-a\choose i-a}{w-r\choose a}{n-w+a-r\choose a}.
\]

It checks that H at common size w−i, divided by H at w, equals Eᵣ(i) divided by C(w,i)C(n−w,i). The binary pair kernel is the degree-r coefficient of (1+x)ⁿ⁻ⁱ(1−x)ⁱ, a sum of Walsh character products. Its binomial sum and recurrence must agree. The `odd` row uses that a sum of an odd number of signs has square at least one.

Each dual block supplies columns of a rectangular L and diagonal entries of D. The checker requires integer columns and nonnegative integer diagonal entries. It multiplies out L D Lᵀ and contracts with the primal block. Division by the positive common scale is implicit. This representation absorbs the square roots during discovery. A change of scale or a rounding error must still pass the final strict inequality.

## Integer and shortening cuts

For a product of constant-weight blocks of lengths m and weights k, the mean ordered distance including diagonal pairs is at most the sum of 2k(m−k)/m by Cauchy-Schwarz on column counts. Call the sum δ. If δ < d, the size is at most floor(d/(d−δ)). The diameter is at most the sum of 2 min(k,m−k). A diameter below d gives size one.

For every nonconstant block, shortening through a one gives at most floor(m U₁/k), and shortening through a zero gives at most floor(m U₀/(m−k)). Here U₁ and U₀ are recursively computed child bounds. Removing constant positions, complementing a block, or reordering blocks is isometric. Every recursive call reduces the number of positions.

* `mass` sums the third word in a fixed first shell, giving M Aᵢ. Its multiplier may have either sign.
* `cap` and `cap2` use the computed shell bound U on an integer shell size N. Both U−N and N(U−N) are nonnegative. The N² term sums the triples with i=j. The `shell` row instead uses (N−h)(N−h−1) ≥ 0.

* `split` fixes a pair at distance i. A third word at distances j and k has difference weights (i+j−k)/2 and (j+k−i)/2 in the two blocks of lengths i and n−i. Its type count is bounded by Aᵢ times the corresponding recursive bound.

* For `shift` in the Johnson case select a ones and b zeroes. There are L=C(n,a)C(n−a,b) patterns. A pair at radius i agrees on the specified pattern in Bᵢ=C(w−i,a)C(n−w−i,b) choices. For binary codes use all assignments on a positions, L=2ᵃC(n,a) and Bᵢ=C(n−i,a).

* The occupancies satisfy ∑N=M B₀ and ∑N²=M∑Bᵢ Aᵢ. Use (N−h)(N−h−1) ≥ 0, sum and multiply by M. For `sub` use N² ≤ U N after shortening the specified coordinates.

* The separate recurrence file uses the best checked predecessor available at that step. A fixed bit has two possible values in the binary case. A specified image of a fixed letter has n possible values in the permutation case, and removing the agreed position and symbol leaves permutations on n−1 letters. In both cases distances inside a fiber are unchanged.

Start with scale times ∑Aᵢ, then add the certified nonnegative terms. Write c₀ for the resulting constant and P for the maximum coefficient of an off-diagonal pair variable. Let Tₘₐₓ be the maximum all-distinct coefficient divided by the number of orderings of its type. A feasible size M would imply

\[
M\,\mathrm{scale}\le c_0+(M-1)P+(M-1)(M-2)T_{\max}.
\]

Replay requires the **strict reverse**. This bound pays for every residual, including positive ones. No solver tolerance enters it.

## Permutation characters and integer actions

For a unitary representation with character χ, the sum of χ(g⁻¹h) over all codeword pairs equals the squared Frobenius norm of the sum of the representation matrices. This proves positivity. Discovery uses the rim-hook rule. Replay uses the Jacobi-Trudi determinant expanded into permutation characters of ordered set partitions, via the Frobenius characteristic map.

A fixed ordered partition is an assignment of whole cycles to labeled bins with the requested capacities. Conjugacy class sizes are n! divided by the product of jᵐʲ mⱼ! over cycle lengths j. The checker verifies orthogonality with these sizes.

For a character dual with positive trivial coefficient c and nonnegative other coefficients, the value F on each class moving at least d letters must be nonpositive. Summing yields M ≤ floor(F(identity)/c).

For an action of size R, the incidence count N(a,b) is the number of codewords sending a to b. Ordered blocks are labeled even if two have the same size. Optionally restrict the block stabilizer to the kernel of the product of signs on a nonempty selection of nonsingleton blocks. Its index doubles. Each fixed ordered partition has two fixed lifts when that sign is positive and none when negative.

Replay counts the cycles in the union of the selected blocks and checks the identity value and the transitive fixed-point average.

The sum of N is MR and the sum of N² is the sum of fixed-point counts f(g⁻¹h). Put h₀=floor(M/R). Expanding the summed integer inequality (N−h₀)(N−h₀−1) ≥ 0 shows that the following function has nonnegative sum on codeword pairs

\[
M^2 f - R\big((2h_0+1)M-h_0(h_0+1)R\big).
\]

Combine these functions with nonnegative multiples of M²χ and the constant M²c to get F. At a trial size M the average row sum must be at least M³c. The checker refutes this by proving F(identity)+(M−1) max F(allowed nonidentity) < M³c in integers. This test allows either sign on the largest residual.
