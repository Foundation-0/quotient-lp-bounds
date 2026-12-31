# Binary and ternary covering constructions

[The trial table](../results/covering_upper.csv) includes every binary cell at lengths 14–38 and radii 2–4, and every ternary cell at lengths 6–18 and radii 1–3. At least one covering code was verified at each of the 114 cells. In 59 cells a construction attains the [comparison threshold](../prior_art/cover/README.md), including standard formula evaluations outside the printed tables. None improved it. The 23 nonzero residuals are heuristic misses. They have no implication for lower bounds or impossibility. For example, at K₃(6,1) a 72-word trial missed two words and a 73-word trial covered all 729.

## Exact certificate interpretation

Let H be an m by n full-row-rank matrix over F₂ or F₃. Choose S in the syndrome space. Take all x with Hx in S, a union of translation orbits under the kernel of H. Each orbit has q^(n−m) elements. The syndrome image E of the errors of weight at most R suffices to check coverage. A word y is covered exactly when Hy belongs to S+E, since an error e with He=Hy−s gives y−e in the code. The number of missed words is therefore q^(n−m) times the number of missed syndromes. [The verifier](../verify_upper.py) checks rank by modular row operations, enumerates every coordinate subset and error symbol, and computes the exact number of misses. A free coordinate multiplies the size by q without changing the guaranteed radius. Cartesian products add radii.

* For method `tabu`, witness i denotes line i of [tabu.jsonl](../certificates/upper/tabu.jsonl), with systematic H having the identity followed by `columns` and S equal to `centers`. Each column integer lists the entries as base-q digits, least significant first. The 32 configurations in [upper_trials.txt](upper_trials.txt) specify q, n, R, kernel dimension, center count, seed, steps, restarts, and the additional columns. [upper_search.c](upper_search.c) adapts 's integer tabu optimizer to arbitrary columns and retains the best partial center set for unsuccessful runs. It samples uncovered syndromes, adds centers with high gain, and drops a center chosen for low loss. The weight on uncovered syndromes increases every eight moves. Some systematic columns reproduce baseline translation groups, including the 248-word binary length-14 cover and the 486-word ternary length-8 cover.
* For `tabu times Golay`, use the indicated trial as the first factor and the 729-word ternary Golay code as the second. These give 53,217 and 135,594 words at lengths 17 and 18.
* `OW + Golay` uses [amalgam.json](../certificates/upper/amalgam.json). Following the [Östergård–Weakley orbit construction](https://github.com/daniel-munro/leaps-in-bounds/blob/main/certificates/covering-code/covering-code-2-13-1-upper-704.yml), the length-13 code has seeds 0 and 19. Pair its words with binary Golay words agreeing at the last coordinate and retain that bit once. Each of the 704 words admits 2¹¹ partners, since the remaining Golay columns have rank 11. For a root with shared bit a, write Lᵦ and Dᵦ for its two punctured distances to the parts with last bit b. Its distance to the joined code is min over b of Lᵦ+Dᵦ+[a≠b]. Breadth-first search over all 4096 left roots and all 2048 right syndromes yields both sets of distance pairs. Testing the two shared bits against the product of these sets gives maximum four. Length 36 appends a free bit.
* For all remaining methods, witness i denotes entry i, starting at 1, of [syndrome.json](../certificates/upper/syndrome.json). Here H contains every column and S contains all selected syndromes. Lengths above the base length through `nmax` use free suffixes. [upper_algebra.py](upper_algebra.py) builds Golay checks from polynomial remainders, Hamming checks from normalized projective columns and joins by merging one column. It tests the choice of shared coordinate for the [1984-word cover](https://proofxiv.org/papers/67b2ad59-fced-46e4-85aa-58884225828c) using the 248-word trial. The 19-column binary radius-two matrix comes from. [upper_matrices.c](upper_matrices.c) independently searches seven systematic matrices by replacing individual columns to minimize missing syndromes. Its outputs include a length-14 binary radius-three code with 64 words and a length-14 ternary radius-three code with 2187 words. Verification treats all matrices identically, without relying on their provenance.

## Reproduction

From the artifact root, the first four commands regenerate the witnesses and comparison table. The integer matrix replay prints the nonidentity columns already recorded in upper_algebra.py. The last command verifies the checked-in constructors' outputs independently of the C search, including changed miss counts, singular matrices and a deleted orbit word. The verifier needs only the Python standard library.

```sh
export CUDA_VISIBLE_DEVICES=""
bash search/upper_trials.sh
python3 -I -B search/upper_algebra.py
python3 -I -B search/upper_benchmarks.py
build=$(mktemp -d)
gcc -O3 -std=c11 -Wall -Wextra -Wpedantic search/upper_matrices.c -o "$build/matrices"
"$build/matrices"
python3 -I -B verify_upper.py
```
