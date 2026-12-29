# Covering code constructors

Each witness lists the entire code as integers. Coordinate zero is the least significant base-`q` digit. The following commands from the project root rebuild the 31 witnesses in a fresh directory, then compare the files byte for byte. Both C programs use one thread. Their final checks enumerate all errors of weight at most the radius and accumulate coverage in 64-bit words. Every bit, including the last partial word, is checked before output.

```bash
set -eu
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
build=$(mktemp -d)
mkdir -p "$build/witnesses"
gcc -std=c11 -O3 -Wall -Wextra -Wpedantic search/cover.c -o "$build/cover"
gcc -std=c11 -O3 -Wall -Wextra -Wpedantic search/cover_algebra.c -o "$build/algebra"
(
    cd "$build"
    while read -r q n r dim centers; do
        ./cover "$q" "$n" "$r" "$dim" "$centers" 1 100000 10 0 >"witnesses/cover_${q}_${n}_${r}.json"
    done <<'CASES'
2 7 1 0 16
2 9 1 0 62
2 10 1 0 120
2 10 2 0 30
2 11 2 0 44
2 11 3 0 16
2 12 2 0 78
2 12 4 0 12
2 13 3 1 21
2 14 2 2 62
3 4 1 0 9
3 6 1 0 73
3 6 2 0 17
3 7 1 1 62
3 7 2 0 34
3 8 1 4 6
CASES
    ./algebra
)
for f in witnesses/cover_*.json; do cmp "$f" "$build/$f"; done
```

## Direct and quotient searches

The positional arguments of `cover` are `q n R kernel_dimension number_of_centers seed steps_per_restart restarts use_stdin`. A final 1 reads initial center indices from standard input, one integer per entry, and randomly subsamples them when there are too many. All witness replays start from scratch. Diagnostics go to stderr. Exhaustion without success returns status 1.

For a linear quotient map π, a center s represents the fiber π⁻¹(s). Its coverage projects to s + π(B_R(0)). If π(x) = s + π(e), then x − e is a codeword within radius R. The implementation deduplicates projected errors, maintains multiplicities, and increments the weight of uncovered points every eight moves. At a random uncovered point, it picks a center with high weighted gain, then removes an old center with low weighted loss. Short tabu tenures and random score perturbations help explore ties and escape repeated moves.

The binary dimension-one kernel uses the vector with ones in the first six positions and the last position. This is equivalent by a coordinate permutation to the weight-seven generator in the [length-13 radius-three construction](https://github.com/daniel-munro/leaps-in-bounds/blob/main/certificates/covering-code/covering-code-2-13-3-upper-42.yml). For length 14 the two kernel generators are 4102 and 8199, selected from the translation symmetries of the [normal code in the length-20 construction](https://proofxiv.org/papers/67b2ad59-fced-46e4-85aa-58884225828c). The dimension-four binary option uses the Hamming code on the first seven coordinates.

The ternary dimension-one kernel uses the all-ones vector. For length eight the four generators 115, 299, 789 and 2192 are translation symmetries of the [van Laarhoven et al. covering](https://github.com/daniel-munro/leaps-in-bounds/blob/main/certificates/covering-code/covering-code-3-8-1-upper-486.yml). The search chooses six fibers of size 81.

## Algebraic and orbit constructions

* For binary lengths 13 and 14 at radius one, `orbit` implements the [Östergård–Weakley group construction](https://github.com/daniel-munro/leaps-in-bounds/blob/main/certificates/covering-code/covering-code-2-13-1-upper-704.yml). The length-13 seeds 0 and 19 have orbit sizes 288 and 416. A free last bit doubles the size. Lengths 15–17 use Hamming parity checks with 0–2 free suffix bits.
* At binary radius two, `binary13` and `linear19` use parity-check columns found by minimizing the number of syndromes missing among sums of at most two columns. At radius four, `binary13` triples the first bit of the length-11 radius-three witness, and `switched` performs three switches on Walsh rows, punctures the constant column, then takes complements. The length-16 variant appends a free bit.
* For ternary radius two, `ternary_product` takes the direct sum of two length-four Hamming codes and `golay` multiplies ternary polynomials of degree below six by a degree-five factor of x¹¹ − 1. For the nine-match football pool, `football9` uses the [Di Pasquale–Östergård group](https://doi.org/10.1016/S0097-3165(03)00010-4). Its 49 word orbits give a small weighted set-cover problem. A bit mask tracks uncovered orbits. Each branch chooses one orbit adjacent to an uncovered orbit and rules out earlier choices in sibling branches. The search prunes by the volume bound of 19 words per center and finds 1,269 words. This search is restricted to invariant codes.

### Binary length 18, radius two

The [Pantano construction](https://github.com/daniel-munro/leaps-in-bounds/blob/main/certificates/covering-code/covering-code-2-18-2-upper-2912.yml) motivated a separate cyclic construction with the same size. Write a word as (x,y) of lengths 11 and 7. A labeled support (A,s) selects x with support A and all 16 y of Hamming syndrome s. Once the support is within one toggle of A, a further toggle can realize any required syndrome.

The six cyclic orbits in `witt18` yield 66 five-subsets, a Steiner system S(4,5,11). Take these and their complements with label zero. Every four-subset extends to a block. Every nonblock five-subset is disjoint from a block. Indeed, the 66 block complements contain 396 five-subsets with no repetition because no two blocks share four points. None is a block, since any block meets the other 65 in 15, 20 and 30 instances of intersection sizes one, two and three respectively, by counting contained subsets. This covers weights four through seven within one toggle.

Partition the points into sets of 5 and 6. Add all 25 internal edges and their complements. Color the ten edges of the first clique so every vertex sees colors 0, 1, 2. Color the second clique by five perfect matchings with colors 3–7. Each triple contains an internal edge. Each singleton belongs to one. Any cross edge is two toggles from internal edges of all eight colors, and the empty set is also two toggles from every color. Complementation finishes the high weights. The size is (132 + 50) × 16 = 2,912.

### Binary length 20, radius three

Following the ProofXiv construction, `amalgamate` joins a length-seven Hamming code and our 248-word tabu result at a common first coordinate. It retains pairs agreeing there and stores the bit once. Exactly eight Hamming words agree with each selected bit. This gives 1,984 words. The code checks the expanded cover on all 1,048,576 words directly, so no normality assumption is needed for acceptance.

## Unsuccessful lower-size trials

The table shows attempts to reduce the number of words. Each uses seed 1 and final argument 0 with 100,000 steps per restart. Residuals count uncovered points in the search space, which is the quotient when the kernel dimension is positive. These are heuristic misses and imply no lower bound.

| q | n | R | Kernel dimension | Centers | Restarts | Best residual |
|---|---|---|---|---|---|---|
| 2 | 10 | 2 | 0 | 29 | 10 | 3 |
| 2 | 11 | 2 | 0 | 43 | 100 | 1 |
| 2 | 12 | 2 | 0 | 77 | 80 | 3 |
| 2 | 14 | 2 | 2 | 61 | 10 | 33 |
| 3 | 6 | 1 | 0 | 72 | 100 | 2 |
| 3 | 6 | 2 | 0 | 16 | 10 | 7 |
| 3 | 7 | 2 | 0 | 33 | 100 | 3 |
| 3 | 8 | 1 | 1 | 161 | 40 | 62 |
| 3 | 9 | 1 | 1 | 422 | 40 | 126 |

A separate attempt to reduce the 182 fibers in the Witt construction to 181 reached 29 uncovered quotient points. To replay that miss, use the same build variable as above. The expected exit status of the search is 1.

```bash
python3 -I -B - <<'PY' >"$build/initial"
import json
with open("witnesses/cover_2_18_2.json") as f:
    words = json.load(f)["words"]
centers = set()
for word in words:
    s = (word >> 7) << 3
    for i in range(7):
        if (word >> i) & 1:
            s ^= i + 1
    centers.add(s)
print(*sorted(centers))
PY
"$build/cover" 2 18 2 4 181 1 100000 4 1 <"$build/initial" || test "$?" = 1
```

All 31 successful witnesses match the strongest corresponding upper limits in `prior_art/covering.csv`. They are N0 results, including the two that improve Kéri's historical numbers at (2,18,2) and (2,20,3).
