# Why a short memory is enough, and where it stops

[README.md](README.md) states the result. This page asks "why" until the answer is a basic fact, then tests which assumptions carry the result.

## Four layers

**1. Why does the path length drop out?** Add the inequality `φ dst <= φ src + wt` along a path. Everything in the middle cancels. The total weight is at least `φ(end) - φ(start)`. There are finitely many classes and counter values, so one number bounds all paths.

**2. Why is a counter needed?** Grouping states forgets things. In the dip example two different states share a class, so the class graph shows a loop of weight `-1/4` that no real path can repeat. The counter remembers how many bad steps were just taken and removes the false repetition.

The counter is the smallest memory for this job. After `i` bad steps, `L - i` more are allowed. Those numbers differ for `i = 0, ..., L`, so `L + 1` memory states are needed. This remark is an argument on paper and is not part of the Lean proof.

**3. Why is there always a certificate or a loop?** A walk with as many edges as there are lifted vertices must visit one of them twice. The part between the two visits is a closed loop. If some loop is negative, repeat it and every bound fails. If none is, cutting loops out never raises the weight, so short walks decide the minimum, and those minima form a potential.

**4. Why is the loop short?** The repeated vertex lies in the lifted graph, which has `(L + 1) * |V|` vertices. The full system was never used in this step, so its size cannot appear.

The bottom layer is two facts: sums along a path telescope, and a long walk in a finite graph repeats a vertex.

## Which assumptions carry the result

| Test | Outcome |
|---|---|
| Rename everything | Nothing depends on search, costs or goals. The core is a finite weighted graph and a counter |
| Replace the counter by another finite memory | The same argument applies to any finite automaton that reads the edges. Runs of bad steps are one case. Only the counter version is proved in Lean here |
| Drop finiteness of the classes | Fails. A line of classes with weight `-1` on each edge has no loop and no uniform bound |
| Drop the limit on bad runs | Fails. One class with a loop of weight `-1/4` and an exit has bound `-L/4` for each `L`, and no bound for all `L` together |
| Replace numbers by any ordered group | The certificate or loop alternative still holds. A loop defeats every bound only if repeated losses pass every value |
| Shorten the loop bound to `\|V\|` | Fails for every `L >= 1`, by `refutingCycle_length_tight` |

For the fifth row, take pairs of integers in dictionary order. A loop of weight `(0, -1)` is negative, yet all its repetitions stay above `(-1, 0)`. The Lean file therefore states the Archimedean condition as a hypothesis.

## What happens as the limit grows

Fix a finite class graph and let `L` grow. Once `L + 1 >= |V|`, a path that breaks the limit contains a closed loop made only of bad steps, with at most `|V|` edges. Then the class graph has no ordinary potential either.

So a system with bad runs of every length cannot be covered through a fixed finite set of classes. It needs a different guess, finer classes, or an argument of another kind. The dip example shows the approach to this wall: the bound falls as `-L/4` and the program stops having a solution at `L = 5`.

### An example with no finite limit

Take the halved Collatz map: an odd `n` goes to `(3n + 1) / 2`, an even `n` goes to `n / 2`. Count an odd step as bad, since it makes the number larger.

If `n` ends in exactly `k` ones in binary, then `n = 2^k m - 1` with `m` odd, and one step gives `3 m 2^(k-1) - 1`. That number ends in exactly `k - 1` ones. So the run of odd steps has length `k`, and `2^k - 1` gives every length.

No finite `L` covers all starting values. Grouping numbers by their remainder modulo `2^k` does not help: the class of `-1` has a loop made of an odd step, for every `k`. The script checks runs for starts up to 4,096 and moduli up to 4,096.

This shows that the method does not apply. It says nothing about whether the Collatz conjecture is true.

### A similar picture near a tangency

The map `x -> x + x^2 + e` with small `e > 0` takes about `pi / sqrt(e)` steps to pass the origin. The number of slow steps has no limit as `e` goes to `0`. A step limit that works for one `e` fails for smaller ones. This is a comparison only. No theorem here is about such maps.

## What stays open

- How to choose classes so that `L` is small. The theorem takes the classes as given.
- Whether bad runs are limited in a given system. This has to be shown separately.
- A Lean version for a general finite memory in place of the counter.
