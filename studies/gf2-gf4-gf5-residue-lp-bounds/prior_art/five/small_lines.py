"""Small GF(5) codes and standalone integer check of all 16 search records."""

from itertools import combinations, product
from collections import Counter
from math import comb
from pathlib import Path
from functools import cache
import json


def check(condition):
    if not condition:
        raise SystemExit("quinary line test failed")


def codes(n, k):
    for piv in combinations(range(n), k):
        idx = [
            (row, col)
            for row, x in enumerate(piv)
            for col in range(x + 1, n)
            if col not in piv
        ]
        for vals in product(range(5), repeat=len(idx)):
            G = [[int(x == j) for j in range(n)] for x in piv]
            for (i, j), v in zip(idx, vals):
                G[i][j] = v
            yield G


def norm(y):
    inv = pow(next(t for t in y if t), -1, 5)
    return tuple((v * inv) % 5 for v in y)


def test(G, n, k):
    col = list(zip(*G))
    words = {
        x: sum(sum(v * z for v, z in zip(x, y)) % 5 != 0 for y in col)
        for x in product(range(5), repeat=k)
        if any(x)
    }
    counts = Counter(words.values())
    check(all(t % 4 == 0 for t in counts.values()))
    check(0 not in counts and sum(counts.values()) == 5**k - 1)
    proj = {a: v for a, v in words.items() if norm(a) == a}
    check(all(4 * sum(w == i for w in proj.values()) == c for i, c in counts.items()))
    lines = 0
    for anchor, w in proj.items():
        others = set(proj) - {anchor}
        grouped = Counter()
        while others:
            y = next(iter(others))
            line = {
                norm([(v + t * z) % 5 for v, z in zip(y, anchor)]) for t in range(5)
            }
            check(len(line) == 5 and line <= others)
            check((w + sum(proj[x] for x in line)) % 5 == 0)
            others -= line
            grouped.update(proj[x] for x in line)
            lines += 1
        grouped[w] += 1
        check(all(4 * grouped[t] == counts[t] for t in counts))
    check(16 * lines == (5**k - 1) * (5 ** (k - 1) - 1))
    return lines


@cache
def coefficient(n, i, j):
    # coefficient of z^i in (1+4z)^(n-j) (1-z)^j
    return sum(
        (-1) ** t * comb(j, t) * 4 ** (i - t) * comb(n - j, i - t) for t in range(i + 1)
    )


def bad(x):
    raise SystemExit("bad number " + x)


def unique(items):
    r = dict(items)
    check(len(r) == len(items))
    return r


def validate(n, k, d, entry):
    label, side, rays = entry
    check(label == "line5" and side in ("A", "B"))
    check(
        all(type(t) is int for t in (n, k, d))
        and 2 <= k <= n - 2
        and 1 <= d <= n <= 130
    )
    m = 5 ** (k if side == "A" else n - k)
    lower = 1 if side == "B" else d
    costs = []
    for p, raw in rays:
        check(type(p) is list and len(p) == 5 and type(raw) is dict)
        check(all(type(t) is int for t in p + list(raw.values())))
        for key, v in raw.items():
            check(key.isdigit() and str(int(key)) == key and 1 <= int(key) <= n)
            check(v > 0 or side == "B" and int(key) < d and v < 0)
        H = [
            sum(v * coefficient(n, int(key), j) for key, v in raw.items())
            for j in range(n + 1)
        ]
        cost = [H[0] + (m - 1) * (H[j] + p[j % 5]) for j in range(n + 1)]
        costs.append((p, cost))
    for size in range(1, 6):
        for S in combinations(range(5), size):
            # Minimize signed sum over five residues by a shortest path recurrence.
            excluded = False
            support = [j for j in range(lower, n + 1) if j % 5 in S]
            if set(j % 5 for j in support) != set(S):
                continue
            for p, cost in costs:
                sums = {0: 0}
                for _ in range(5):
                    nxt = {}
                    for a, t in sums.items():
                        for b in S:
                            key = (a + b) % 5
                            nxt[key] = min(nxt.get(key, t + p[b]), t + p[b])
                    sums = nxt
                if any(
                    (-b) % 5 not in sums
                    or 4 * p[b] + (m // 5 - 1) * sums[(-b) % 5]
                    > max(cost[j] for j in support)
                    for b in S
                ):
                    excluded = True
                    break
            check(excluded)


def records():
    seen = set()
    path = Path(__file__).resolve().with_name("qr.jsonl")
    for line in path.read_text().splitlines():
        n, k, d, entry = json.loads(
            line, parse_float=bad, parse_constant=bad, object_pairs_hook=unique
        )
        validate(n, k, d, entry)
        check((n, k, d) not in seen)
        seen.add((n, k, d))
    check(len(seen) == 16)
    print("All GF(5) line search certificates checked", len(seen))


if __name__ == "__main__":
    total = 0
    lines = 0
    for n in range(1, 5):
        for k in range(1, n + 1):
            for G in codes(n, k):
                lines += test(G, n, k)
                total += 1
    print("Nontrivial GF(5) subspaces", total, "point-line incidences", lines)
    records()
