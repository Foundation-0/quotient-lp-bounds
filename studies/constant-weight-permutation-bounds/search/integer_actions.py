"""Search integer moment cuts on ordered block partitions, optionally oriented."""

from itertools import product
from collections import Counter
from math import factorial, prod
from functools import cache
import json
from pathlib import Path

import numpy as np
from scipy.optimize import linprog
from character_lp import shapes, rim


@cache
def value(shape, cycles, signs):
    if not cycles:
        return 1
    k, *tail = cycles
    v = 0
    for i, b in enumerate(shape):
        if b >= k:
            parts = list(shape)
            parts[i] -= k
            v += (-1) ** ((k - 1) * signs[i]) * value(tuple(parts), tuple(tail), signs)
    return v


def find(n, d, u):
    P = list(shapes(n, n))
    classes = [(1,) * n] + [c for c in P if c.count(1) <= n - d]
    labels = []
    rows = []
    for shape in P:
        if shape != (n,):
            rows.append([rim(shape, c) for c in classes])
            labels.append(["chi", shape])
    num = len(rows)
    for shape in P:
        blocks = Counter(b for b in shape if b >= 2)
        for choice in product(*(range(t + 1) for t in blocks.values())):
            signed = Counter(dict(zip(blocks, choice)))
            signs = []
            for b in shape:
                signs.append(int(signed[b] > 0))
                signed[b] -= 1
            R = factorial(n) // prod(factorial(b) for b in shape) * (1 + int(any(signs)))
            if R > u or R < 2:
                continue
            row = [value(shape, c, (0,) * len(shape)) for c in classes]
            if any(signs):
                row = [x + value(shape, c, tuple(signs)) for x, c in zip(row, classes)]
            rows.append(row)
            labels.append(["act", shape, signs])
    mat = np.array(rows, dtype=float).T
    sizes = mat[0, num:]

    def run(M):
        h = M // sizes
        a = mat.copy()
        a[:, num:] += (h * (h + 1) * sizes / M - (2 * h + 1)) * sizes / M
        result = linprog(
            a[0], a[1:], -np.ones(len(classes) - 1), bounds=(0, 100000), method="highs-ds"
        )
        if result.success and 1 + result.fun < M - 1e-5:
            return dict(
                n=n,
                d=d,
                upper=M - 1,
                constant=10**20,
                terms=[
                    labels[i] + [round(10**20 * float(x))]
                    for i, x in enumerate(result.x)
                    if x > 1e-13
                ],
            )

    lo = 1
    hi = u
    ans = run(hi)
    if not ans:
        return
    while hi - lo > 1:
        m = (hi + lo) // 2
        a = run(m)
        if a:
            ans = a
            hi = m
        else:
            lo = m
    print(n, d, u, ans["upper"], len(ans["terms"]), flush=True)
    return ans


if __name__ == "__main__":
    results = []
    for doc in json.loads(Path("certificates/characters.json").read_bytes()):
        n, d = doc["n"], doc["d"]
        if n <= 10 and d < n - 2:
            test = find(n, d, doc["upper"])
            if test:
                results.append(test)
    # Smith and Montemanni, Table 2, in decreasing order of d.
    for n, d, cap in [
        (12, 7, 361396),
        (13, 8, 879493),
        (13, 7, 4163390),
        (13, 6, 21621600),
        (14, 9, 2162160),
        (14, 8, 12312902),
        (14, 7, 58287460),
        (14, 6, 302702400),
    ]:
        result = find(n, d, cap)
        if result is not None:
            # The last floating point optimum failed exact separation at
            # 255354718. The same coefficients exclude size 255354719.
            if (n, d) == (14, 6):
                result["upper"] = max(result["upper"], 255354718)
            results.append(result)
        value.cache_clear()
    Path("certificates/actions.json").write_text(json.dumps(results) + "\n")
