"""Find nonnegative character combinations for the permutation metric."""

import json
from fractions import Fraction
from functools import cache
from math import lcm
from pathlib import Path

from scipy.optimize import linprog


def shapes(n, limit):
    if not n:
        yield ()
    for a in range(min(n, limit), 0, -1):
        for rest in shapes(n - a, a):
            yield (a,) + rest


@cache
def rim(lam, cycles):
    if not cycles:
        return int(not lam)
    # Move a bead down by a cycle length. Its crossings give the leg length.
    k = cycles[0]
    b = [x + len(lam) - 1 - i for i, x in enumerate(lam)]
    ans = 0
    for i, x in enumerate(b):
        if x < k or x - k in b:
            continue
        short = b[:i] + [x - k] + b[i + 1 :]
        short.sort(reverse=True)
        sign = (-1) ** (short.index(x - k) - i)
        nxt = tuple(y + i + 1 - len(b) for i, y in enumerate(short) if y + i + 1 > len(b))
        ans += sign * rim(nxt, cycles[1:])
    return ans


def main():
    out = []
    for n in range(6, 21):
        parts = list(shapes(n, n))
        ds = range(4, n + 1) if n <= 10 else range(n - 2, n + 1)
        for d in ds:
            rows = [p for p in parts if p != (n,) and (n <= 10 or p[0] >= d - 1)]
            classes = [t for t in parts if t.count(1) <= n - d]
            system = [[rim(p, t) for p in rows] for t in classes]
            dim = [rim(p, (1,) * n) for p in rows]
            sol = linprog(dim, system, [-1] * len(system), method="highs-ds")
            if not sol.success:
                raise ValueError(sol.message)
            q = [Fraction(float(t)).limit_denominator(10**6) for t in sol.x]
            if any(sum(x * y for x, y in zip(row, q)) > -1 for row in system):
                raise ValueError((n, d, q))
            den = lcm(*(v.denominator for v in q))
            coeff = [[p, int(z * den)] for p, z in zip(rows, q) if z]
            value = den + sum(int(z * den) * m for m, z in zip(dim, q))
            out.append(dict(n=n, d=d, constant=den, terms=coeff, upper=value // den))
            print(n, d, value // den)
    Path("certificates/characters.json").write_text(json.dumps(out, indent=None) + "\n")


if __name__ == "__main__":
    main()
