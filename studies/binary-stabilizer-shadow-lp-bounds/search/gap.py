"""Exact feasible points of the unsplit shadow LP and short separators."""

from cone import globalrows, sep, linprog, np
import json, math
from fractions import Fraction as Q
from pathlib import Path


def solve(A, b):
    n = len(b)
    B = [[Q(x) for x in row + [t]] for row, t in zip(A, b)]
    for i in range(n):
        j = next(k for k in range(i, n) if B[k][i])
        B[i], B[j] = B[j], B[i]
        B[i] = [x / B[i][i] for x in B[i]]
        for j in range(n):
            if i != j:
                B[j] = [z - B[j][i] * x for x, z in zip(B[i], B[j])]
    return [row[-1] for row in B]


def gap(n, r, d):
    R, F = globalrows(n, r, d, "G", None, n - d + 1)
    for a in range(12):
        eq = ["b" + str(j) for j in range(d)]
        ge = ["s" + str(j) for j in range(d + 3)] + [
            "b" + str(j) for j in range(d, d + 3)
        ]

        def rows(keys):
            T = np.array([R[key] for key in keys], float)
            T = T / np.maximum(1, abs(T).max(axis=1))[:, None]
            return T[:, d:], -T[:, 0]

        U, h = rows(ge)
        c = np.random.default_rng(a).normal(size=n - d + 1)
        z = linprog(c, -U, -h, *rows(eq), options=dict(threads=1, presolve=False))
        if z.status:
            continue
        X = [i for i, y in enumerate(z.x, d) if y > 1e-7]
        Y = eq + [q for q, t in zip(ge, z.ineqlin.marginals) if t < -1e-7]
        if len(X) != len(Y):
            continue
        x = solve([[R[q][i] for i in X] for q in Y], [-R[q][0] for q in Y])
        a = dict(zip([0] + X, [Q(1)] + x))
        v = {q: sum(t * R[q][i] for i, t in a.items()) for q in R}
        if (
            min(x) < 0
            or min(v.values()) < 0
            or any(v[q] for q in F)
            or not 0 < v["s0"] < 1 << r
        ):
            continue
        den = math.lcm(*(y.denominator for y in x))
        return [
            n,
            r,
            d,
            {i: int(q * den) for i, q in a.items()},
            sep(n, r, d, list(range(2, n + 1, 2)), "E"),
            sep(n, r, d, list(range(1, n + 1)), "M"),
        ]


out = [gap(58, 14, 5), gap(75, 21, 7)]
print(out)
Path("certificates/gap.json").write_text(json.dumps(out) + "\n")
