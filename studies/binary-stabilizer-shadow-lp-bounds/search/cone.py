"""Search only. Floating separation, then integral column tests."""

import os

for v in [
    "OPENBLAS_NUM_THREADS",
    "MKL_NUM_THREADS",
    "OMP_NUM_THREADS",
    "BLIS_NUM_THREADS",
]:
    os.environ[v] = "1"
import math, warnings
from functools import lru_cache
import numpy as np
from scipy.optimize import linprog, OptimizeWarning

warnings.filterwarnings("ignore", category=OptimizeWarning)
D = {
    (n, k): (l, h)
    for n, k, l, h in (
        map(int, r.split(",")) for r in open("data/grassl.csv").readlines()[1:]
    )
}


@lru_cache(28)
def K(n):
    r = [[1] * (n + 1), [3 * n - 4 * i for i in range(n + 1)]]
    for j in range(1, n):
        r.append(
            [
                ((v - 2 * j) * a - 3 * (n - j + 1) * b) // (j + 1)
                for v, a, b in zip(r[1], r[-1], r[-2])
            ]
        )
    return r


def lp(c, A, b, bounds):
    return linprog(
        c,
        A_ub=A,
        b_ub=b,
        bounds=bounds,
        method="highs-ds",
        options=dict(
            threads=1,
            presolve=False,
            dual_feasibility_tolerance=1e-9,
            primal_feasibility_tolerance=1e-9,
        ),
    )


def isolate(rows, free, X, base, scale, n=0):
    # Columns i in X, point mass base. base + scale nonnegative atoms.
    if not X:
        return None
    labels = list(rows)
    mat = np.array([rows[q] for q in labels], float)
    H = mat[:, X] + sum(mat[:, i] for i in base)[:, None] / scale
    div = np.maximum(abs(H).max(axis=1), 1e-100)
    if n:
        div = np.array(
            [
                math.sqrt(K(n)[int(q[1:])][0])
                if q[0] in "bs"
                else 1 / scale
                if q == "imp"
                else 1
                for q in labels
            ]
        )
    G = H / div[:, None]
    if n:
        G = G / np.maximum(abs(G).max(axis=0), 1)
    res = lp(
        np.ones(2 * len(labels)),
        np.c_[G.T, -G.T],
        -np.ones(len(X)),
        [(0, None)] * len(labels) + [(0, None if t in free else 0) for t in labels],
    )
    if res.status:
        return None
    y = (res.x[: len(labels)] - res.x[len(labels) :]) / div
    for bits in [12, 20, 30, 45, 80, 130, 200]:
        v = {q: round(t * 2**bits / max(abs(y))) for q, t in zip(labels, y) if t}
        v = {q: t for q, t in v.items() if t}

        def f(i):
            return sum(t * rows[q][i] for q, t in v.items())

        b = sum(f(i) for i in base)
        if all(b + scale * f(i) < 0 for i in X):
            return v
    return None


def globalrows(n, r, d, typ, h=None, extra=2):
    M = 1 << r
    R = {}
    free = set()
    for j in range(min(n + 1, d + extra)):
        key = "b" + str(j)
        R[key] = [a - M * (i == j) for i, a in enumerate(K(n)[j])]
        if j < d:
            free.add(key)
    if typ != "E":
        for j in range(min(n + 1, d + extra)):
            key = "s" + str(j)
            R[key] = [
                (-1) ** i * a - M * (i == 0 and j == h) for i, a in enumerate(K(n)[j])
            ]
            if (j == 0 and typ == "M") or (
                h != None and j < (d - h if h >= 0 else (d + 1) // 2)
            ):
                free.add(key)
        if h == -1 and d % 2 == 0:
            j = d // 2
            R["pack"] = [
                M * (n // j) * (i == 0) - a for i, a in enumerate(R["s" + str(j)])
            ]
    return R, free


def glob(n, r, d, typ, h, X, step=1, extra=2):
    R, free = globalrows(n, r, d, typ, h, extra)
    M = 1 << r
    path = []

    def attempt(i):
        b = [0] + [i] * step if i else [0]
        return isolate(R, free, X, b, M - len(b))

    while True:
        v = attempt(0)
        if v:
            return path + [[0, v]], True
        found = False
        for i in list(X):
            v = attempt(i)
            if v:
                path.append([i, v])
                X.remove(i)
                found = True
        if not found:
            return path, False


def holes(n, r, d, X):
    # Free f coordinates plus a radius-t ball on the remaining N.
    # Choose f zero positions of a word if possible.
    keep = []
    for i in X:
        for f in range(min(n - i, d - 1) + 1):
            size = sum(K(n - f)[j][0] for j in range((d - 1 - f) // 2 + 1))
            bias = sum(K(n - f)[j][i] for j in range((d - 1 - f) // 2 + 1))
            if 4**f * (size + abs(bias)) > 1 << r:
                break
        else:
            keep.append(i)
    return keep


def impurity(n, r, d, t="G", extra=2):
    R, F = globalrows(n, r, d, t, None, extra)
    M = 1 << r
    R["imp"] = [-1] + [int(i < d) for i in range(1, n + 1)]
    return isolate(
        R, F, list(range(2 if t == "E" else 1, n + 1, 2 if t == "E" else 1)), [0], M - 1
    )


def sep(n, r, d, X, t="G", h=None):
    R, F = globalrows(n, r, d, t, h, 2)
    return isolate(R, F, X, [0], (1 << r) - 1)
