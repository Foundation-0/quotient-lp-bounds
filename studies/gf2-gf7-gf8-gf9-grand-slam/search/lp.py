"""Exact lift of proposed LP bases, generalized from earlier work.
Use one field per Python process. Run from repository root."""

import os

for name in (
    "OPENBLAS_NUM_THREADS",
    "OMP_NUM_THREADS",
    "MKL_NUM_THREADS",
    "BLIS_NUM_THREADS",
    "NUMEXPR_NUM_THREADS",
):
    os.environ[name] = "1"
os.environ["CUDA_VISIBLE_DEVICES"] = ""
import csv, gzip, itertools, json, math, re, sys, warnings
from functools import cache, lru_cache
from math import comb, gcd
from pathlib import Path
from flint import fmpz_mat
import numpy as np
from scipy.optimize import linprog, OptimizeWarning

warnings.filterwarnings(
    "ignore",
    category=OptimizeWarning,
    message="Unrecognized options detected.*threads.*",
)


def setup(field):
    global q, D, N
    q = field
    N = {2: 256, 7: 100, 8: 130, 9: 130}[q]
    D = {
        (int(n), int(k)): (int(l), int(u))
        for n, k, l, u in list(csv.reader(open(f"data/gf{q}.csv")))[1:]
    }


def dim(n, d, side=1):
    return max(k for k in range(1, n + 1) if D[n, k][side] >= d)


def gaps():
    for n in range(129 if q == 2 else 1, N + 1):
        for d in range(1, n + 1):
            k = dim(n, d)
            if dim(n, d, 0) < k:
                yield n, k, d


def g(k, d):
    s = 0
    while k > 0:
        s += d
        d = (d + q - 1) // q
        k -= 1
    return s


@lru_cache(4)
def K(n):
    rows = [[1] * (n + 1), [(q - 1) * n - q * i for i in range(n + 1)]]
    for j in range(1, n):
        rows.append(
            [
                ((a - (q - 2) * j) * b - (q - 1) * (n - j + 1) * c) // (j + 1)
                for a, b, c in zip(rows[1], rows[-1], rows[-2])
            ]
        )
    return rows


@lru_cache(3)
def scale(n):
    mat = np.array(K(n), float)
    s = np.sqrt(mat[:, 0])
    h = q ** (n / 2)
    return mat * s[None, :] / s[:, None] / h, s, s / h


def getbasis(n, k, d, ex=(), b=0, flip=None, fac=1, skip=0, method="highs", tol=1e-9):
    P, s, c = scale(n)
    z = [*range(1, d), *ex]
    x = [i for i in range(d, n + 1) if i not in ex]
    if q == 2 and d % 2 == 0:
        return evenbasis(n, k, d, ex, flip, fac, skip, method, tol)
    if flip is None:
        flip = 2 * k > n
    if flip:  # Minimize dual size with prescribed transform zeros.
        y = list(range(max(b, skip) + 1, n + 1))
        eq = z
        ineq = x
        rhs = s / float(q ** (n - k)) * fac
        sign = 1
    else:
        y = x
        eq = list(range(1, b + 1))
        ineq = list(range(max(b, skip) + 1, n + 1))
        rhs = s / float(q**k) * fac
        sign = -1
    ineq = [i for i in ineq if rhs[i] < 1e7 * fac]
    mat = P[:, y]
    res = linprog(
        sign * c[y],
        -mat[ineq],
        rhs[ineq],
        mat[eq] if eq else None,
        -rhs[eq] if eq else None,
        method=method,
        options=dict(
            threads=1,
            maxiter=5000,
            primal_feasibility_tolerance=tol,
            dual_feasibility_tolerance=tol,
            presolve=False,
        ),
    )
    if res.fun is None:
        return None
    act = {i for i, t in zip(ineq, res.ineqlin.marginals) if t < 0}
    basic = {i for i, t in zip(y, res.x) if t > 0}
    if flip:
        X = [i for i in x if i not in act]
        Y = [j for j in range(1, n + 1) if j not in basic]
    else:
        X = sorted(basic)
        Y = sorted(act | set(eq))
    return (
        X,
        Y,
        (1 / (res.fun / fac + 1 / q ** (n - k)) if flip else 1 / q**k - res.fun / fac),
    )


def exact(n, k, d, ex, b, X, Y, onlydual=False):
    if len(X) != len(Y) or not X:
        return "mismatch"
    mat = K(n)
    reverse = 2 * len(X) > n and q != 2
    if reverse:
        I = [i for i in range(1, n + 1) if i not in X]
        J = [j for j in range(1, n + 1) if j not in Y]
    else:
        I = Y
        J = X
    try:
        U = fmpz_mat([[mat[i][j] for j in J] for i in I])
        a = U.solve(fmpz_mat([[-mat[i][0]] for i in I]))
        v = U.transpose().solve(fmpz_mat([[-1] for j in J]))
    except ZeroDivisionError:
        return "singular"

    def nums(vec, idx):
        den = math.lcm(*(int(t.denominator) for t in vec.entries()))
        return {i: int(t * den) for i, t in zip(idx, vec.entries()) if t}, den

    a, ad = nums(a, J)
    v, vd = nums(v, I)
    if reverse:
        ad2 = ad + sum(a.values())
        vd2 = vd + sum(mat[i][0] * t for i, t in v.items())
        if min(ad2, vd2) <= 0:
            return "negden"
        v, a = (
            {j: vd + sum(mat[i][j] * t for i, t in v.items()) for j in Y},
            {i: ad * mat[i][0] + sum(mat[i][j] * t for j, t in a.items()) for i in X},
        )
        ad, vd = ad2, vd2
    t = vd + sum(mat[j][0] * u for j, u in v.items())
    if (ad + sum(a.values())) * vd != ad * t:
        raise ArithmeticError
    if any(p < 0 and j > b for j, p in v.items()):
        return "v"
    if any(
        vd + sum(mat[j][i] * p for j, p in v.items()) > 0
        for i in range(d, n + 1)
        if i not in X and i not in ex and (q != 2 or d % 2 or i % 2 == 0)
    ):
        return "slack"
    if not onlydual:
        if min(a.values()) < 0:
            return "a"
        if any(
            ad * mat[j][0] + sum(mat[j][i] * p for i, p in a.items()) < 0
            for j in range(1, n + 1)
            if j not in Y
        ):
            return "primal"
    return t, vd, a, ad, v


def lift(n, k, d, ex=(), b=0):
    seen = set()
    for flip, fac, skip in [
        (None, 1, 0),
        (True, 1, n // 6),
        (True, 1, n // 4),
        (False, 1000, 0),
        (False, 0.01, 0),
        (True, 100, n // 5),
        (False, 0.1, 0),
        (False, 1, 0),
        (True, 1, 0),
        (False, 100, 0),
    ]:
        if flip is True and k * 5 < n * 2:
            continue
        r = getbasis(n, k, d, ex, b, flip, fac, skip)
        if not r:
            continue
        X, Y = r[:2]
        sig = (tuple(X), tuple(Y))
        if sig in seen:
            continue
        seen.add(sig)
        if len(X) + 1 == len(Y):
            for j in Y:
                z = exact(n, k, d, ex, b, X, [t for t in Y if t != j])
                if not isinstance(z, str):
                    return z
        elif len(X) == len(Y) + 1:
            for i in X:
                z = exact(n, k, d, ex, b, [t for t in X if t != i], Y)
                if not isinstance(z, str):
                    return z
        else:
            z = exact(n, k, d, ex, b, X, Y)
            if not isinstance(z, str):
                return z
    return None


def run():
    setup(int(sys.argv[1]))
    out = Path(sys.argv[2])
    import subprocess

    lengths = {}
    for n, k, d in gaps():
        lengths.setdefault(n, {})[d] = k
    with (out / f"base{q}.jsonl").open("w") as f:
        for n, ds in lengths.items():
            proposals = {}
            # Use continuation before HiGHS on the nonary grid, and skip
            # HiGHS where its dual simplex took an excessive number of steps.
            if q == 9 or q == 8 and n >= 124:
                cutoff = q == 8 or n >= 123
                solver = "precise" if cutoff else "advance"
                cmd = [
                    str(out.resolve() / solver),
                    str(q),
                    str(n),
                    str(min(ds)),
                    str(max(ds)),
                ]
                if q == 8:
                    cmd.append("conservative")
                res = subprocess.run(cmd, text=True, stdout=subprocess.PIPE)
                for line in res.stdout.splitlines():
                    header, x, y = line.split(":")
                    d = int(header.split()[0])
                    if d in ds:
                        a = exact(
                            n,
                            ds[d],
                            d,
                            [],
                            0,
                            sorted(map(int, x.split())),
                            sorted(map(int, y.split())),
                        )
                        if not isinstance(a, str):
                            proposals[d] = a
            successes = 0
            for d, k in ds.items():
                t = (n + 1, k, d + 1) if q == 2 and d % 2 else (n, k, d)
                a = proposals.get(d)
                if a is None and not (q == 8 and n >= 124 or q == 9 and n >= 123):
                    a = lift(*t)
                successes += bool(a)
                print(json.dumps([n, k, d, a], separators=(",", ":")), file=f)
            print(q, n, len(ds), successes, flush=True)


def evenbasis(n, k, d, ex, flip, fac, skip, method, tol):
    P, s, c = scale(n)
    x = [i for i in range(d, n + 1, 2) if i not in ex]
    y = list(range(1, n // 2 + 1))
    if flip is None:
        flip = 2 * k > n
    options = dict(
        threads=1,
        primal_feasibility_tolerance=tol,
        dual_feasibility_tolerance=tol,
        presolve=False,
    )
    if flip:
        y1 = y[skip:]
        mat = P[:, y1] * np.array([2 if 2 * j < n else 1 for j in y1])
        z = [*range(2, d, 2), *ex]
        rhs = s / 2 ** (n - k) * fac * 2
        xs = [i for i in x if rhs[i] < 1e7 * fac]
        res = linprog(
            mat[0], -mat[xs], rhs[xs], mat[z], -rhs[z], method=method, options=options
        )
        if res.fun is None:
            return
        act = {i for i, t in zip(xs, res.ineqlin.marginals) if t < 0}
        basic = {i for i, t in zip(y1, res.x) if t > 0}
        return [i for i in x if i not in act], [j for j in y if j not in basic]
    rhs = s / 2**k * fac
    y1 = [j for j in y if rhs[j] < fac * 1e7]
    res = linprog(-c[x], -P[y1][:, x], rhs[y1], method=method, options=options)
    if res.fun is not None:
        return [i for i, t in zip(x, res.x) if t > 0], [
            i for i, t in zip(y1, res.ineqlin.marginals) if t < 0
        ]


if __name__ == "__main__":
    run()
