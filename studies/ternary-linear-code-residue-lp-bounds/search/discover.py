"""Replay discovery on the pinned ternary table.

Run from the project root, giving a fresh directory as the only argument.
All floating calculations are proposals. Never use this search as the verifier.
"""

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
data = Path("prior_art/grassl/gf3.html").read_text()
D = {}
for n, k, v in re.findall(r'BKLC.php\?q=3&n=(\d+)&k=(\d+)">([^<]*)<', data):
    v = list(map(int, v.split("-")))
    D[int(n), int(k)] = (v[0], v[-1])
if len(D) != 29646:
    raise ValueError(len(D))


def dim(n, d, i=1):
    return max((k for k in range(1, n + 1) if D[n, k][i] >= d), default=0)


def gaps():
    for n in range(20, 121):
        for d in range(8, min(n, 70) + 1):
            k = dim(n, d)
            if k > dim(n, d, 0):
                yield n, k, d


def g(k, d):
    s = 0
    while k > 0:
        s += d
        d = (d + 2) // 3
        k -= 1
    return s


@lru_cache(4)
def K(n):
    rows = [[1] * (n + 1), [2 * n - 3 * i for i in range(n + 1)]]
    for j in range(1, n):
        rows.append(
            [
                ((a - j) * b - 2 * (n - j + 1) * c) // (j + 1)
                for a, b, c in zip(rows[1], rows[-1], rows[-2])
            ]
        )
    return rows


@lru_cache(3)
def scale(n):
    mat = np.array(K(n), float)
    s = np.sqrt(mat[:, 0])
    h = 3 ** (n / 2)
    return mat * s[None, :] / s[:, None] / h, s, s / h


def getbasis(n, k, d, ex=(), b=0, flip=None, fac=1, skip=0, method="highs", tol=1e-9):
    P, s, c = scale(n)
    z = [*range(1, d), *ex]
    x = [i for i in range(d, n + 1) if i not in ex]
    if flip is None:
        flip = 2 * k > n
    if flip:  # Minimize dual size with prescribed transform zeros.
        y = list(range(max(b, skip) + 1, n + 1))
        eq = z
        ineq = x
        rhs = s / float(3 ** (n - k)) * fac
        sign = 1
    else:
        y = x
        eq = list(range(1, b + 1))
        ineq = list(range(max(b, skip) + 1, n + 1))
        rhs = s / float(3**k) * fac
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
        (1 / (res.fun / fac + 1 / 3 ** (n - k)) if flip else 1 / 3**k - res.fun / fac),
    )


def exact(n, k, d, ex, b, X, Y, onlydual=False):
    if len(X) != len(Y) or not X:
        return "mismatch"
    mat = K(n)
    reverse = 2 * len(X) > n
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
        if i not in X and i not in ex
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


def repair(n, k, d, ex=(), b=0):
    for flip, fac, method, tol in [(False, 1, "highs", 1e-9)] + list(
        itertools.product(
            (False, True),
            (1, 1e3, 0.1, 10, 0.01, 0.001, 100, 1e4),
            ("highs-ipm", "highs-ds"),
            (1e-8, 1e-7, 1e-10, 1e-9),
        )
    ):
        r = getbasis(n, k, d, ex, b, flip, fac, 0, method, tol)
        if not r:
            continue
        X, Y = r[:2]
        if 0 < len(Y) - len(X) <= 2 and len(Y) < 13:
            li = [i for i in range(d, n + 1) if i not in X and i not in ex]
            for u in itertools.combinations(li, len(Y) - len(X)):
                z = exact(n, k, d, ex, b, X + list(u), Y)
                if not isinstance(z, str):
                    return z
        z = exact(n, k, d, ex, b, X, Y)
        if not isinstance(z, str):
            return z


def ranks(k, n):
    for r in range(max(0, 2 * k - n), k + 1):
        t = 3 ** (k - 1)
        for s in [1, -1] if r else [1]:
            if r % 2:
                u = s * 3 ** (k - (r + 1) // 2)
                yield r, s, (t, t + u, t - u)
            else:
                u = s * 3 ** (k - 1 - r // 2)
                yield r, s, (t + 2 * u, t - u, t - u)


def ray(n, k, d, R, lo=1, hi=None):
    if hi is None:
        hi = n
    T = 3 ** (n - k)
    mat = K(n)
    s = scale(n)[1]
    P = [
        [int(j % 3 == a) for a in range(3)] + [mat[i][j] / s[i] for i in range(1, d)]
        for j in range(lo, hi + 1)
    ]
    cost = [(R[0] - 1) / T, R[1] / T, R[2] / T] + [-s[i] / T for i in range(1, d)]
    result = linprog(
        cost,
        -np.array(P),
        np.zeros(len(P)),
        bounds=(-1, 1),
        options={
            "threads": 1,
            "dual_feasibility_tolerance": 1e-9,
            "primal_feasibility_tolerance": 1e-9,
        },
    )
    if result.fun is None or result.fun >= 0:
        return

    def primitive(w):
        h = gcd(*w)
        if not h:
            return
        w = [x // h for x in w]
        u = [sum(c * mat[i][j] for i, c in enumerate(w, 1)) for j in range(n + 1)]
        p = [-min(u[j] for j in range(lo, hi + 1) if j % 3 == a) for a in (0, 1, 2)]
        val = p[0] + u[0]
        if val > sum(x * y for x, y in zip(R, p)) and val > 0:
            return p, w, val

    J = [j for j, t in enumerate(result.ineqlin.marginals, lo) if t < 0]
    if len(J) == d + 1:
        H = fmpz_mat(
            [
                [int(j % 3 == a) for a in range(3)] + [mat[i][j] for i in range(1, d)]
                for j in J
            ]
        )
        U, nu = H.nullspace()
        if nu == 1:
            z = [int(U[i, 0]) for i in range(3, d + 2)]
            r = primitive(z) or primitive([-x for x in z])
            if r:
                return r
    for prec in (8, 14, 25, 45):
        r = primitive(
            [round(10**prec * x / s[i]) for i, x in enumerate(result.x[3:], 1)]
        )
        if r:
            return r


def prove(n, k, d, lo=1, hi=None):
    out = []
    for r, e, R in reversed(list(ranks(n - k, n))):
        if any(val > sum(x * y for x, y in zip(R, p)) for p, w, val in out):
            continue
        sol = ray(n, k, d, R, lo, hi)
        if not sol:
            return None, (r, e)
        out.append(sol)
    return out, None


def cuts(n, k, d, r, e, R):
    h = n - k
    T = 3**h
    M = K(n)
    for i in range(1, (d - 1) // 2 + 1):
        C = min(M[i][0], 3**r - 1)
        if (r + 1) * i < d:
            C = min(C, comb(r * i, i) * 2**i)
        for a in (0, 1, 2):
            for sign in [1, -1]:
                upper = C * max(sign * (3 * v - T) for v in R)
                row = [
                    sign * ((3 if j % 3 == a else 0) - 1) * v
                    for j, v in enumerate(M[i])
                ]
                yield [i, a, sign], row, upper


def fm(n, k, d, r, e, R):
    T = 3 ** (n - k)
    M = K(n)
    s = scale(n)[1]
    E = [[int(j % 3 == a) for j in range(1, n + 1)] for a in range(3)] + [
        [M[i][j] / s[i] for j in range(1, n + 1)] for i in range(1, d)
    ]
    f = [(R[0] - 1) / T, R[1] / T, R[2] / T] + [-s[i] / T for i in range(1, d)]
    I = []
    b = []
    for (i, a, sign), row, upper in cuts(n, k, d, r, e, R):
        I.append([v / s[i] for v in row[1:]])
        b.append((upper - row[0]) / T / s[i])
    return E, f, I, b


def cap(n, d, r, i):
    u = min(K(n)[i][0], 3**r - 1)
    if (r + 1) * i < d:
        u = min(u, comb(r * i, i) * 2**i)
    return u


def gain(n, k, d, r, R, sol):
    p, w, extra, val = sol
    T = 3 ** (n - k)
    return (
        val
        - sum(q * z for q, z in zip(R, p))
        - sum(
            b * cap(n, d, r, i) * max(s * (3 * z - T) for z in R)
            for i, a, s, b in extra
        )
    )


def pick(n, k, d, r, e, R):
    M = K(n)
    s = scale(n)[1]
    E, f, I, b = fm(n, k, d, r, e, R)
    rows = list(cuts(n, k, d, r, e, R))
    result = linprog(
        f + b,
        -np.array(E + I).T,
        np.zeros(n),
        bounds=[(-1, 1)] * len(f) + [(0, 1)] * len(b),
        method="highs",
        options={
            "threads": 1,
            "dual_feasibility_tolerance": 1e-9,
            "primal_feasibility_tolerance": 1e-9,
        },
    )
    if result.fun is None or result.fun >= 0:
        return None
    for prec in [16, 30, 55, 80]:
        w = [round(10**prec * x / s[i]) for i, x in enumerate(result.x[3 : len(f)], 1)]
        extra = [
            (i, a, sign, round(10**prec * x / s[i]))
            for ((i, a, sign), row, upper), x in zip(rows, result.x[len(f) :])
            if x > 0
        ]
        h = gcd(*w, *(t[-1] for t in extra))
        if not h:
            continue
        w = [x // h for x in w]
        extra = [[i, a, u, c // h] for i, a, u, c in extra if c]
        values = [
            sum(c * M[i][j] for i, c in enumerate(w, 1))
            + sum(c * u * (3 * (j % 3 == a) - 1) * M[i][j] for i, a, u, c in extra)
            for j in range(n + 1)
        ]
        p = [-min(values[j] for j in range(1, n + 1) if j % 3 == a) for a in range(3)]
        sol = p, w, extra, p[0] + values[0]
        if sol[-1] > 0 and gain(n, k, d, r, R, sol) > 0:
            return sol


def four(n, k, d):
    out = []
    for r, e, R in reversed(list(ranks(n - k, n))):
        if any(gain(n, k, d, r, R, sol) > 0 for sol in out):
            continue
        sol = pick(n, k, d, r, e, R)
        if not sol:
            return None, (r, e)
        out.append(sol)
    return out, None


@lru_cache(None)
def maxcount(n, d, r, i):
    # constant-weight packing per image, iterated shortening on coordinate with prescribed sign
    bound = 1
    for j in range((d + 1) // 2, i + 1):
        bound = 2 * (n - i + j) * bound // j
    m = min(K(n)[i][0], (3**r - 1) * bound)
    if (r + 1) * i < d:
        m = min(m, sum(2**t * comb(r, t) for t in range(1, i + 1)))
    return m


def improved(n, k, d, r, e, R):
    h = n - k
    T = 3**h
    s = scale(n)[1]
    M = K(n)
    E = [[int(j % 3 == a) for j in range(1, n + 1)] for a in range(3)] + [
        [M[i][j] / s[i] for j in range(1, n + 1)] for i in range(1, d)
    ]
    f = [(R[0] - 1) / T, R[1] / T, R[2] / T] + [-s[i] / T for i in range(1, d)]
    # signed aggregate per residue class, triangle bound by combining rotated phases
    orders = [
        i
        for i in range(1, d)
        if maxcount(n, d, r, i) * max(abs(3 * z - T) for z in R) < 30 * T * s[i]
    ]
    I = []
    b = []
    tags = []
    for i in orders:
        for a in range(3):
            for u in [-1, 1]:
                I.append(
                    [
                        u * (3 * int(j % 3 == a) - 1) * M[i][j] / s[i]
                        for j in range(1, n + 1)
                    ]
                )
                b.append(
                    (
                        maxcount(n, d, r, i) * max(u * (3 * z - T) for z in R)
                        - u * (3 * (a == 0) - 1) * M[i][0]
                    )
                    / T
                    / s[i]
                )
                tags.append((i, a, u))
    result = linprog(
        f + b,
        -np.array(E + I).T,
        np.zeros(n),
        bounds=[(-1, 1)] * len(f) + [(0, 1)] * len(b),
        method="highs",
        options={
            "threads": 1,
            "dual_feasibility_tolerance": 1e-9,
            "primal_feasibility_tolerance": 1e-9,
        },
    )
    if result.fun is None or result.fun >= 0:
        return
    for prec in [17, 30, 50, 70]:
        w = [round(10**prec * x / s[i]) for i, x in enumerate(result.x[3 : len(f)], 1)]
        L = [
            [i, a, u, round(10**prec * x / s[i])]
            for (i, a, u), x in zip(tags, result.x[len(f) :])
            if x > 0
        ]
        L = [z for z in L if z[-1] > 0]
        vals = [
            sum(c * M[i][j] for i, c in enumerate(w, 1))
            + sum(c * u * (3 * (j % 3 == a) - 1) * M[i][j] for i, a, u, c in L)
            for j in range(n + 1)
        ]
        p = [-min(vals[j] for j in range(1, n + 1) if j % 3 == a) for a in range(3)]
        sol = p, w, L, p[0] + vals[0]
        if sol[-1] > 0 and margin(n, k, d, r, R, sol) > 0:
            return sol


def margin(n, k, d, r, R, sol):
    p, w, L, v = sol
    return (
        v
        - sum(x * y for x, y in zip(p, R))
        - sum(
            c * maxcount(n, d, r, i) * max(u * (3 * z - 3 ** (n - k)) for z in R)
            for i, a, u, c in L
        )
    )


def imp(n, k, d):
    out = []
    for r, e, R in reversed(list(ranks(n - k, n))):
        if any(margin(n, k, d, r, R, sol) > 0 for sol in out):
            continue
        sol = improved(n, k, d, r, e, R)
        if not sol:
            return None, (r, e)
        out.append(sol)
    return out, None


leaves = {}


def sphere(n, d):
    return sum((1 << i) * math.comb(n, i) for i in range((d + 1) // 2))


@cache
def attempt(n, k, d):
    if d < 1 or k < 1:
        return False
    if n < g(k, d):
        return "g"
    if 3**k * sphere(n, d) > 3**n:
        return "h"
    if n >= 21 and n - k <= 5 and d >= 4:
        return "cap"
    if D.get((n, k), (0, 0))[0] >= d:
        return False
    z = base.get((n, k, d)) or lift(n, k, d)
    if z and z[0] < 3**k * z[1]:
        leaves[n, k, d] = ("lp", [], z)
        return "node"
    if k >= 2:
        ex = excluded(n, k, d)
        if ex:
            r = lift(n, k, d, ex)
            if r and r[0] < 3**k * r[1]:
                leaves[n, k, d] = ("lp", ex, r)
                return "node"
    if d >= 4 and k < n and n - k < 30:
        zz, fail = four(n, k, d)
        if zz:
            leaves[n, k, d] = ("four", [], zz)
            return "node"
    return False


def excluded(n, k, d):
    return [
        w
        for w in range(d, min(n + 1, (3 * d + 1) // 2))
        if attempt(n - w, k - 1, d - 2 * w // 3)
    ]


def pr(n, k, d, ex, b, rhs):
    m = 3**k
    mat = K(n)
    P, s, c = scale(n)
    xs = [j for j in range(d, n + 1) if j not in ex]
    rows = [[int(j % 3 == a) for j in xs] for a in range(3)] + [
        [mat[i][j] / s[i] for j in xs] for i in range(1, n + 1) if s[i] < m * 200
    ]
    cost = [(rhs[0] - 1) / m, rhs[1] / m, rhs[2] / m] + [
        -s[i] / m for i in range(1, n + 1) if s[i] < m * 200
    ]
    ids = [i for i in range(1, n + 1) if s[i] < m * 200]
    sol = linprog(
        cost,
        -np.array(rows).T,
        np.zeros(len(xs)),
        bounds=[(-1, 1)] * 3 + [(-1, 1 if i <= b else 0) for i in ids],
        options={"dual_feasibility_tolerance": 1e-9, "threads": 1},
    )
    if sol.fun is None or sol.fun >= 0:
        return
    for prec in [10, 20, 35]:
        w = {i: round(10**prec * v / s[i]) for i, v in zip(ids, sol.x[3:]) if v}
        u = [sum(v * mat[i][j] for i, v in w.items()) for j in range(n + 1)]
        p = [
            -min((u[j] for j in xs if j % 3 == a), default=10**prec) for a in (0, 1, 2)
        ]
        val = p[0] + u[0]
        if val > sum(t * z for t, z in zip(rhs, p)):
            return p, w, val


def test(n, k, d, ex, b):
    out = []
    fail = []
    for r, e, rhs in reversed(list(ranks(k, n))):
        if any(val > sum(t * z for t, z in zip(rhs, p)) for p, w, val in out):
            continue
        z = pr(n, k, d, ex, b, rhs)
        if not z:
            fail.append((r, e))
            if r > 1 or e != -1 or d % 3 != 2:
                break
        else:
            out.append(z)
    return out, fail


def classify(n, k, d, ex, b):
    out, fail = test(n, k, d, ex, b)
    if not fail:
        return ("primal", out, [])
    if (
        len(fail) == 1
        and fail[0] == (1, -1)
        and d % 3 == 2
        and attempt(n + 1, k, d + 1)
    ):
        return ("extend", out, [(n + 1, k, d + 1)])


base = {}


def rebuild(cd):
    cd.mkdir(parents=True, exist_ok=False)

    def write(name, x):
        (cd / name).write_text(json.dumps(x, indent=1) + "\n")

    print("Ordinary Delsarte sweep", flush=True)
    prior = {(n, d): k for n, k, d in gaps()}
    # Other tables only steer the search. No certificate can cite them.
    for row in csv.DictReader(
        Path("prior_art/literature/differences.csv").read_text().splitlines()
    ):
        prior[int(row["n"]), int(row["d"])] = int(row["minimum"])
    for t in gaps():
        z = lift(*t) or repair(*t)
        if not z:
            raise RuntimeError(("incomplete basis", t))
        base[t] = z
    lines = [
        json.dumps([*t, z], separators=(",", ":")) + "\n"
        for t, z in sorted(base.items())
    ]
    (cd / "frontier.jsonl.gz").write_bytes(
        gzip.compress("".join(lines).encode(), compresslevel=6, mtime=0)
    )
    print("Residual search", flush=True)
    boost = {}
    for (n, k, d), old in base.items():
        ex = excluded(n, k, d)
        if ex:
            z = (
                old
                if not set(ex).intersection(i for i, p in old[2].items() if p)
                else lift(n, k, d, ex) or repair(n, k, d, ex)
            )
            if not z:
                raise RuntimeError(("restricted basis", n, k, d))
            boost[n, k, d] = (ex, z if z is not old else None)
    enhanced = {}
    families = {"gauss": [], "fourier": [], "johnson": []}
    for (n, k, d), (t, vd, a, ad, v) in base.items():
        m = prior[n, d]
        for label, run, ok in [
            ("gauss", prove, d <= 24 and n - m <= 45),
            ("fourier", four, d <= 32 and n - m <= 48 and 10 * t <= 16 * vd * 3**m),
            ("johnson", imp, d <= 26 and n - m <= 44 and 10 * t <= 15 * vd * 3**m),
        ]:
            if ok:
                cert, _ = run(n, m, d)
                if cert:
                    families[label].append(dict(n=n, k=m, d=d, rays=cert))
                    break
        # Focus the primal search on small dimensions and near-threshold optima.
        if (
            k <= min(42, n // 2)
            and (m == k or (n, d) == (58, 35))
            and t <= 7 * vd * 3**k
            and (k <= 16 or t * 10 <= 13 * vd * 3**k or (n, k, d) == (49, 23, 18))
        ):
            ex = excluded(n, k, d)
            if d not in ex:
                ans = classify(n, k, d, ex, 0)
                if ans:
                    enhanced[n, k, d] = (ex, 0, ans)
    for name, records in families.items():
        print(name, len(records), flush=True)
        write(name + ".json", records)
    needed = set()

    def need(t):
        if t in leaves and t not in needed:
            needed.add(t)
            dep(*t, leaves[t][1])

    def dep(n, k, d, ex):
        for w in ex:
            need((n - w, k - 1, d - 2 * w // 3))

    for key, (ex, z) in boost.items():
        dep(*key, ex)
    primal = []
    for (n, k, d), (ex, b, (mode, rays, children)) in sorted(enhanced.items()):
        if (n, d) in [(59, 23), (60, 23)]:
            continue
        dep(n, k, d, ex)
        for j in range(1, b + 1):
            need((n - j, k + 1 - j, d))
        for t in children:
            need(t)
        primal.append([n, k, d, ex, b, mode, rays])
    write("primal.json", primal)
    write("dependencies.json", [[*t, *leaves[t]] for t in sorted(needed)])
    write("residual.json", [[*t, *x] for t, x in sorted(boost.items())])
    print("needed", len(needed), "boost", len(boost), "primal", len(primal))


if __name__ == "__main__":
    rebuild(Path(sys.argv[1]))
