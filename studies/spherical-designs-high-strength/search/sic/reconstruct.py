"""Optional numerical reconstruction from approximate phases and short moments.
The exact verifier has no dependency on this file or its numerical libraries.
"""

from pathlib import Path
from math import lcm
import json
import sympy as sp
from mpmath import mp

HERE = Path(__file__).resolve().parent
mp.dps = 100


def fit_odd(d, g, n):
    rho = 2 + mp.sqrt(1 + d)
    delta = 16 if d == 39 else pow(g, 2 * n, d)
    reps = [1, 2, 3, 4, 6, 8, 13] if d == 39 else [pow(g, j, d) for j in range(n)]
    idx = [-1] * d
    for j, a in enumerate(reps):
        for k in range(9):
            idx[(a * pow(delta, k, d)) % d] = j
            idx[(-a * pow(delta, k, d)) % d] = j + n

    def values(x):
        w = [mp.expj(t) * mp.sqrt(rho) for t in x]
        w += [z.conjugate() for z in w] + [-rho]
        return [w[j] for j in idx]

    def system(*x):
        v = values(x)
        return tuple(
            (
                sum(v[i] * v[(a - i) % d] for i in range(d))
                + (rho - 1) * v[a * pow(2, -1, d) % d] ** 2
            ).real
            for a in reps
        )

    rows = (HERE / f"seed{d}.txt").read_text().splitlines()
    x = [mp.arg(mp.mpc(*line.split()) * (-1 if d == 199 else 1)) for line in rows]
    return values(mp.findroot(system, x))


def fit_tensor():
    # Equations (78), (80), (81) and (82) in arXiv 2403.02872.
    a = mp.sqrt(53)
    t = mp.sqrt((23 - 3 * a) / 2)
    u = mp.sqrt((10 * a + 68) * t / 13 - a - 1)
    v = mp.findroot(lambda x: x**3 - 78 * x + 25 * a - 27, -10)
    alpha, beta = [], []
    for _ in range(12):
        alpha.append(
            -(((8 * a + 58) * t + 3 * a + 55) * u + (2 * a + 18) * t + 6 * a - 30) / 16
        )
        beta.append(
            (
                ((-2 * t + a - 11) * u - (10 * a + 42) * t / 13 + 2 * a - 10) * v**2
                - (((5 * a + 33) * t + 11 * a - 11) * u - 4 * t + 22 * a - 130) * v
                - ((120 * a + 826) * t + 127 * a + 283) * u
                + (70 * a + 318) * t
                - 74 * a
                + 490
            )
            / 720
        )
        t, u, v = (
            -t,
            -((4 * a + 30) * t + 3 * a + 23) * u / 4,
            -((a - 1) * v * v - (a - 41) * v - 52 * a + 52) / 30,
        )
    return beta, alpha


def reconstruct(d, g, n, S):
    basis = [1, mp.sqrt(S)]
    if d in (39, 103):
        basis = [1, mp.sqrt(2), mp.sqrt(S // 2), mp.sqrt(S)]
    b = len(basis)

    def integer_relation(y):
        if abs(y.imag) > mp.mpf("1e-60"):
            raise ArithmeticError("trace is not real")
        if abs(y.real) < mp.mpf("1e-60"):
            return [0] * b
        rel = mp.pslq(
            basis + [y.real], maxcoeff=10**9, maxsteps=800, tol=mp.mpf("1e-55")
        )
        if rel is None:
            raise ArithmeticError("trace not recovered")
        return [sp.Rational(-x, rel[-1]) for x in rel[:-1]]

    m = 2 * n
    extras = []
    if d == 52:
        w, alpha = fit_tensor()
        extras = [alpha]
    elif d == 39:
        v = fit_odd(d, g, 7)
        orbit = [1, 2, 4, 8, -1, -2, -4, -8]
        w = [v[a] for a in orbit]
        extras = [[v[a * j % d] for a in orbit] for j in (3, 13, 0)]
    else:
        v = fit_odd(d, g, n)
        w = [v[pow(g, i, d)] for i in range(m)]

    def shift(i, j):
        if d == 39:
            return (i + j) % 4 + 4 * ((i // 4 + j // 4) % 2)
        return (i + j) % m

    def matrix_entry(x, i, j):
        if b == 2:
            return x[i ^ j] * (S if i == 0 and j == 1 else 1)
        return x[i ^ j] * [1, 2, S // 2, S][(i ^ j) & j]

    A = [[w[shift(i, j)] for i in range(m)] for j in range(m)]
    coords = [[x * y for x, y in zip(w, row)] for row in A[: m if d == 39 else n + 1]]
    count = len(coords)
    # Solve through the trace pairing to avoid large PSLQ coefficients.
    cols = A + coords + extras
    traces = [
        [integer_relation(sum(x * y for x, y in zip(row, col))) for col in cols]
        for row in A
    ]
    M = sp.Matrix(
        [
            [matrix_entry(v, i, j) for v in row[:m] for j in range(b)]
            for row in traces
            for i in range(b)
        ]
    )
    N = sp.Matrix([[v[i] for v in row[m:]] for row in traces for i in range(b)])
    X = M.inv() * N

    def block(col):
        L = lcm(*(int(x.q) for x in col))
        return [
            L,
            [[int(L * col[i + j]) for j in range(b)] for i in range(0, len(col), b)],
        ]

    D = lcm(*(int(x.q) for x in X[:, :count]))
    products = [
        [[int(D * X[i * b + j, k]) for j in range(b)] for i in range(m)]
        for k in range(count)
    ]
    more = [block(X[:, i]) for i in range(count, X.cols)]
    data = json.loads((HERE.parent.parent / "results" / f"sic{d}.json").read_text())
    expected = data.get("vectors", [data["alpha"]] if d == 52 else [])
    if (D, products, more) != (data["denominator"], data["products"], expected):
        raise ArithmeticError(f"d={d} reconstruction mismatch")
    print(f"d={d} normal basis reconstructed")


if __name__ == "__main__":
    for parameters in (
        (39, 2, 4, 10),
        (52, 7, 6, 53),
        (67, 2, 11, 17),
        (199, 41, 11, 2),
        (103, 5, 17, 26),
    ):
        reconstruct(*parameters)
