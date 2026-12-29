"""High-precision discovery, independent of the proof checker."""

import generate as Cyclic
import binary as Binary
import gmpy2 as g
import json, sys
from pathlib import Path
from generate import np, la

g.get_context().precision = 420


def equations(group, t, h, w, d):
    if group in ("T", "O"):
        for m, j, f, poly in Binary.terms(t, group, h):
            terms = [(c, *e) for c, *e in poly]
            if j == m // 2:
                yield 0, terms, (m // 2) % 2
            else:
                yield 0, terms, 2
    else:
        for a, b, r, k in Cyclic.modes(d, t, h, w):
            exp = [a + r, r, max(b, 0), max(-b, 0)]
            if d == 5:
                exp.append(2 * k + (a + b) % 2)
            if a == b == 0:
                target = Cyclic.moments(d, r, 0, k)
                y = g.mpfr(target.numerator) / target.denominator
                yield y, [(1, *exp)], 0
            else:
                yield 0, [(1, *exp)], 2


def residual(x, eq, grad):
    n, d = x.shape
    rows = []
    jac = []
    for i, row in enumerate(x):
        rows.append(sum(z * z for z in row) - 1)
        if grad:
            jac.append([0] * (d * i) + [float(2 * y) for y in row] + [0] * (d * (n - 1 - i)))
    z = np.zeros((n, d), dtype=object)
    for p, row in enumerate(x):
        z[p, 0] = g.mpc(row[0], row[1])
        z[p, 2] = g.mpc(row[2], row[3])
        z[p, 1] = z[p, 0].conjugate()
        z[p, 3] = z[p, 2].conjugate()
        if d == 5:
            z[p, 4] = row[4]
    cache = [{0: np.ones(n, dtype=object)} for k in range(d)]
    for target, poly, j in eq:
        f = 0
        J = np.zeros_like(z)
        for c, *exp in poly:
            v = c
            for k, e in enumerate(exp):
                if e:
                    if e not in cache[k]:
                        cache[k][e] = z[:, k] ** e
                    v = v * cache[k][e]
            f += sum(v)
            if grad:
                for k, e in enumerate(exp):
                    if e:
                        J[:, k] += v * e
        if grad:
            J = np.asarray(J / z, dtype=complex)
            for k in (0, 2):
                J[:, k], J[:, k + 1] = J[:, k] + J[:, k + 1], 1j * (J[:, k] - J[:, k + 1])
            J = J.ravel()
        if j != 1:
            rows.append(f.real - n * target)
            if grad:
                jac.append(J.real)
        if j:
            rows.append(f.imag)
            if grad:
                jac.append(J.imag)
    return np.array(list(map(float, rows))), np.array(jac)


def polish(group, t, h, w, r, source):
    d = int(group) if group.isnumeric() else 4
    eq = list(equations(group, t, h, w, d))
    x = np.vectorize(g.mpfr, otypes=[object])(np.loadtxt(Path("tmp") / source).reshape(r, d))
    f, J = residual(x, eq, True)
    S = 1 / la.norm(J, axis=1)
    J *= S[:, None]
    piv = la.qr(J, pivoting=True, mode="economic")[2]
    active = piv[: len(f)]
    frozen = sorted(map(int, piv[len(f) :]))
    B = la.inv(J[:, active]) * S
    print(
        source,
        "n",
        len(f),
        "B",
        la.norm(B, np.inf),
        "cond",
        np.linalg.cond(J[:, active]),
        flush=True,
    )
    for k in range(50):
        dx = B @ f
        if la.norm(dx, np.inf) < 1e-89:
            break
        x.ravel()[active] -= dx
        f, _ = residual(x, eq, False)
        if la.norm(dx, np.inf) > 1e-4:
            raise RuntimeError("bad solution")
    den = 1 << 280
    n = (
        r
        * h
        * ({"T": 24, "O": 48}.get(group, 2 if d == 5 else 1))
        * (2 * abs(w) if w < 0 else 1)
    )
    obj = {
        "family": {"4": "cyclic", "5": "cyclic"}.get(group, group),
        "n": n,
        "d": d,
        "t": t,
        "h": h,
        "w": w,
        "frozen": frozen,
        "den": den,
        "center": [[int(round(c * den)) for c in row] for row in x],
        "radius_bits": 136,
    }
    print(source, "iterations", k, "dx", la.norm(dx, np.inf), flush=True)
    (Path("tmp") / f"{d}_{t}.json").write_text(json.dumps(obj) + "\n")


for input_name in sys.argv[1:]:
    gname, *fields = input_name.replace(".txt", "").replace("--", "-~").split("-")
    nums = [int(v.replace("~", "-")) for v in fields]
    if len(nums) == 3:
        nums.insert(2, 0)
    polish(gname, *nums, input_name)
