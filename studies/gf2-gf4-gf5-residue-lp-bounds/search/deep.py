"""Extend split tests to larger dimensions and mix in parity moments."""

import pencil as p
import layers as a
from lp import np, math, json, sys, linprog, K, gcd, csv, Path


def cut(n, k, d, w, ex, off, cap, rank=True):
    ll = q ** (k - 1) - 1
    arr = p.types(n, d, w, ex, off)
    if len(arr) == 0:
        return
    t = arr[:, 0]
    y = arr[:, 1:]
    M, N = K(w), K(n - w)
    ids = [
        (i, j)
        for i in range(min(w, cap) + 1)
        for j in range(min(n - w, cap - i) + 1)
        if (i % 2 == 0 if q == 2 else i != 1)
        and i + j > 0
        and M[i][0] * N[j][0] < 1000 * ll**2
    ]
    sc = [math.sqrt(M[i][0] * N[j][0]) for i, j in ids]
    H = a.phase(n, "A") if rank else [0] * (n + 1)

    def ok(coef, v, bias):
        val = [[v * H[j + i] for i in range(w + 1)] for j in range(n - w + 1)]
        for i, j, c in coef:
            for b in range(n - w + 1):
                vv = c * N[j][b]
                val[b] = [r + vv * s for r, s in zip(val[b], M[i])]
        const = val[0][0] + (q - 1) * val[0][w] - v * bias
        return const + ll * max(sum(val[r[0]][x] for x in r[1:]) for r in arr.tolist())

    X = np.array(M[: cap + 1], float)
    Y = np.array(N[: cap + 1], float)
    offset = np.array(
        [(X[i, 0] + (q - 1) * X[i, w]) * Y[j, 0] / ll / s for (i, j), s in zip(ids, sc)]
    )
    W = X[:, y].sum(axis=2)
    rows = np.array(
        [W[i] * Y[j, t] / s for (i, j), s in zip(ids, sc)]
        + [np.array(H)[y + t[:, None]].sum(axis=1)]
    ).T
    rows[:, :-1] += offset
    bounds = [(0, None)] * len(ids) + [(None, None) if rank else (0, 0)]
    select = set(range(0, len(t), max(1, len(t) // 100)))

    def gen(bias):
        temp = rows.copy()
        temp[:, -1] += (H[0] + (q - 1) * H[w] - bias) / ll
        for _ in range(24):
            choose = sorted(select)
            r = linprog(
                [1] * len(ids) + [0],
                temp[choose],
                -np.ones(len(choose)),
                bounds=bounds,
                options={"threads": 1, "dual_feasibility_tolerance": 1e-9},
            )
            if r.fun is None:
                return
            c = temp @ r.x
            if max(c) < -0.1:
                for power in (7, 12, 22, 40):
                    coeff = [
                        [i, j, round(v * 10**power / s)]
                        for (i, j), v, s in zip(ids, r.x, sc)
                        if v > 0
                    ]
                    v = round(r.x[-1] * 10**power)
                    g = gcd(v, *(x for i, j, x in coeff))
                    if g:
                        out = [[i, j, x // g] for i, j, x in coeff if x]
                        v //= g
                        gap = ok(out, v, bias)
                        if gap < 0:
                            return [out, v, gap + v * bias]
                return
            select.update(map(int, np.argsort(c)[-60:]))

    rays = []
    for s, u in (a.bins(n, k) if rank else [(0, 0)]):
        bias = a.amp(k, s) * u if rank else 0
        if any(val < v * bias for co, v, val in rays):
            continue
        sol = gen(bias)
        if not sol:
            return
        rays.append(sol)
    return rays


def run():
    global q
    p.q = q = int(sys.argv[1])
    a.load(q, sys.argv[2])
    b = p.prior()
    items = []
    for (n, k, d), z in a.base.items():
        if q == 2 and d % 2:
            continue
        m = min(k, b.get((n, d), k))
        if m <= a.lp.dim(n, d, 0) or m > ({5: 22, 4: 23, 2: 33}[q]):
            continue
        ratio = z[0] / z[1] / q**m if z else 2
        if (
            (q == 5 and (m <= 10 or n - d > 42 or ratio > 1.13))
            or (q == 4 and ratio > (2.6 if m <= 9 else 1.18))
            or (q == 2 and ratio > 2.5)
        ):
            continue
        items.append((ratio, n, m, d))
    with (a.path / f"more{q}.jsonl").open("w") as f:
        for ratio, n, k, d in sorted(items):
            delta = d + (2 if q == 2 else 1)
            if not a.prove(n, k, delta):
                continue
            ex = a.excluded(n, k, d)
            if d in ex:
                continue
            off = a.excluded(*a.child(n, k, d, d)) if q != 2 else []
            cap = min({2: 15, 4: 12, 5: 11}[q], max(6, k - 1))
            rays = cut(n, k, d, d, ex, off, cap, q != 5)
            if rays:
                sol = ["mix", ex, off, rays]
                print("SUCCESS", n, k, d, a.lp.dim(n, d, 0), flush=True)
                print(json.dumps([n, k, d, sol]), file=f, flush=True)
                a.db[n, k, d] = sol
    (a.path / f"moredb{q}.jsonl").write_text(
        "".join(json.dumps([*key, value]) + "\n" for key, value in a.db.items())
    )


if __name__ == "__main__":
    run()
