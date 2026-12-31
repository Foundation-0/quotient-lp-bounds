"""Line-by-line split MacWilliams tests. Each returned ray forbids one weight."""

import layers as a
from lp import np, math, json, sys, linprog, K, gcd, csv, Path
from itertools import combinations_with_replacement


def types(n, d, w, ex, off):
    y = [j for j in a.weights(n, d) if j not in ex]
    result = []
    for t in range(d - (q - 1) * w // q, n - w + 1):
        if t in off:
            continue
        low = max(t, d)
        high = min(t + w, (q - 1) * w + q * t - (q - 1) * low)
        z = [j for j in y if low <= j <= high]
        if not z:
            continue
        u = (q - 1) * w + q * t
        pool = set(z)
        for tail in combinations_with_replacement(z, q - 1):
            j = u - sum(tail)
            if j >= tail[-1] and j in pool:
                result.append((t, *(x - t for x in tail), j - t))
    return np.array(result, dtype=int)


def test(n, k, d, w, ex, off, cap=6):
    ll = q ** (k - 1) - 1
    arr = types(n, d, w, ex, off)
    if len(arr) == 0:
        return [[0, 0, 1]]
    t = arr[:, 0]
    y = arr[:, 1:]
    M = K(w)
    N = K(n - w)
    ids = []
    scale = []
    for i in range(min(w, cap) + 1):
        for j in range(min(n - w, cap - i) + 1):
            if i == 1 or i + j == 0:
                continue
            ids.append((i, j))
            scale.append(math.sqrt(M[i][0] * N[j][0]))

    def exact(coef):
        if not coef:
            return
        vals = [[0] * (w + 1) for _ in range(n - w + 1)]
        const = 0
        for i, j, c in coef:
            const += c * (M[i][0] + (q - 1) * M[i][w]) * N[j][0]
            for b in range(n - w + 1):
                v = c * N[j][b]
                vals[b] = [r + v * s for r, s in zip(vals[b], M[i])]
        for row in arr.tolist():
            if ll * sum(vals[row[0]][x] for x in row[1:]) + const >= 0:
                return
        return coef

    X = np.array(M[: cap + 1], float)
    Y = np.array(N[: cap + 1], float)
    offset = np.array(
        [
            (X[i, 0] + (q - 1) * X[i, w]) * Y[j, 0] / ll / s
            for (i, j), s in zip(ids, scale)
        ]
    )
    W = X[:, y].sum(axis=2)
    rows = np.array([W[i] * Y[j, t] / s for (i, j), s in zip(ids, scale)]).T + offset
    select = set(range(0, len(t), max(1, len(t) // 60)))
    for _ in range(40):
        choose = sorted(select)
        r = linprog(
            np.ones(len(ids)),
            rows[choose],
            -np.ones(len(choose)),
            options={"threads": 1, "dual_feasibility_tolerance": 1e-9},
        )
        if r.fun is None:
            return
        c = rows @ r.x
        if max(c) < -0.1:
            for power in (7, 12, 20, 40):
                coeff = [
                    [i, j, round(v * 10**power / s)]
                    for (i, j), v, s in zip(ids, r.x, scale)
                    if v > 0
                ]
                g = gcd(*(v for i, j, v in coeff))
                if g:
                    z = exact([[i, j, v // g] for i, j, v in coeff if v])
                    if z:
                        return z
            return
        select.update(map(int, np.argsort(c)[-30:]))


def trycode(n, k, d, cap):
    ex = a.excluded(n, k, d)
    cuts = []
    for w in a.weights(n, d):
        if w in ex:
            continue
        if (q - 1) * w >= q * d:
            break
        if w > d and a.prove(n, k, w):
            return ["pencil", ex, cuts, w]
        off = a.excluded(*a.child(n, k, d, w)) if q != 2 else []
        z = test(n, k, d, w, ex + [t[0] for t in cuts], off, cap)
        if not z:
            break
        cuts.append([w, off, z])
    if cuts:
        print("partial", n, k, d, len(cuts), flush=True)


def prior():
    b = {}
    for f, n, d, u, s in list(
        csv.reader(open("prior_art/" + ("five/" if q == 5 else "") + "bounds.csv"))
    )[1:]:
        if int(f) == q:
            b[int(n), int(d)] = min(int(u), b.get((int(n), int(d)), 10000))
    return b


def run():
    global q
    q = int(sys.argv[1])
    a.load(q, sys.argv[2])
    b = prior()
    items = []
    for (n, k, d), z in a.base.items():
        if q == 2 and d % 2:
            continue
        m = min(k, b.get((n, d), k))
        if m <= a.lp.dim(n, d, 0) or m > ({5: 10, 4: 12, 2: 15}[q]):
            continue
        ratio = z[0] / z[1] / q**m if z else 2
        if q == 5 and ratio > 2.5 or q == 4 and ratio > 4:
            continue
        items.append((ratio, n, m, d))
    with (a.path / f"line{q}.jsonl").open("w") as f:
        for ratio, n, k, d in sorted(items):
            if q == 5 and n - d > 35:
                continue
            sol = trycode(n, k, d, 6 if k <= 9 else 8)
            if sol:
                print("SUCCESS", n, k, d, flush=True)
                print(json.dumps([n, k, d, sol]), file=f, flush=True)
                a.db[n, k, d] = sol
    (a.path / f"linedb{q}.jsonl").write_text(
        "".join(json.dumps([*key, value]) + "\n" for key, value in a.db.items())
    )


if __name__ == "__main__":
    run()
