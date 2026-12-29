"""Line prices on shrinking residue sets, with signed shift constraints."""

import layers as a
from lp import K, linprog, gcd, np, cache, csv, sys, Path, json, math, comb
import lp


@cache
def price_floor(S, p):
    costs = {0: 0}
    for _ in range(q):
        nxt = {}
        for x, u in costs.items():
            for y in S:
                j = (x - y) % q
                t = u + p[y]
                if j not in nxt or nxt[j] > t:
                    nxt[j] = t
        costs = nxt
    return costs


def john(n, d, i):
    t = 1
    for j in range((d + 1) // 2, i + 1):
        w = (q - 1) * (n - i + j)
        t = t * w // j
        if (d - 2 * j) * w + q * j * j > 0:
            t = min(t, d * w // ((d - 2 * j) * w + q * j * j))
    return t


def exclude(n, k, d, side):
    dual = side == "B"
    h = n - k if dual else k
    M = q**h
    A = K(n)
    S = tuple(range(q))
    p = {7: 7, 8: 2, 9: 3}[q]
    ids = [j for j in range(1, n + 1) if (dual and j < d) or A[j][0] < M * M * 10000]
    scale = [math.sqrt(A[j][0]) for j in ids]
    tags = [tuple((t * (i - b)) % q for i in S) for t in S[1:] for b in S]
    rays = []
    shifts = []
    if dual:
        for i in range((d + 1) // 2, min(d, (d + 1) // 2 + 4)):
            cap = john(n, d, i)
            for l in range(d - i, i + 1):
                sc = math.sqrt(A[l][0] * A[i][0])
                if cap * A[l][0] < sc * 10000:
                    shifts.append((i, l, cap * A[l][0], sc))
    while S:
        xs = [j for j in range(1 if dual else d, n + 1) if j % q in S]
        floors = [price_floor(S, t) for t in tags]
        empty = [b for b in S if b not in floors[0]]
        if empty or not xs:
            rays.append([[0] * q, {}, [], 0, 0])
            S = tuple(b for b in S if b not in empty) if xs else ()
            continue
        idx = ids
        rows = (
            [[A[i][j] / s for j in xs] for i, s in zip(idx, scale)]
            + [[-A[i][j] * A[l][j] / s for j in xs] for i, l, v, s in shifts]
            + [[t[j % q] for j in xs] for t in tags]
        )
        costs = [-s / M for s in scale] + [
            (A[i][0] * A[l][0] / M - v) / s for i, l, v, s in shifts
        ]
        bounds = [(-1 if dual and i < d else 0, 1) for i in ids] + [(0, 1)] * (
            len(tags) + len(shifts)
        )

        def sep(anchor):
            r = rows.copy()
            b = bounds.copy()
            vals = costs + [
                max(
                    (q - 1) * t[j] + (M // q - 1) * m[j]
                    for j in S
                    if anchor is None or anchor == j
                )
                / M
                for t, m in zip(tags, floors)
            ]
            trace = q != 7 and anchor is not None
            if trace:
                r.append([int((j - anchor) % p == 0) for j in xs])
                vals.append((q ** max(0, h - p + 1) - int(anchor % p == 0)) / M)
                b.append((0, 1))
            sol = linprog(
                [-x for x in vals] + [1 - 1 / M],
                np.column_stack((np.array(r).T, np.full(len(xs), -1))),
                np.zeros(len(xs)),
                bounds=b + [(-10000, 10000)],
                options={
                    "threads": 1,
                    "maxiter": 1200,
                    "dual_feasibility_tolerance": 1e-9,
                    "primal_feasibility_tolerance": 1e-9,
                },
            )
            if sol.fun is None or sol.fun >= -1e-10:
                return
            for e in (9, 16, 27, 50, 90):
                z = 10**e
                co = {
                    i: round((v if dual and i < d else max(0, v)) * z / s)
                    for v, i, s in zip(sol.x, idx, scale)
                }
                extra = [
                    [i, l, round(max(0, v) * z / s)]
                    for v, (i, l, cap, s) in zip(sol.x[len(idx) :], shifts)
                ]
                prices = sol.x[len(idx) + len(extra) :]
                t = [
                    round(z * sum(x * u[i] for x, u in zip(prices, tags)))
                    for i in range(q)
                ]
                t = [x - t[0] for x in t]
                c = round(max(0, sol.x[-2]) * z) if trace else 0
                f = gcd(*co.values(), *t, c, *(v for i, l, v in extra))
                if not f:
                    continue
                t = tuple(x // f for x in t)
                c //= f
                co = {i: v // f for i, v in co.items() if v}
                extra = [[i, l, v // f] for i, l, v in extra if v]
                b0 = anchor % p if c else 0

                def u(j):
                    return sum(A[i][j] * v for i, v in co.items()) - sum(
                        A[i][j] * A[l][j] * v for i, l, v in extra
                    )

                cost = M * sum(v * john(n, d, i) * A[l][0] for i, l, v in extra)
                high = (
                    u(0)
                    + cost
                    + (M - 1) * max(u(j) + t[j % q] + c * int(j % p == b0) for j in xs)
                )
                fmin = price_floor(S, t)
                surv = tuple(
                    j
                    for j in S
                    if (q - 1) * t[j]
                    + (M // q - 1) * fmin[j]
                    + c * int(j % p == b0) * (q ** max(0, h - p + 1) - int(b0 == 0))
                    <= high
                )
                if surv != S:
                    return [t, co, extra, b0, c], surv
            return False

        sol = sep(None)
        if not sol and (len(S) < q or sol is False or q != 7 and h <= 12):
            for b in S:
                sol = sep(b)
                if sol:
                    break
        if not sol:
            return
        v, S = sol
        rays.append(v)
    return ["residues", side, rays]


def run():
    global q
    q = int(sys.argv[1])
    folder = Path(sys.argv[2])
    lp.setup(q)
    prior = {}
    with open("prior_art/bounds.csv") as g:
        for f, n, d, u, _ in list(csv.reader(g))[1:]:
            if int(f) == q:
                prior[int(n), int(d)] = min(int(u), prior.get((int(n), int(d)), 1000))
    with open(folder / f"residues{q}.jsonl", "w") as out:
        targets = []
        for n, k, d, z in map(json.loads, open(folder / f"base{q}.jsonl")):
            lo = lp.dim(n, d, 0)
            if z:
                while z[0] < q**k * z[1]:
                    k -= 1
            k = min(k, prior[n, d])
            if lo >= k:
                continue
            if z and z[0] > z[1] * q**k * (4 if min(k, n - k) <= 12 else 2):
                continue
            if min(k, n - k) > 43:
                continue
            targets.append((n, k, d, lo))
        print("targets", q, len(targets), flush=True)
        for n, k, d, lo in targets:
            for side in (("B", "A") if 2 * k >= n else ("A", "B")):
                if (n - k if side == "B" else k) > 43:
                    continue
                sol = exclude(n, k, d, side)
                if sol:
                    print(q, n, k, d, lo, side, len(sol[2]), flush=True)
                    print(json.dumps([n, k, d, sol]), file=out, flush=True)
                    break
    print("END", q)


if __name__ == "__main__":
    run()
