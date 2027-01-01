"""Split MacWilliams cuts through a minimum word, for one field per process.

Search uses numerical column generation and verifies strict negativity by integer
dynamic programming. The offline verifier is independent. See audit/SPLIT.md.
"""

import layers as a
from lp import np, linprog, json, sys, gcd, K, math
from numpy.lib.stride_tricks import sliding_window_view


def allowed(n, d, ex, off):
    res = {}
    for t in range((d + q - 1) // q, n - d + 1):
        if t in off:
            continue
        choices = [
            b
            for b in range(max(0, d - (q - 1) * t), min(t, d) + 1)
            if d + t - b not in ex and (q != 2 or (t - b) % 2 == 0)
        ]
        if choices and min(choices) * q <= d <= max(choices) * q:
            res[t] = choices
    return res


def objective(n, k, d, choices, coef):
    M = K(d)
    N = K(n - d)
    const = sum(c * (M[i][0] + (q - 1) * M[i][d]) * N[j][0] for i, j, c in coef)
    best = None
    for t, opts in choices.items():
        values = [(b, sum(c * M[i][d - b] * N[j][t] for i, j, c in coef)) for b in opts]
        # Unbounded knapsack with q items and sum of deficits equal to d.
        # Process distinct deficits in order, allowing each to be used repeatedly.
        layers = [{0: 0}] + [{} for _ in range(q)]
        for b, v in values:
            for r in range(1, q + 1):
                dest = layers[r]
                for s, old in layers[r - 1].items():
                    z = s + b
                    if (
                        z <= d
                        and z + (q - r) * b <= d
                        and (z not in dest or dest[z] < old + v)
                    ):
                        dest[z] = old + v
        if d in layers[q]:
            val = const + (q ** (k - 1) - 1) * layers[q][d]
            if best is None or val > best:
                best = val
    return best


def search(n, k, d, ex, off, cap, tight=False, dual_distance=0):
    choices = allowed(n, d, ex, off)
    if not choices:
        return
    m = n - d
    L = q ** (k - 1) - 1
    M, N = K(d), K(m)
    ids = [
        (i, j)
        for i in range(min(cap, d) + 1)
        for j in range(min(cap - i, m) + 1)
        if i + j > 0
        and (i % 2 == 0 if q == 2 else i != 1)
        and M[i][0] * N[j][0] < L**2 * 1000
    ]
    sc = np.sqrt([float(M[i][0] * N[j][0]) for i, j in ids])
    Y = np.array([N[j] for i, j in ids], float) / sc[:, None]
    X = np.array([M[i] for i, j in ids], float)[:, ::-1]
    shift = (X[:, -1] + (q - 1) * X[:, 0]) * Y[:, 0] / L
    T = np.array(list(choices))
    h = max(max(u) for u in choices.values()) + 1
    mask = np.full((len(choices), h), -np.inf)
    for idx, opts in enumerate(choices.values()):
        mask[idx, opts] = 0
    entries = set()

    def update(scores, bias=None):
        score = mask + scores
        values = np.full((len(T), d + 1), -np.inf)
        values[:, :h] = score
        trace = []
        inds = np.arange(len(T))
        # Find a maximizing tuple per outside weight. Entry s,b combines s-b
        # from the previous stage with another deficit b.
        for r in range(1, q):
            padded = np.full((len(T), d + h), -np.inf)
            padded[:, h - 1 :] = values
            mat = sliding_window_view(padded, h, axis=1)[:, :, ::-1] + score[:, None, :]
            arg = mat.argmax(axis=2)
            trace.append(arg)
            values = np.take_along_axis(mat, arg[:, :, None], axis=2)[:, :, 0]
        sel = (
            (values[:, d] > -np.inf) if bias is None else (values[:, d] + bias >= -0.1)
        )
        pos = np.full(len(T), d)
        path = []
        for arg in reversed(trace):
            b = arg[inds, pos]
            path.append(b)
            pos -= b
        path.append(pos)
        for r in np.flatnonzero(sel):
            entries.add((int(T[r]), *sorted(int(row[r]) for row in path)))
        return sel.any()

    if q == 2:
        for t, opts in choices.items():
            for b in opts:
                if b <= d - b and d - b in opts:
                    entries.add((t, b, d - b))
    else:
        B = np.arange(h) ** 2
        update(B)
        update(-B)
        for step in (2, 3, 5):
            update(B % step)
    if not entries:
        return
    if tight or dual_distance:

        def test(zero, goal=None, probe=False):
            shift2 = shift.copy()
            # Include a negative copy of each forced zero so fit.x >=0
            # suffices for the unrestricted multiplier.
            neg = [i for i, pair in enumerate(ids) if pair in zero]
            if goal is not None:
                u = ids.index(goal)
                shift2[u] -= q**k * (q - 1) / L / sc[u]
            for _ in range(50):
                rows = np.array(sorted(entries))
                mat = Y[:, rows[:, 0]] * X[:, rows[:, 1:]].sum(axis=2) + shift2[:, None]
                aug = np.concatenate((mat, -mat[neg]), axis=0)
                r = linprog(
                    np.ones(len(aug)),
                    aug.T,
                    -np.ones(len(rows)),
                    options={
                        "threads": 1,
                        "primal_feasibility_tolerance": 1e-9,
                        "dual_feasibility_tolerance": 1e-9,
                    },
                )
                if r.fun is None:
                    return
                v = r.x[: len(ids)].copy()
                if neg:
                    v[neg] -= r.x[len(ids) :]
                if q > 2 and update((Y[:, T].T * v) @ X[:, :h], shift2 @ v):
                    if len(entries) == len(rows):
                        return
                    continue
                if probe:
                    return True
                for power in [6, 10, 16, 25, 40]:
                    co = [
                        [i, j, round(x * 10**power / s)]
                        for x, s, (i, j) in zip(v, sc, ids)
                        if x
                    ]
                    fac = gcd(*(u for i, j, u in co))
                    if not fac:
                        continue
                    co = [[i, j, u // fac] for i, j, u in co if u]
                    gap = objective(n, k, d, choices, co)
                    if gap is None:
                        return
                    more = {(i, j) for i, j, u in co if q**k * (q - 1) * u > gap}
                    if gap < 0 or more - zero:
                        return co, gap, more
                return

        if dual_distance:
            result = test({ij for ij in ids if sum(ij) < dual_distance})
            if result and result[1] < 0:
                return result[0]
            return
        candidates = {ij for ij in ids if sum(ij) <= 4}
        if not test(candidates, probe=True):
            return
        zeros = set()
        chain = []
        while True:
            tail = test(zeros)
            if tail:
                co, gap, _ = tail
                if gap < 0:
                    return chain + [co]
            for goal in sorted(candidates - zeros, key=lambda ij: (sum(ij), ij)):
                step = test(zeros, goal)
                if step:
                    co, gap, more = step
                    chain.append(co)
                    if gap < 0:
                        return chain
                    zeros.update(more)
                    break
            else:
                return

    for _ in range(50):
        rows = np.array(sorted(entries))
        mat = Y[:, rows[:, 0]] * X[:, rows[:, 1:]].sum(axis=2) + shift[:, None]
        fit = linprog(
            np.ones(len(ids)),
            mat.T,
            -np.ones(len(rows)),
            options={
                "threads": 1,
                "primal_feasibility_tolerance": 1e-9,
                "dual_feasibility_tolerance": 1e-9,
            },
        )
        if fit.fun is None:
            return
        if q > 2 and update((Y[:, T].T * fit.x) @ X[:, :h], shift @ fit.x):
            if len(entries) == len(rows):
                return
            continue
        # On the small-dimensional cases, seek a short integer proof in the
        # numerical support. Scale each row by the gcd of its integer entries.
        if k <= 6 and q > 2 and np.count_nonzero(fit.x) > 0:
            nz = [ij for ij, u in zip(ids, fit.x) if u > 0]
            data = []
            for t, *b in sorted(entries):
                row = [
                    N[j][0] * (M[i][0] + (q - 1) * M[i][d])
                    + L * N[j][t] * sum(M[i][d - v] for v in b)
                    for i, j in nz
                ]
                f = gcd(*row) or 1
                data.append([x // f for x in row])
            compact = linprog(
                np.ones(len(nz)),
                np.array(data, float),
                -np.ones(len(data)),
                integrality=1,
                options={"threads": 1, "mip_max_nodes": 500, "mip_rel_gap": 0.1},
            )
            if compact.x is not None:
                co = [
                    [i, j, round(v)] for v, (i, j) in zip(compact.x, nz) if round(v) > 0
                ]
                gap = objective(n, k, d, choices, co)
                if gap is not None and gap < 0:
                    return co
                if co:
                    dense = (
                        np.array(
                            [
                                next((c for i, j, c in co if ij == (i, j)), 0)
                                for ij in ids
                            ],
                            float,
                        )
                        * sc
                    )
                    if update((Y[:, T].T * dense) @ X[:, :h], shift @ dense) and len(
                        entries
                    ) > len(rows):
                        continue
        for power in [6, 10, 16, 25, 40]:
            co = [
                [i, j, round(x * 10**power / s)]
                for x, s, (i, j) in zip(fit.x, sc, ids)
                if x > 0
            ]
            fac = gcd(*(u for i, j, u in co))
            if fac:
                co = [[i, j, u // fac] for i, j, u in co if u]
                gap = objective(n, k, d, choices, co)
                if gap is not None and gap < 0:
                    return co
        return


def run():
    global q
    q = int(sys.argv[1])
    a.load(q, sys.argv[2])
    tight = len(sys.argv) > 3 and sys.argv[3] == "tight"
    import csv

    prior = {}
    if tight:
        with open("prior_art/bounds.csv") as f:
            for qq, n, d, u, _ in list(csv.reader(f))[1:]:
                if int(qq) == q:
                    nd = int(n), int(d)
                    prior[nd] = min(int(u), prior.get(nd, int(u)))
        for line in (a.path / f"line{q}.jsonl").read_text().splitlines():
            n, k, d, sol = json.loads(line)
            prior[n, d] = min(k - 1, prior.get((n, d), k - 1))
    prefix = "tight" if tight else "line"
    pool = {}
    for (x, k, y), z in a.base.items():
        n, k, d = a.norm(x, k, y)
        lo = a.lp.dim(x, y, 0)
        if tight:
            k = min(k, prior.get((x, y), k), prior.get((n, d), k))
        if z:
            while z[0] < q**k * z[1]:
                k -= 1
        ratio = z[0] / (q**k * z[1]) if z else 1
        if lo >= k:
            continue
        if q > 2:
            if k > 22 or ratio > (4 if k <= 8 else 1.6 if k <= 12 else 1.08):
                continue
        elif k > 31 or ratio > 2.0:
            continue
        if tight and k > 14 and q > 2:
            continue
        pool[n, k, d] = (k, ratio, n, d, lo)
    print("targets", q, len(pool), flush=True)
    with (a.path / f"{prefix}{q}.jsonl").open("w") as f:
        hits = 0
        for p, (k, ratio, n, d, lo) in enumerate(sorted(pool.values())):
            if p % 100 == 0:
                print("progress", q, p, hits, flush=True)
            ex = a.excluded(n, k, d)
            if d in ex:
                continue
            off = a.excluded(*a.child(n, k, d, d)) if q != 2 else []
            cap = max(5, min(k, 13 if q == 2 else 11))
            coef = search(n, k, d, ex, off, cap, tight)
            if coef:
                sol = (
                    ["tight", ex, off, coef]
                    if tight and len(coef) > 1
                    else ["split", ex, off, coef[0] if tight else coef]
                )
                hits += 1
                print("SUCCESS", q, n, k, d, lo, ratio, flush=True)
                print(json.dumps([n, k, d, sol]), file=f, flush=True)
                a.db[n, k, d] = sol
    (a.path / f"{prefix}db{q}.jsonl").write_text(
        "".join(json.dumps([*key, value]) + "\n" for key, value in a.db.items())
    )
    print("END", q, hits, flush=True)


if __name__ == "__main__":
    run()
