"""Search for exact one-sided bounds where the two-sided lift leaves a gap."""

import layers as a
from lp import sys, json, math, K, linprog, gcd, np, scale, csv


def ray(n, k, d, ex, dual):
    h = n - k if dual else k
    M = K(n)
    T = q**h
    S = scale(n)[1]
    xs = list(range(1, n + 1)) if dual else [j for j in a.weights(n, d) if j not in ex]
    ids = (
        list(range(1, d)) + ex
        if dual
        else [i for i in range(1, n + 1) if S[i] < T * 300]
    )
    c = [1 - 1 / T] + [-S[i] / T for i in ids]
    P = np.array([[1] * len(xs)] + [[M[i][j] / S[i] for j in xs] for i in ids])
    res = linprog(
        c,
        -P.T,
        np.zeros(len(xs)),
        bounds=[(-1, 1)] + [(-1, 1 if dual else 0)] * len(ids),
        options={
            "threads": 1,
            "maxiter": 5000,
            "primal_feasibility_tolerance": 1e-9,
            "dual_feasibility_tolerance": 1e-9,
        },
    )
    if res.fun is None or res.fun >= -1e-10:
        return
    for prec in (10, 23, 48, 80):
        z = [
            round((x if dual else min(x, 0)) * 10**prec / S[i])
            for x, i in zip(res.x[1:], ids)
        ]
        g = gcd(*z)
        if g:
            w = {i: v // g for i, v in zip(ids, z) if v}

            def col(j):
                return sum(v * M[i][j] for i, v in w.items())

            p = -min(map(col, xs))
            val = col(0) + p
            if val > T * p:
                return ["ray", ex, "B" if dual else "A", p, w, val]


def main():
    global q
    q = int(sys.argv[1])
    a.load(q, sys.argv[2])
    prior = {}
    for f, n, d, u, s in list(
        csv.reader(open("prior_art/" + ("five/" if q == 5 else "") + "bounds.csv"))
    )[1:]:
        if int(f) == q:
            prior[int(n), int(d)] = min(int(u), prior.get((int(n), int(d)), 10000))
    with (a.path / f"new{q}.jsonl").open("w") as f:
        for (n, k, d), z in a.base.items():
            if q == 2 and d % 2:
                continue
            m = k
            if z:
                while z[0] < z[1] * q**m:
                    m -= 1
            lo = a.lp.dim(n, d, 0)
            if m <= lo:
                continue
            ex = a.excluded(n, m, d)
            if z and not (set(ex) & set(z[2])):
                continue
            if z and z[0] > z[1] * q**m * 5:
                continue
            while m > lo:
                ex = a.excluded(n, m, d)
                sol = None
                for cuts in ([[], ex] if ex and not z else [ex]):
                    for dual in [2 * m >= n, 2 * m < n]:
                        sol = ray(n, m, d, cuts, dual)
                        if sol:
                            break
                    if sol:
                        break
                if not sol:
                    break
                m -= 1
                if m == lo or m < prior[n, d]:
                    print("winner", n, m + 1, d, lo, prior[n, d], flush=True)
                print(json.dumps([n, m + 1, d, sol]), file=f, flush=True)
                a.db[n, m + 1, d] = sol
    (a.path / f"newdb{q}.jsonl").write_text(
        "".join(json.dumps([*key, value]) + "\n" for key, value in a.db.items())
    )


if __name__ == "__main__":
    main()
