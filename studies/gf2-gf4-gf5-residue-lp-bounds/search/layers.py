"""Exact certificates from linear separations. Run separately for each field."""

import lp
from lp import K, scale, np, linprog, comb, gcd, Path, sys, json, cache, csv, math, os


def basecase(n, k, d):
    return n < lp.g(k, d) or sum(
        comb(n, i) * (q - 1) ** i for i in range((d + 1) // 2)
    ) > q ** (n - k)


def norm(n, k, d):
    return (n + 1, k, d + 1) if q == 2 and d % 2 else (n, k, d)


def weights(n, d):
    return range(d, n + 1, 2 if q == 2 else 1)


def child(n, k, d, w):
    return n - w, k - 1, d - (q - 1) * w // q


def prove(n, k, d):
    key = n, k, d
    if d < 1 or k < 1:
        return False
    if basecase(*key) or key in db:
        return True
    if key in misses or lp.D.get((n, k), (0,))[0] >= d:
        return False
    misses.add(key)
    if norm(*key) != key:
        if prove(*norm(*key)):
            db[key] = ["parity"]
            return True
        return False
    ex = excluded(*key)
    if d in ex and prove(n, k, d + (2 if q == 2 else 1)):
        db[key] = ["raise", d]
        return True
    z = lp.lift(*key, ex)
    if z and z[0] < q**k * z[1]:
        db[key] = ["lp", ex, z]
        return True
    return False


def excluded(n, k, d):
    return (
        [w for w in weights(n, d) if (q - 1) * w < q * d and prove(*child(n, k, d, w))]
        if k >= 2
        else []
    )


def bins(n, k):
    if q == 4:
        return [(s, (-1) ** s) for s in range(k, max(-1, 2 * k - n - 1), -1)]
    return [
        (s, u)
        for s in range(k - k % 2, max(-1, 2 * k - n - 1), -2)
        for u in (1, -1, 0)
        if (s or u != -1) and (s < k or u)
    ]


def phase(n, side):
    if q == 4:
        return [(-1) ** i for i in range(n + 1)]
    a, b = 1, 0
    if side == "B":
        for _ in range(n % 8):
            a, b = a - b, a + b
        a, b = a // 2 ** ((n % 8) // 2), b // 2 ** ((n % 8) // 2)
    return [[a, b, -a, -b][i % 4] for i in range(n + 1)]


def sided(n, k, side, s, u):
    if side == "A":
        return k, s, u
    r = n - 2 * k + s
    return n - k, r, (-1) ** r if q == 4 else u


def amp(h, r):
    return 1 << (2 * h - r if q == 4 else h - r // 2)


@cache
def price(n, d, h, r, u, i, sign):
    f = 1
    for a in range((d + 1) // 2, i + 1):
        f = f * (q - 1) * (n - i + a) // a
    m = q**r - 1 + int(u == 0)
    if q == 4:
        m = (q**r + sign * 2**r) // 2 - int(sign == u)
    if q == 2:
        z = phase(n, "B")
        j = 0 if i % 2 == 0 else -1
        # Project by z on even shifts and i*z on odd shifts.
        budget = (1 << r) if (n - 2 * i) % 4 == 0 else (1 << r) // 2
        diff = z[j % 4] * (2**h // amp(h, r))
        m = max(0, (budget + sign * diff) // 2 - int(i % 2 == 0 and sign == u))
    cap = min(m * f, comb(n, i) * (q - 1) ** i)
    t = r + int(u == 0)
    if (t + 1) * i < d:
        cap = min(cap, sum(comb(t, j) * (q - 1) ** j for j in range(1, i + 1)))
    return cap * amp(h, r)


def gain(n, k, d, sol, b):
    side, p, t, w, extra, val = sol
    h, r, u = sided(n, k, side, *b)
    return (
        val
        - p * q**h
        - t * u * amp(h, r)
        - sum(c * price(n, d, h, r, u, i, sg) for i, sg, c in extra)
    )


def separate(n, k, d, ex, side, b, shift):
    h, r, u = sided(n, k, side, *b)
    T = q**h
    M = K(n)
    S = scale(n)[1]
    H = phase(n, side)
    dual = side == "B"
    paired = dual and q == 2
    zero = 2 if paired else 1
    xs = (
        list(range(1, n // 2 + 1 if paired else n + 1))
        if dual
        else [j for j in weights(n, d) if j not in ex]
    )
    eq = list(range(1, d)) + ex if dual else []
    if q == 2:
        eq = [i for i in eq if i % 2 == 0]
    ids = (
        eq
        if dual
        else [i for i in range(1, (n // 2 if q == 2 else n) + 1) if S[i] < T * 100]
    )
    rows = [[1] * len(xs), [H[j] for j in xs]]
    costs = [1 - zero / T, (u * amp(h, r) - zero * H[0]) / T]
    bounds = [(-1, 1)] * 2
    for i in ids:
        rows.append([M[i][j] / S[i] for j in xs])
        costs.append(-zero * S[i] / T)
        bounds.append((-1, 1 if dual else 0))
    tags = []
    if shift and dual:
        for i in range(1, d):
            t0 = 3 if paired and i % 2 else 0
            for sign in (1, -1):
                cap = price(n, d, h, r, u, i, sign)
                if cap < S[i] * T * 50:
                    rows.append(
                        [
                            sign * M[i][j] * H[(j + t0) % 4 if paired else j] / S[i]
                            for j in xs
                        ]
                    )
                    costs.append((cap - zero * sign * M[i][0] * H[t0]) / T / S[i])
                    bounds.append((0, 1))
                    tags.append((i, sign))
    res = linprog(
        costs,
        -np.array(rows).T,
        np.zeros(len(xs)),
        bounds=bounds,
        options={
            "threads": 1,
            "dual_feasibility_tolerance": 1e-9,
            "primal_feasibility_tolerance": 1e-9,
        },
    )
    if res.fun is None or res.fun >= -1e-11:
        return
    for prec in [8, 16, 30, 55, 85]:
        fac = 10**prec
        w = {
            i: round(fac * (x if dual else min(x, 0)) / S[i])
            for i, x in zip(ids, res.x[2:])
            if x
        }
        t = round(fac * res.x[1])
        extra = [
            [i, sign, round(fac * x / S[i])]
            for (i, sign), x in zip(tags, res.x[2 + len(ids) :])
            if x > 0
        ]
        a = gcd(t, *w.values(), *(c for i, sign, c in extra))
        if not a:
            continue
        w = {i: x // a for i, x in w.items() if x}
        extra = [[i, sign, c // a] for i, sign, c in extra if c]
        t //= a

        def evaluate(j):
            return (
                sum(c * M[i][j] for i, c in w.items())
                + H[j] * t
                + sum(
                    c * sign * M[i][j] * H[(j - int(paired and i % 2 == 1)) % 4]
                    for i, sign, c in extra
                )
            )

        p = -min(evaluate(j) for j in xs)
        sol = [side, p, t, w, extra, zero * (p + evaluate(0))]
        if gain(n, k, d, sol, b) > 0:
            return sol


def solve(n, k, d, ex):
    out = []
    extend = False
    for b in bins(n, k):
        if any(gain(n, k, d, z, b) > 0 for z in out):
            continue
        s, u = b
        if q == 4 and s == 1 and d % 2 and prove(n + 1, k, d + 1):
            extend = True
            continue
        for side, shift in (
            [("B", False), ("B", True), ("A", False)]
            if 2 * k >= n
            else [("A", False), ("B", False), ("B", True)]
        ):
            if (side == "B" and n - k > 53) or (side == "A" and k > 54):
                continue
            z = separate(n, k, d, ex, side, b, shift)
            if z:
                out.append(z)
                break
        else:
            return
    return ["rank", ex, out, int(extend)]


def load(field, folder):
    global q, db, misses, path, base
    path = Path(folder)
    q = field
    lp.setup(q)
    db = {}
    misses = set()
    base = {}
    for line in (path / f"base{q}.jsonl").read_text().splitlines():
        n, k, d, z = json.loads(line)
        if z:
            for i in (2, 4):
                z[i] = {int(j): t for j, t in z[i].items() if t}
        base[n, k, d] = z


def main():
    load(int(sys.argv[1]), sys.argv[2])
    seen = set()
    with (path / f"extra{q}.jsonl").open("w") as f:
        for (a, k, b), z in base.items():
            n, k, d = norm(a, k, b)
            if (n, d) in seen:
                continue
            seen.add((n, d))
            lo = lp.dim(a, b, 0)
            if z:
                while z[0] < z[1] * q**k:
                    k -= 1
            if k == lo:
                continue
            if z and z[0] > z[1] * q**k * (20 if k <= 16 else 6):
                continue
            ex = excluded(n, k, d)
            sol = None
            if ex and (not z or set(ex) & z[2].keys()):
                u = lp.lift(n, k, d, ex)
                if u and u[0] < q**k * u[1]:
                    sol = ["lp", ex, u]
            if (
                not sol
                and q != 5
                and (min(n - k, k) <= 18 or not z or z[0] < z[1] * q**k * 1.7)
            ):
                sol = solve(n, k, d, ex)
            if sol:
                db[n, k, d] = sol
                print(
                    n,
                    k,
                    d,
                    sol[0],
                    lo,
                    ex,
                    (
                        (set(t[0] for t in sol[2]), any(t[4] for t in sol[2]))
                        if sol[0] == "rank"
                        else ""
                    ),
                    flush=True,
                )
                print(json.dumps([n, k, d, sol]), file=f, flush=True)
    (path / f"aux{q}.jsonl").write_text(
        "".join(json.dumps([*key, value]) + "\n" for key, value in db.items())
    )


if __name__ == "__main__":
    main()
