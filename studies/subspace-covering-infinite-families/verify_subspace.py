"""Exact finite and polynomial subspace certificates. --write rebuilds these artifacts."""

import csv
import io
import json
import sys
from collections import Counter
from fractions import Fraction as F
from math import comb, isqrt
from pathlib import Path

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
import codim
import pair_bound
import planes
import published
from published import points as pt
from symbolic import polynomial_proof

DIR = ROOT / "certificates/subspace"
BASELINE = {3: 558731, 4: 17110259, 5: 246503728}
FIELDS = codim.FIELDS


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def separated(q, k, D, m):
    """One maximum multiplicity. Every returned gap is strictly positive."""
    V, L, T = pt(q, k), pt(q, k - 1), q**k
    a = (q - 1) * D % T
    u = (a + m) % T
    gap = u * (T - u) - (q - 1) * m * (D - m * V)
    if gap > 0:
        return ["variance", gap]
    B = (q - 1) * D - T + 2 * a - (q - 2)
    c = a * (T - a)
    corners = []
    for i in range(q + 2):
        p = 6 * sum(comb(i, j) * comb(q + 1 - i, 3 - j) * m**j for j in range(4))
        corners.append(L * p - B * (q + 1 + i * (m - 1)) + (q + 1) * c)
    if min(corners) > 0:
        return ["cubic", min(corners)]
    G = T - 2 * a + L * q * (q - 1)
    E = D - 1 - (V - 1) * m
    y = 2 * ((c + G * m + (q - 2) * m * m - (q - 1) * D + 2 * q - 3) // (2 * (q - 1)))
    if y > m * E:
        return ["support", y - m * E]
    if y <= 0:
        return None
    x = F((q + 1) * y, D)
    for i in range(1, q + 1):
        p = (2 * i * (m - 1) * x - i * (i + 1) * (m - 1) ** 2) * L * D / (q + 1)
        gap = p - E * (E + 1) + y
        if gap > 0:
            return ["pair", i, str(gap)]
        if p >= 0 and G >= 0 and E > 0:
            gap = (c - (q - 1) * (D + y)) * E**2 + G * y * E + (q - 2) * y * y + 2 * (q - 1) * E * p
            deriv = -(q - 1) * E**2 + G * E + 2 * (q - 2) * y + 4 * (q - 1) * E * L * i * (m - 1)
            if gap > 0 and deriv >= 0:
                return ["weighted", i, str(gap), deriv]

    def f(v, e):
        z = F(q + 1, D) * v
        return (c - (q - 1) * (D + v) - 2 * m * (q - 2) + 4 * (q - 1) * m * L) * e + (
            G + (q - 2) * (m + 2) + 2 * (q - 1) * L * (z - m - 1)
        ) * v

    tests = []
    for endpoint in (lambda v: F(v, m), lambda v: E):
        a0, a1, a2 = (f(v, endpoint(v)) for v in (y, y + 1, y + 2))
        if a0 <= 0 or a1 < a0 or a2 - 2 * a1 + a0 < 0:
            return None
        tests.extend(map(str, (a0, a1 - a0, a2 - 2 * a1 + a0)))
    return ["third", *tests]


def moments():
    steps = {5: (4, 13, 28, 51, 125, 176, 238), 6: (6, 22, 58, 119, 341, 513, 735)}
    for k, n in ((3, 11), (4, 10), (5, 13), (6, 16)):
        for iq, q in enumerate(FIELDS):
            A, r = divmod(pt(q, n - 1), pt(q, k - 1))
            require(r == 0, "section")
            kk = published.sharpen(q, n, k, A)
            if k == 3:
                delta = 1
            elif k == 4:
                delta = 3 if q == 2 else q * q - (q + 1) // 2 + 1
            elif iq < len(steps[k]):
                delta = steps[k][iq]
            else:
                delta = q ** ((k - 1) // 2) - (2 * q - 1 if k == 5 else 3 * q - 1) + 1
            M = kk - delta + 1
            D = A * pt(q, n) - pt(q, k) * M
            require(D > 0 and D * pt(q, k - 1) % (q + 1) == 0, "uncovered line count")
            if k == 3:
                require(D == q**3, "hyperplane")
                tests = [["crossing", D]]
            else:
                if k == 4 and q > 2:
                    require(D == (q * q + q // 2) * pt(q, 4) - q * (q + 1), "symbolic trial mismatch")
                tests = [separated(q, k, D, m) for m in range(1, D // pt(q, k) + 1)]
                if not all(tests):
                    raise ValueError((q, n, k, D, tests.index(None) + 1))
            yield dict(q=q, n=n, k=k, KK=kk, A=A, M=M, D=D, tests=tests)


def independent_codim(q, n, k, M):
    # Gaussian recurrence independent of product formulas.
    rows = [[1, 0, 0]]
    for i in range(n):
        _, u, v = rows[-1]
        rows.append([1, 1 + q * u, u + q * q * v])

    def p(i):
        return rows[i][1]

    A = published.spread(q, n - 1, k - 1)
    D = p(n) * A - p(k) * M
    z, z1, f0, f1 = (rows[i][2] for i in (n, n - k, n - 2 * k, n - 2 * k + 1))
    b = z1 * M // z
    P0 = p(n) * A * (A - 1) - 2 * (A - 1) * D
    raw = M * z1 + P0 * f1 + (M * (M - 1) - P0) * f0
    return raw - (2 * b + 1) * M * z1 + b * (b + 1) * z, f1 - f0


def johnson(q, n, k, A):
    """Trace signed digits at the terminal feasible value and the first infeasible value."""
    p, v = pt(q, n), pt(q, k)
    plain = p * A // v

    def digits(M):
        t = p * A - v * M
        out = []
        for j in range(k, 1, -1):
            c = t % q
            out.append(c)
            t = (t - c * pt(q, j)) // q
        return out + [t]

    U = published.sharpen(q, n, k, A)
    plus, exact = digits(U + 1), digits(U)
    require(0 <= U <= plain and plus[-1] < 0 <= exact[-1], "Johnson digits")
    return dict(section=A, dimension=k, floor=plain, cap=U, excluded=plus, allowed=exact)


def sweep(moment_rows):
    """Compute the full propagation frontier, folding duality, including stopped edges."""
    extra = {(r["q"], r["n"], r["k"]): r["M"] - 1 for r in moment_rows}
    table, pairs, steps = [], [], []
    for k, (first, last) in codim.RANGES.items():
        d = 2 * k - 2
        for n in range(first, last + 1):
            for q in FIELDS:
                prior = published.upper(q, n, d, k)
                base_prior = BASELINE.get(q, prior) if (n, k) == (10, 4) else prior
                A = published.spread(q, n - 1, k - 1)
                jj = johnson(q, n, k, A)
                require(prior <= jj["cap"], "baseline")
                value = codim.cap(q, n, k)
                trial = codim.test(q, n, k, value + int(value < prior))
                const, wt = independent_codim(q, n, k, trial["M"])
                require(
                    const + wt * (trial["Q"] - trial["D"]) == trial["gap"], "second moment mismatch"
                )
                pair = pair_bound.certificate(q, n, k)
                if pair:
                    require(
                        independent_codim(q, n, k, pair["M"]) == (pair["base"], pair["weight"]),
                        "pair identities",
                    )
                    pairs.append(dict(q=q, n=n, k=k, **pair))
                    value = min(value, pair["M"] - 1)
                mom = extra.get((q, n, k))
                if mom is not None:
                    value = min(value, mom)
                require(value <= base_prior and value >= q ** (2 * (n - k)), "base range")
                grade = "N1" if value < base_prior else "N0"
                table.append([q, n, d, k, "base", prior, base_prior, mom or "", value, base_prior - value, grade])
                steps.append(dict(q=q, n=n, d=d, k=k, kind="base", **jj))
    active = {(q, n, d, k): (v, w) for q, n, d, k, _, p, w, _, v, _, g in table if g == "N1"}
    while active:
        targets = {}
        for (q, n, d, k), (bound, base_prior) in sorted(active.items()):
            for u in sorted({k, n - k}):
                child = min(u + 1, n - u)
                key = q, n + 1, d, child
                edge = johnson(q, n + 1, u + 1, bound)
                old = johnson(q, n + 1, u + 1, base_prior)
                prior = published.upper(*key)
                steps.append(
                    dict(
                        q=q,
                        n=n + 1,
                        d=d,
                        k=child,
                        kind="edge",
                        parent_k=k,
                        prior=prior,
                        old=old,
                        **edge,
                    )
                )
                v, b = targets.get(key, (prior, prior))
                targets[key] = min(v, edge["cap"]), min(b, old["cap"])
        active = {}
        for key, (v, b) in sorted(targets.items()):
            if v < b:
                q, n, d, k = key
                require(v >= q ** ((k - d // 2 + 1) * (n - k)), "lifted bound")
                active[key] = (v, b)
                table.append([*key, "Johnson", published.upper(*key), b, "", v, b - v, "N1"])
    require(len({tuple(r[:4]) for r in table}) == len(table), "duplicate cell")
    return sorted(table), pairs, steps


def obstructions(table):
    """Feasible scalar moments at each submitted base ceiling. No realization claim."""
    for q, n, d, k, kind, _, _, _, M, _, _ in table:
        if kind != "base":
            continue
        t = codim.test(q, n, k, M)
        D = t["D"]
        w = pt(q, k) - 1
        L = w // q
        g, h = independent_codim(q, n, k, M)
        y = max(0, 2 * ((-g + 2 * h - 1) // (2 * h)))
        require(g + h * y >= 0 and D + y <= t["Q"], "scalar moment")
        z = dict(q=q, n=n, k=k, M=M, D=D, Y=y, b=t["b"], minimum=g + h * y, cap=t["Q"])
        if (n - 1) % (k - 1) == 0 and D:
            discr = (D - 1) ** 2 - 4 * w * y
            m = min(t["A"], D // (w + 1), (D - 1 + isqrt(discr)) // (2 * w))
            E = D - 1 - w * m
            P = E * (E + 1) - y
            x = (q + 1) * y - D * (m - 1)
            require(m >= 1 and m * (m - 1) <= y <= m * E and P >= 0, "degree feasibility")
            require((q + 1) * P >= 2 * (m - 1) * L * x and D * P >= L * y * x, "line feasibility")
            z.update(m=m, pair_cap=P)
        yield z


def exact(a, b):
    if type(a) is not type(b) or a != b:
        raise ValueError("changed field")


def mutate(value):
    """Exercise exact field validation at every stored scalar."""
    if isinstance(value, dict):
        return sum(mutate(v) for v in value.values())
    if isinstance(value, list):
        return sum(mutate(v) for v in value)
    if type(value) is int:
        alt = value + 1
    elif isinstance(value, str):
        try:
            alt = str(F(value) + F(1, 65537))
        except ValueError:
            alt = value + "?"
    else:
        raise ValueError("type")
    try:
        exact(alt, value)
    except ValueError:
        return 1
    raise ValueError("accepted mutation")


def check_tree(actual, expected):
    if type(expected) is list:
        require(type(actual) is list and len(actual) == len(expected), "array")
        for a, e in zip(actual, expected):
            check_tree(a, e)
    elif type(expected) is dict:
        require(type(actual) is dict and actual.keys() == expected.keys(), "labels")
        for k in expected:
            check_tree(actual[k], expected[k])
    else:
        exact(actual, expected)


def reject_changes(mr, pairs, steps):
    """Mutate whole test tuples against independent recalculation at the labeled m."""
    count = 0

    def reject(bad, good):
        try:
            check_tree(bad, good)
        except ValueError:
            return
        raise ValueError("mutation survived")

    for r in mr:
        for m, test in enumerate(r["tests"], 1):
            if test[0] == "crossing":
                continue
            bad = list(test)
            idx = 2 if test[0] in ("pair", "weighted") else 1
            bad[idx] = str(F(bad[idx]) + F(1, 127)) if isinstance(bad[idx], str) else bad[idx] + 1
            reject(bad, separated(r["q"], r["k"], r["D"], m))
            count += 1
    for r in pairs:
        changed = {k: v for k, v in r.items() if k not in ("q", "n", "k")}
        changed["y"] += 2
        reject(changed, pair_bound.pair_test(r["q"], r["n"], r["k"], r["M"]))
        count += 1
    for r in steps:
        ref = johnson(r["q"], r["n"], r["dimension"], r["section"])
        bad = {k: r[k] for k in ref}
        bad["excluded"] = bad["excluded"][:-1] + [0]
        reject(bad, ref)
        count += 1
    return count


def main(write=False):
    published.main()
    codim.main()
    mr = list(moments())
    table, pairs, steps = sweep(mr)
    polynomials = polynomial_proof()
    obs = list(obstructions(table))
    plane_rows = [planes.tests(r) for r in obs]
    for name in ("primal", "dual"):
        require(all(r[name][-1] >= 0 for r in plane_rows), "plane obstruction")
    print(f"Plane tests: {2 * len(plane_rows)} scalar witnesses, no further exclusion")
    print(f"Recomputed subspace mutations rejected: {reject_changes(mr, pairs, steps)}")
    nmut = 0
    for name, data in [
        ("moments", mr),
        ("polynomials", polynomials),
        ("pairs", pairs),
        ("recurrence", steps),
        ("obstructions", obs),
        ("planes", plane_rows),
    ]:
        path = DIR / (name + ".json")
        payload = json.dumps(data, sort_keys=True, indent=1, allow_nan=False) + "\n"
        if write:
            path.write_text(payload)
        raw = path.read_text()
        check_tree(json.loads(raw), data)
        require(raw == payload, "noncanonical certificate")
        nmut += mutate(data)
    for target in ("all", "n1"):
        s = io.StringIO()
        out = csv.writer(s, lineterminator="\n")
        out.writerow("q n d k kind published_U prior_combined moment_U U gain grade".split())
        out.writerows(r for r in table if target == "all" or r[-1] == "N1")
        path = ROOT / "results" / ("subspace_" + target + "_table.csv")
        if write:
            path.write_text(s.getvalue())
        require(path.read_text() == s.getvalue(), "table mismatch")
    cases = Counter(t[0] for r in mr for t in r["tests"])
    print(
        f"Conditional moments: {len(mr)} trials, {len(polynomials)} polynomial checks, {dict(cases)}"
    )
    print("OBSTRUCTION: 220 feasible scalar codimension-two relaxations at submitted base ceilings")
    print(f"Pair certificates: {len(pairs)}, Johnson steps including terminal edges: {len(steps)}")
    print(
        f"Subspaces: {dict(Counter((r[4], r[-1]) for r in table))}, {nmut} field mutations rejected"
    )


if __name__ == "__main__":
    main(sys.argv[1:] == ["--write"])
