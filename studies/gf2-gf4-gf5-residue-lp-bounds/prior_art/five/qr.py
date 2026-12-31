"""Quinary residue rays, search only. Supply base5.jsonl and output path."""

from functools import cache
from pathlib import Path
from itertools import combinations_with_replacement
from math import gcd
import csv
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "search"))
import lp
from lp import np, linprog


@cache
def lines(mask):
    S = [i for i in range(5) if mask >> i & 1]
    opts = {i: [] for i in S}
    for row in combinations_with_replacement(S, 5):
        j = -sum(row) % 5
        if j in opts:
            opts[j].append(row)
    return opts


def check(n, k, d, side, mask, sol):
    p, co = sol
    opts = lines(mask)
    M = 5 ** (k if side == "A" else n - k)
    mat = lp.K(n)
    if not all(opts.values()):
        return True
    rhs = max(
        4 * p[j] + (M // 5 - 1) * min(sum(p[i] for i in row) for row in rows)
        for j, rows in opts.items()
    )
    rhs -= sum(mat[i][0] * v for i, v in co.items())
    xs = [j for j in range(d if side == "A" else 1, n + 1) if j % 5 in opts]
    return all(
        (M - 1) * (p[j % 5] + sum(mat[i][j] * v for i, v in co.items())) < rhs
        for j in xs
    )


def sep(n, k, d, side, mask, anchor=None):
    M = 5 ** (k if side == "A" else n - k)
    mat = lp.K(n)
    opts = lines(mask)
    if not all(opts.values()):
        return [[0] * 5, {}]
    xs = [j for j in range(d if side == "A" else 1, n + 1) if j % 5 in opts]
    if not xs:
        return [[0] * 5, {}]
    ids = [
        i
        for i in range(1, n + 1)
        if mat[i][0] <= 10000 * M * M or (side == "B" and i < d)
    ]
    scale = {i: mat[i][0] ** 0.5 for i in ids}
    tags = [
        [(h * (i - a)) % 5 for i in range(5)] for h in range(1, 5) for a in range(5)
    ]
    rows = [[mat[i][j] / scale[i] for j in xs] for i in ids] + [
        [p[j % 5] for j in xs] for p in tags
    ]
    rhs = [-scale[i] / M for i in ids] + [
        max(
            4 * p[j] + (M // 5 - 1) * min(sum(p[i] for i in row) for row in rows)
            for j, rows in opts.items()
            if anchor is None or j == anchor
        )
        / M
        for p in tags
    ]
    bounds = (
        [(-1 if side == "B" and i < d else 0, 1) for i in ids]
        + [(0, 1)] * len(tags)
        + [(-5000, 5000)]
    )
    ret = linprog(
        np.append(-np.array(rhs), 1 - 1 / M),
        A_ub=np.column_stack([np.array(rows).T, np.full(len(xs), -1)]),
        b_ub=np.zeros(len(xs)),
        bounds=bounds,
        options={
            "threads": 1,
            "dual_feasibility_tolerance": 1e-9,
            "primal_feasibility_tolerance": 1e-9,
        },
    )
    if ret.fun is None or ret.fun > -1e-10:
        return
    for power in [8, 16, 30, 55, 85]:
        fac = 10**power
        co = {i: round(t * fac / scale[i]) for i, t in zip(ids, ret.x)}
        p = [
            round(sum(v[i] * t for v, t in zip(tags, ret.x[len(ids) :])) * fac)
            for i in range(5)
        ]
        p = [x - p[0] for x in p]
        g = gcd(*p, *co.values())
        if not g:
            continue
        sol = [[x // g for x in p], {i: t // g for i, t in co.items() if t}]
        if check(n, k, d, side, mask, sol):
            return sol
    return False


def find(n, k, d, side):
    rays = []
    for mask in range(31, 0, -1):
        if any(check(n, k, d, side, mask, sol) for sol in rays):
            continue
        sol = sep(n, k, d, side, mask)
        if not sol and (mask != 31 or sol is False):
            for b in lines(mask):
                sol = sep(n, k, d, side, mask, b)
                if sol:
                    break
        if not sol:
            return
        rays.append(sol)
    return ["line5", side, rays]


def main():
    lp.q = 5
    prior = {}
    with (Path(__file__).resolve().parent / "bounds.csv").open() as f:
        for q, n, d, u, s in list(csv.reader(f))[1:]:
            key = int(n), int(d)
            prior[key] = min(int(u), prior.get(key, 131))
    targets = []
    with Path(sys.argv[1]).open() as f:
        for l in f:
            n, k, d, z = json.loads(l)
            u = min(k, prior[n, d])
            y = z[0] / (z[1] * 5**u) if z else 1
            if min(u, n - u) < 2:
                continue
            if y < 2 and min(u, n - u) <= 45 or y < 1.04:
                targets.append((y, n, u, d, k))
    with Path(sys.argv[2]).open("w") as out:
        for y, n, u, d, k in sorted(targets):
            for side in (("A", "B") if 2 * u <= n else ("B", "A")):
                if (u if side == "A" else n - u) > 55:
                    continue
                sol = find(n, u, d, side)
                if sol:
                    print(
                        "SUCCESS",
                        round(y, 4),
                        n,
                        u,
                        d,
                        k,
                        side,
                        len(sol[2]),
                        flush=True,
                    )
                    print(json.dumps([n, u, d, sol]), file=out, flush=True)
                    break


if __name__ == "__main__":
    main()
