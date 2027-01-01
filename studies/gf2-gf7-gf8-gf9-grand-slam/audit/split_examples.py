"""Exact check of both compact coefficient tables in SPLIT.md."""

from functools import cache
from math import comb
from pathlib import Path


def require(ok):
    if not ok:
        raise ValueError("bad compact split example")


@cache
def polynomial(q, n, i, x):
    return sum(
        (-1) ** r * (q - 1) ** (i - r) * comb(x, r) * comb(n - x, i - r)
        for r in range(i + 1)
    )


def estimates(q, n, h, w, terms):
    def P(x, t):
        return sum(
            c * polynomial(q, w, i, x) * polynomial(q, n - w, j, t) for i, j, c in terms
        )

    def combine(a, b):
        out = []
        for s in range(min(w + 1, len(a) + len(b) - 1)):
            out.append(
                max(
                    a[u] + b[s - u]
                    for u in range(max(0, s - len(b) + 1), min(len(a), s + 1))
                )
            )
        return out

    values = []
    for t in range((w + q - 1) // q, n - w + 1):
        block = [P(w - j, t) for j in range(min(t, w) + 1)]
        acc = [0]
        u = q
        while u:
            if u % 2:
                acc = combine(acc, block)
            u //= 2
            if u:
                block = combine(block, block)
        values.append(acc[w])
    const = P(0, 0) + (q - 1) * P(w, 0)
    return const, values, const + (q ** (h - 1) - 1) * max(values)


def csv_int(s):
    return list(map(int, s.split(",")))


def run():
    primal = [(0, 1), (0, 2), (0, 3), (2, 0), (2, 1), (3, 0)]
    dual = [
        (0, 1),
        (0, 2),
        (0, 3),
        (0, 4),
        (2, 0),
        (2, 1),
        (2, 2),
        (3, 0),
        (3, 1),
        (4, 0),
    ]
    checked = set()
    branches = []
    for row in Path(__file__).with_name("SPLIT.md").read_text().splitlines():
        if not row.startswith("| ") or not row[2].isdigit():
            continue
        cells = [v.strip() for v in row.strip("|").split("|")]
        if len(cells) == 7:
            q, n, w = map(int, cells[:3])
            c = csv_int(cells[3])
            require(len(c) == len(primal) and min(c) >= 0)
            co = [(*ij, t) for ij, t in zip(primal, c)]
            result = estimates(q, n, 5, w, co)
            require(
                result == (int(cells[4]), csv_int(cells[5]), int(cells[6]))
                and result[-1] < 0
            )
            checked.add((q, n, w))
        else:
            a = cells[0].split("–")
            c = csv_int(cells[1])
            require(len(c) == len(dual))
            co = [(*ij, -t) for ij, t in zip(dual, c)]
            vals = []
            for w in range(int(a[0]), int(a[-1]) + 1):
                branches.append(w)
                vals.append(estimates(9, 128, 6, w, co)[-1])
            require(max(vals) == int(cells[-1]) < 0)
    feasible = [
        w
        for w in range(1, 129)
        if (9**6 - 1) * w <= 128 * 8 * 9**5
        and sum(comb(128 - w, i) * 8**i for i in range(3)) <= 9**5
    ]
    require(len(checked) == 8 and branches == feasible)
    print(
        "compact splits PASS",
        len(checked),
        "primal exclusions,",
        len(branches),
        "dual branches",
    )


if __name__ == "__main__":
    run()
