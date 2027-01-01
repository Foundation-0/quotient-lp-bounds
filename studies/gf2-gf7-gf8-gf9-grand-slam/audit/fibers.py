"""Exact finite-field checks of shifted fiber inequalities and cap incidences."""

from itertools import product, combinations
from collections import Counter
from math import comb


def check(v):
    if not v:
        raise ArithmeticError


def J(q, n, i, d):
    t = 1
    for w in range((d + 1) // 2, i + 1):
        N = n - i + w
        t = t * (q - 1) * N // w
        b = (q - 1) * N
        x = (d - 2 * w) * b + q * w * w
        if x > 0:
            t = min(t, d * b // x)
    return t


def test(q):
    p = {7: 7, 8: 2, 9: 3}[q]

    def add(a, b):
        if q == 8:
            return a ^ b
        return (a + b) % p + p * ((a // p + b // p) % p)

    def mul(a, b):
        if q == 7:
            return a * b % 7
        if q == 9:
            return (a % 3 * (b % 3) - a // 3 * (b // 3)) % 3 + 3 * (
                (a % 3 * (b // 3) + b % 3 * (a // 3)) % 3
            )
        v = 0
        for i in range(3):
            if b >> i & 1:
                v ^= a
            a = (a * 2) ^ (11 if a >= 4 else 0)
        return v

    def wt(v):
        return sum(bool(a) for a in v)

    for x in range(q):
        if q == 9:
            norm = mul(mul(x, x), mul(x, x))
            check(norm in (0, 1, 2) and mul(norm, norm) == int(x != 0))
            check(mul(mul(norm, norm), x) == x)
        if q == 8:
            check(add(x, add(mul(x, x), mul(mul(x, x), mul(x, x)))) in (0, 1))
    if q in (8, 9):

        def tr(x):
            s = x
            if q == 9:
                return add(x, mul(mul(x, x), x))
            for _ in range(2):
                s = add(mul(s, s), x)
            return s

        degree = 3 if q == 8 else 2
        coeffs = range(q)
        trace_images = {tuple(tr(mul(x, p**j)) for j in range(degree)) for x in coeffs}
        check(trace_images == set(product(range(p), repeat=degree)))
        for h in (1, 2, 3):
            for slopes in product(range(3), repeat=h):
                counts = Counter()
                for u in product(coeffs, repeat=h):
                    last = 0
                    for a, x in zip(slopes, u):
                        last = add(last, mul(a, x))
                    counts[wt((*u, last)) % p] += 1
                check(min(counts.values()) >= q ** max(0, h - p + 1))

    for a, b in [(0, 0), (0, 1), (1, 1), (1, 2), (2, 3), (q - 1, q - 2)]:
        G = [[1, 0, 1, a], [0, 1, b, 1]]

        def dot(row, v):
            t = 0
            for x, y in zip(row, v):
                t = add(t, mul(x, y))
            return t

        def synd(e):
            return tuple(dot(row, e) for row in G)

        sub = Counter(
            wt(tuple(dot(z, col) for col in zip(*G)))
            for z in product(range(q), repeat=2)
        )
        cnt = Counter()
        for i, t in sub.items():
            cnt[i % p] += t
        check(min(cnt.values()) >= q ** max(0, 3 - p))
        F = Counter((wt(e), synd(e)) for e in product(range(q), repeat=4))
        d = min(i for i, s in F if i and not any(s))

        def K(i, x):
            return sum(
                (-1) ** j * comb(x, j) * comb(4 - x, i - j) * (q - 1) ** (i - j)
                for j in range(i + 1)
            )

        for i in range(5):
            check(max(v for (j, s), v in F.items() if i == j) <= J(q, 4, i, d))
            for l in range(5):
                check(
                    sum(v * K(i, j) * K(l, j) for j, v in sub.items())
                    == q * q * sum(v * F[l, s] for (u, s), v in F.items() if u == i)
                    <= q * q * K(l, 0) * J(q, 4, i, d)
                )
    print("PASS fibers", q)


for q in [7, 8, 9]:
    test(q)
q = 7
cap = [(1, x, y, (x * x + y * y) % q) for x, y in product(range(q), repeat=2)] + [
    (0, 0, 0, 1)
]
for x, y in combinations(cap, 2):
    for a in range(1, q):
        u = [(v + a * w) % q for v, w in zip(x, y)]
        b = pow(next(t for t in u if t), -1, q)
        check(tuple(t * b % q for t in u) not in cap)
print("PASS cap", len(cap))
