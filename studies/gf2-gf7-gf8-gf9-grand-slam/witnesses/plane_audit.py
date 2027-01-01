"""Independent small-code and affine tests for PLANE.md."""

from collections import Counter
from itertools import product
from math import comb


def require(ok):
    if not ok:
        raise ArithmeticError("small-plane test")


def plus(a, b):
    return (a % 3 + b % 3) % 3 + 3 * ((a // 3 + b // 3) % 3)


def mult(a, b):
    y, x = divmod(a, 3)
    t, z = divmod(b, 3)
    return (x * z - y * t) % 3 + 3 * ((x * t + y * z) % 3)


def dot(p, v):
    return plus(plus(mult(p[0], v[0]), mult(p[1], v[1])), mult(p[2], v[2]))


P = [(0,) * i + (1,) + z for i in range(3) for z in product(range(9), repeat=2 - i)]
lines = [frozenset(p for p in P if not dot(v, p)) for v in P]
require(len(set(lines)) == 91 and all(len(l) == 10 for l in lines))


def test(S, r):
    # The points of S are generator columns. Projective forms give messages.
    n = len(S)
    degree = [sum(p in l for p in S) for l in lines]
    require(max(degree) == r < n)
    require(
        sum(j * (j - 1) for j in degree)
        == n * (n - 1) + 9 * sum(h * (h - 1) for h in Counter(S).values())
    )
    deficit = [r - j for j in degree]
    hist = Counter(deficit)
    inc = {p: Counter(v for l, v in zip(lines, deficit) if p in l) for p in P}
    for p, cnt in inc.items():
        require(sum(i * h for i, h in cnt.items()) == 10 * r - n - 9 * S.count(p))
    if 10 * r - n - 9 == 4:
        require(len(set(S)) == n and max(deficit) <= 4)
        b = 91 - n
        f, a, y, c, u = [hist[i] for i in range(5)]
        require(sum(deficit) == 91 * r - 10 * n)
        require(
            3 * a + 4 * y + 3 * c
            == 3 * sum(deficit) - 91 * r * (r - 1) + 20 * n * (r - 1) - n * (n - 1)
        )
        require((10 - r) * f <= 6 * b)
        require(y > 0 or c > 1 or (11 - r) * a >= b)
        require((r - 1) * a + (r - 2) * y + (r - 3) * c >= 2 * (n - (r - 4) * u))
        x = Counter(cnt[4] for p, cnt in inc.items() if p not in S)
        require(sum(j * t for j, t in x.items()) == (14 - r) * u)
        require(x[2] + 3 * x[3] == comb(u, 2))
        require((13 - r) * c <= 4 * x[0] + 3 * x[1] + x[2])
    if r == 4 and n == 28:
        require(
            sum((4 - j) * (3 - j) for j in degree) == n * (n - 1) - 60 * n + 12 * 91
        )


def affine(t):
    # Union of t vertical and t horizontal lines blocks every affine line t times.
    A = [(x, y) for x, y in product(range(9), repeat=2) if x < t or y < t]
    require(all(sum(a == x for a, b in A) >= t for x in range(9)))
    for x, y in product(range(9), repeat=2):
        factors = [plus(plus(x, mult(a, y)), mult(2, b)) for a, b in A]
        require(factors.count(0) >= t)
    # Reduce the actual intercept-slope product by powers of X^9-X,Y^9-Y.
    terms = {(0, 0): 1}

    def add(poly, i, j, h):
        c = plus(poly.get((i, j), 0), h)
        if c:
            poly[i, j] = c
        else:
            poly.pop((i, j), None)

    for a, b in A:
        out = {}
        for (i, j), v in terms.items():
            add(out, i + 1, j, v)
            add(out, i, j + 1, mult(a, v))
            add(out, i, j, mult(mult(2, b), v))
        terms = out
    while terms:
        i, j = max(terms, key=lambda ij: sum(ij))
        v = terms.pop((i, j))
        u = min(i // 9, t)
        require(j // 9 >= t - u)
        for h, k in product(range(u + 1), range(t - u + 1)):
            if h + k:
                c = (-1) ** (h + k + 1) * comb(u, h) * comb(t - u, k)
                add(terms, i - 8 * h, j - 8 * k, mult(c % 3, v))


def norm(a):
    return mult(a, mult(a, mult(a, a)))


unital = [p for p in P if sum(map(norm, p)) % 3 == 0]
require(len(unital) == 28)
test(unital, 4)
for i in range(len(unital)):
    test(unital[:i] + unital[i + 1 :], 4)
test(P, 10)
test(P + P[:1], 11)
test([p for p in P if max(p) >= 3], 9)
for t in (1, 2):
    affine(t)
print("GF(9) plane tests passed for 32 explicit codes and two affine blockers")
