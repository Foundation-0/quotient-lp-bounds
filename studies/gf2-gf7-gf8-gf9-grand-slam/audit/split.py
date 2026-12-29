"""Exhaustive tests of split weights on codes of length <=3, plus larger examples."""

from collections import Counter
from functools import cache
from itertools import combinations, product
from math import comb


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def field(q):
    def add(a, b):
        if q == 8:
            return a ^ b
        if q == 9:
            return (a + b) % 3 + 3 * ((a // 3 + b // 3) % 3)
        return (a + b) % q

    def mul(a, b):
        if q == 8:
            v = 0
            while b:
                if b & 1:
                    v ^= a
                b >>= 1
                a *= 2
                if a >= 8:
                    a ^= 11
            return v
        if q == 9:
            x, y = a % 3, a // 3
            u, v = b % 3, b // 3
            return (x * u - y * v) % 3 + 3 * ((x * v + y * u) % 3)
        return a * b % q

    def axpy(x, a, y):
        return tuple(add(i, mul(a, j)) for i, j in zip(x, y))

    def dot(x, y):
        v = 0
        for i, j in zip(x, y):
            v = add(v, mul(i, j))
        return v

    def span(rows, n):
        out = [(0,) * n]
        for x in rows:
            out += [axpy(c, a, x) for c in out for a in range(1, q)]
        return set(out)

    return span, axpy, dot


def codes(q):
    for n in (2, 3):
        for k in range(2, n + 1):
            for piv in combinations(range(n), k):
                free = [
                    (i, j)
                    for i, p in enumerate(piv)
                    for j in range(p + 1, n)
                    if j not in piv
                ]
                for v in product(range(q), repeat=len(free)):
                    G = [[int(p == j) for j in range(n)] for p in piv]
                    for (i, j), x in zip(free, v):
                        G[i][j] = x
                    yield G
    yield [[1, 0, 1, 1, 1], [0, 1, 1, 2 % q, 3 % q]]
    yield [[1, 0, 0, 1, 0, 1], [0, 1, 0, 1, 1, 1], [0, 0, 1, 0, 1, 2 % q]]


@cache
def kraw(q, n, j, w):
    return sum(
        (-1) ** u * comb(w, u) * comb(n - w, j - u) * (q - 1) ** (j - u)
        for u in range(j + 1)
    )


def wt(x):
    return len(x) - x.count(0)


def test(q):
    span, axpy, dot = field(q)
    cases = centers = transforms = 0
    for G in codes(q):
        n, k = len(G[0]), len(G)
        C = span(G, n)
        e = min(wt(v) for v in C if any(v))
        v = min(y for y in C if wt(y) == e)
        # Normalize for each requested threshold, including below the true minimum.
        for d in range(1, e + 1):
            cases += 1
            cut = [i for i, x in enumerate(v) if x][: e - d]
            H = [tuple(0 if j in cut else x for j, x in enumerate(row)) for row in G]
            if q == 2 and d % 2 == 0:
                j = next(b for b, u in enumerate(v) if u and b not in cut)
                H = [
                    tuple(row[:j])
                    + tuple(row[j + 1 :])
                    + (sum(row[:j] + row[j + 1 :]) % 2,)
                    for row in H
                ]
            A = span(H, n)
            if q == 2 and d % 2 == 0:
                require(all(wt(c) % 2 == 0 for c in A), "even normalization")
            require(
                len(A) == q ** k and min(wt(x) for x in A if any(x)) == d,
                "normalization",
            )
            # For short lengths use direct orthogonality, otherwise solve on pivots.
            if n <= 3:
                B = {
                    x
                    for x in product(range(q), repeat=n)
                    if all(dot(row, x) == 0 for row in H)
                }
            else:
                # The two added examples are systematic before zeroing coordinates.
                # Find an injective k-coordinate projection after normalization.
                piv = next(
                    ps
                    for ps in combinations(range(n), k)
                    if len({tuple(x[j] for j in ps) for x in A}) == len(A)
                )
                free = [j for j in range(n) if j not in piv]
                rows = [
                    next(x for x in A if all(x[j] == int(i == j) for j in piv))
                    for i in piv
                ]
                B = set()
                for u in product(range(q), repeat=n - k):
                    y = [0] * n
                    for j, t in zip(free, u):
                        y[j] = t
                    for j, row in zip(piv, rows):
                        y[j] = next(
                            t
                            for t in range(q)
                            if dot(row, y[:j] + [t] + y[j + 1 :]) == 0
                        )
                    B.add(tuple(y))
                require(all(dot(row, y) == 0 for y in B for row in H), "orthogonality")
            require(len(B) == q ** (n - k), "dual dimension")
            for z in sorted(A):
                if wt(z) != d or next(x for x in z if x) != 1:
                    continue
                centers += 1

                def project(x):
                    return tuple(t for t, w in zip(x, z) if not w)

                def split(x):
                    t = wt(project(x))
                    return wt(x) - t, t

                R = {project(x) for x in A}
                require(
                    len(R) == q ** (k - 1)
                    and min(wt(x) for x in R if any(x)) >= (d + q - 1) // q,
                    "residual",
                )
                delta = min((wt(c) for c in B if any(c)), default=n + 1)

                def volume(length):
                    return sum(
                        comb(length, i) * (q - 1) ** i for i in range((delta + 1) // 2)
                    )

                require(d * (q**k - 1) <= n * (q - 1) * q ** (k - 1), "mean weight")
                require(volume(n - d) <= q ** (k - 1), "first projected ball")
                require(
                    all(volume(n - d - wt(y)) <= q ** (k - 2) for y in R if any(y)),
                    "second projected ball",
                )
                remaining = set(A)
                hist = Counter(map(split, A))
                dual = Counter(map(split, B))
                remaining.difference_update(span([z], n))
                require(
                    all(m % (q - 1) == 0 for ij, m in dual.items() if ij != (0, 0)),
                    "dual split orbits",
                )
                count = 0
                while remaining:
                    x = next(iter(remaining))
                    coset = {axpy(x, a, z) for a in range(q)}
                    require(len(coset) == q and coset <= remaining, "partition")
                    t = wt(project(x))
                    deficits = [d - split(y)[0] for y in coset]
                    require(
                        sum(deficits) == d
                        and min(deficits) >= 0
                        and max(deficits) <= t,
                        "deficits",
                    )
                    require(
                        {project(y) for y in coset} == {project(x)},
                        "outside projection",
                    )
                    remaining -= coset
                    count += 1
                require(count == q ** (k - 1) - 1, "coset count")
                for i, j in product(range(d + 1), range(n - d + 1)):
                    lhs = sum(
                        m * kraw(q, d, i, x) * kraw(q, n - d, j, t)
                        for (x, t), m in hist.items()
                    )
                    require(lhs == q**k * dual[i, j], "split MacWilliams")
                    if 0 < i + j < delta:
                        require(lhs == 0, "unrestricted split sign")
                    if i + j > 0 and lhs < q**k * (q - 1):
                        require(dual[i, j] == 0, "integral split zero")
                    transforms += 1
    print(
        "split PASS",
        q,
        "codes and thresholds",
        cases,
        "centers",
        centers,
        "transform entries",
        transforms,
        flush=True,
    )


if __name__ == "__main__":
    for q in (2, 7, 8, 9):
        test(q)
