#!/usr/bin/env python3
"""Enumerate small subspaces by unique reduced echelon matrices. No external data."""

from collections import Counter
from itertools import combinations, product
from math import comb


def check(ok, detail):
    if not ok:
        raise SystemExit("Small-code check failed: " + detail)


def echelon(q, n, k):
    for piv in combinations(range(n), k):
        free = [
            (i, j) for i, p in enumerate(piv) for j in range(p + 1, n) if j not in piv
        ]
        for a in product(range(q), repeat=len(free)):
            rows = [[int(j == p) for j in range(n)] for p in piv]
            for (i, j), u in zip(free, a):
                rows[i][j] = u
            yield [tuple(row) for row in rows]


def wt(c):
    return len(c) - c.count(0)


def point(c):
    return next((x for x in c if x), 0) == 1


def ward(rows, a):
    return all(
        sum(map(all, zip(*block))) % (1 << (a + 1 - j)) == 0
        for j in range(1, a + 1)
        for block in combinations(rows, j)
    )


def binary_signs(n, h, r, even):
    # Assume the all-ones vector belongs to D. For each parity, return
    # (component, amplitude, counts of negative and positive values).
    check((n - r) % 2 == 0, "binary rank parity")
    a = 1 << (h - (r + 1) // 2)
    for i in range(2):
        if n % 2:
            m = 1 << (r - 1)
            b = (1 << (h - 1)) // a
            component = 0
        else:
            component = (n // 2 + i) % 2
            m = (1 << r) * int(component == 0) if even else 1 << (r - 1)
            b = 0 if component else (1 << h) // a
        yield component, a, {s: (m + s * b) // 2 for s in (-1, 1)}


def test(q, n):
    elems = range(q)
    if q == 8:
        add = [[x ^ y for x in elems] for y in elems]

        def prod(x, y):
            t = 0
            while y:
                if y & 1:
                    t ^= x
                x = (x << 1) ^ (11 if x >= 4 else 0)
                y >>= 1
            return t

        mul = [[prod(x, y) for y in elems] for x in elems]
    elif q == 9:
        add = [
            [(x % 3 + y % 3) % 3 + 3 * ((x // 3 + y // 3) % 3) for x in elems]
            for y in elems
        ]
        mul = [
            [
                (x % 3 * (y % 3) - x // 3 * (y // 3)) % 3
                + 3 * ((x % 3 * (y // 3) + x // 3 * (y % 3)) % 3)
                for x in elems
            ]
            for y in elems
        ]
    else:
        add = [[(x + y) % q for y in elems] for x in elems]
        mul = [[x * y % q for y in elems] for x in elems]

    def axpy(a, x, y):
        return tuple(add[mul[a][t]][u] for t, u in zip(x, y))

    def dot(x, y):
        v = 0
        for a, b in zip(x, y):
            v = add[v][mul[a][b]]
        return v

    def span(rows):
        words = [(0,) * n]
        for row in rows:
            words += [axpy(a, row, c) for c in words for a in range(1, q)]
        return words

    ambient = list(product(elems, repeat=n))
    K = [
        [
            sum(
                (-1) ** i * (q - 1) ** (j - i) * comb(w, i) * comb(n - w, j - i)
                for i in range(j + 1)
            )
            for w in range(n + 1)
        ]
        for j in range(n + 1)
    ]
    checks = Counter()
    for h in range(n + 1):
        count = 0
        # Count ordered bases in dimension n divided by those in dimension h.
        numerator = denominator = 1
        for i in range(h):
            numerator *= q**n - q**i
            denominator *= q**h - q**i
        for rows in echelon(q, n, h):
            count += 1
            D = span(rows)

            def syndrome(e):
                return tuple(dot(row, e) for row in rows)

            C = [e for e in ambient if not any(syndrome(e))]
            check(len(set(D)) == q ** h and len(C) == q ** (n - h), "dimensions")
            checks["spaces"] += 1
            A = Counter(map(wt, C))
            B = Counter(map(wt, D))
            d = min((i for i in A if i), default=n + 1)
            m = min((i for i in B if i), default=n + 1)
            for i in range(n + 1):
                if i:
                    check(A[i] % (q - 1) == B[i] % (q - 1) == 0, "scalar orbit")
                check(
                    sum(K[i][j] * b for j, b in B.items()) == len(D) * A[i],
                    "MacWilliams",
                )
                check(
                    sum(comb(j, i) * b for j, b in B.items()) % q ** max(0, h - i) == 0,
                    "projection congruence",
                )
            if h:
                check(sum((m + q**i - 1) // q**i for i in range(h)) <= n, "Griesmer")
                check(
                    len(D) * sum(K[i][0] for i in range((m + 1) // 2)) <= q**n,
                    "packing",
                )
                if m >= 2:
                    punctured = {c[:-1] for c in D}
                    check(
                        len(punctured) == len(D)
                        and min(wt(c) for c in punctured if any(c)) >= m - 1,
                        "puncturing",
                    )
                    if q == 2 and m % 2 == 0:
                        check(
                            min(wt(c) + wt(c) % 2 for c in punctured if any(c)) >= m,
                            "binary parity replacement",
                        )
            points = [x for x in D if point(x)]
            for c in points:
                w = wt(c)
                res = {tuple(x[i] for i in range(n) if not c[i]) for x in D}
                if (q - 1) * w < q * m:
                    check(len(res) == q ** (h - 1), "residual dimension")
                    check(
                        all(wt(x) >= m - (q - 1) * w // q for x in res if any(x)),
                        "residual distance",
                    )
                    checks["residual"] += 1
                elif (q - 1) * w == q * m and len(res) < q ** (h - 1):
                    checks["boundary_failure"] += 1
                if w <= n - h + 1:
                    check(
                        sum(all(not a or not b for a, b in zip(c, z)) for z in C)
                        >= q ** (n - h - w + 1),
                        "shortening",
                    )
                for z in points:
                    if z == c:
                        continue
                    t = sum(a == 0 and b != 0 for a, b in zip(c, z))
                    check(
                        sum(wt(axpy(a, c, z)) for a in elems) == (q - 1) * w + q * t,
                        "line",
                    )
                    checks["line"] += 1
            if q != 2:
                if h >= 2:
                    S = {wt(x) % q for x in points}
                    for i in range(1, q):
                        prices = [(i * j + 1) % q for j in elems]
                        m = {0: 0}
                        for _ in range(q):
                            m = {
                                a: min(
                                    m[(a - b) % q] + prices[b]
                                    for b in S
                                    if (a - b) % q in m
                                )
                                for a in elems
                                if any((a - b) % q in m for b in S)
                            }
                        L = max(
                            (q - 1) * prices[j] + (q ** (h - 1) - 1) * m[-j % q]
                            for j in S
                        )
                        check(
                            sum(prices[wt(x) % q] for x in D if any(x)) >= L,
                            "residue price",
                        )
                        checks["residue"] += 1
                continue

            def conjugate(x):
                return tuple(mul[a][a] for a in x)

            image = {syndrome(conjugate(x)) for x in D}
            r = next(j for j in range(h + 1) if q**j == len(image))
            check(r >= 2 * h - n, "Gram rank")

            # Real and imaginary components of (-1)^wt or i^wt.
            def phase(x):
                j = wt(x)
                return ((1, 0), (0, 1), (-1, 0), (0, -1))[j % 4]

            phases = [phase(x) for x in D]
            u = sum(a for a, b in phases)
            v = sum(b for a, b in phases)
            for a in (1, 2, 3):
                check(
                    ward(rows, a) == all(i % (1 << a) == 0 for i in B),
                    "binary divisibility",
                )
            even = sum(wt(c) % 2 == 0 for c in D)
            check(even == len(D) or 2 * even == len(D), "parity")
            check(A[n] == int(even == len(D)), "all ones")
            check(u * u + v * v in (0, 1 << (2 * h - r)), "mod 4 Gauss sum")
            if even == len(D):
                check(v == 0 and r % 2 == 0, "alternating form")
            if not u and not v:
                checks["zero_gauss"] += 1
            # When all phases are real, count both signs separately.
            real = v == 0 and all(b == 0 for a, b in phases)
            if real:
                amplitude = 1 << (h - r // 2)
                budgets = {s: (q**r + s * (len(D) // amplitude)) // 2 for s in (-1, 1)}
                spectrum = {}
                for e in ambient:
                    t = syndrome(e)
                    if t not in spectrum:
                        spectrum[t] = sum(
                            a * (-1) ** dot(c, e) for c, (a, b) in zip(D, phases)
                        )
                check(
                    all(
                        list(spectrum.values()).count(s * amplitude) == budgets[s]
                        for s in (-1, 1)
                    ),
                    "signed spectrum",
                )
            if q == 2 and (1,) * n in D:
                signed = list(binary_signs(n, h, r, even == len(D)))
                # Rotate the dual phase to align it with the (even) primal.
                re, im = 1, 0
                for _ in range(n):
                    re, im = re - im, re + im
                re //= 1 << (n // 2)
                im //= 1 << (n // 2)
                amplitude_B = 1 << (h - r // 2)
                primal_rank = r + n - 2 * h
                check(primal_rank % 2 == 0 and primal_rank >= 0, "primal rank")
                primal_sum = sum(phase(x)[0] for x in C)
                primal_amp = 1 << (n - h - primal_rank // 2)
                check(
                    (re * u + im * v) * primal_amp == primal_sum * amplitude_B,
                    "rotated dual Gauss sum",
                )
                counts = [Counter(), Counter()]
                odd_values = Counter()
                seen = set()
                for e in ambient:
                    t = syndrome(e)
                    if t in seen:
                        continue
                    seen.add(t)
                    p = wt(e) % 2
                    component, a, budgets_for_parity = signed[p]
                    value = sum(
                        phase_x[component] * (-1) ** dot(c, e)
                        for c, phase_x in zip(D, phases)
                    )
                    counts[p][value] += 1
                    odd_projection = sum(
                        (re * py - im * px) * (-1) ** dot(c, e)
                        for c, (px, py) in zip(D, phases)
                    )
                    check(
                        odd_projection in (-amplitude_B, 0, amplitude_B)
                        and (p or not odd_projection),
                        "odd projection",
                    )
                    odd_values[odd_projection] += 1
                odd_limit = (1 << r) if n % 4 == 2 else (1 << r) // 2
                odd_counts = {
                    s: (odd_limit - s * im * (1 << h) // amplitude_B) // 2
                    for s in (-1, 1)
                }
                check(
                    all(odd_values[s * amplitude_B] <= odd_counts[s] for s in (-1, 1)),
                    "odd signed spectrum",
                )
                check(
                    sum(value * cnt for value, cnt in odd_values.items())
                    == -im * (1 << h),
                    "odd projection total",
                )
                for p, (component, a, limits) in enumerate(signed):
                    check(
                        all(counts[p][s * a] == limits[s] for s in (-1, 1)),
                        "binary parity signed spectrum",
                    )
            for i in range(1, d):
                bound = 1
                for w in range((d + 1) // 2, i + 1):
                    bound = bound * (q - 1) * (n - i + w) // w
                offset = int(u == v == 0)
                cap = min(K[i][0], (q**r - 1 + offset) * bound)
                if (r + offset + 1) * i < d:
                    cap = min(
                        cap,
                        sum(
                            comb(r + offset, j) * (q - 1) ** j for j in range(1, i + 1)
                        ),
                    )
                sx = sy = contributors = 0
                for e in ambient:
                    if wt(e) != i:
                        continue
                    x = y = 0
                    for c, (a, b) in zip(D, phases):
                        t = dot(c, e)
                        sign = (-1) ** t
                        x += sign * a
                        y += sign * b
                    if x or y:
                        check(x * x + y * y == q ** (2 * h - r), "shifted amplitude")
                        contributors += 1
                    if not offset:
                        check(bool(x or y) == (syndrome(e) in image), "shifted image")
                    sx += x
                    sy += y
                check(contributors <= cap, "Johnson")
                check(
                    sx == sum(K[i][wt(c)] * a for c, (a, b) in zip(D, phases))
                    and sy == sum(K[i][wt(c)] * b for c, (a, b) in zip(D, phases)),
                    "shift",
                )
                check(sx * sx + sy * sy <= cap * cap * q ** (2 * h - r), "moment cap")
                if real:
                    for s in (-1, 1):
                        nonzero = budgets[s] - int(u == s * amplitude)
                        check(
                            s * sx <= amplitude * min(cap, nonzero * bound),
                            "signed Johnson",
                        )
                if q == 2 and (1,) * n in D:
                    component, a, limits = signed[i % 2]
                    rotated = re * sx + im * sy
                    check(not i % 2 or rotated == 0, "odd rotated shift")
                    odd_shift = re * sy - im * sx
                    check(i % 2 or not odd_shift, "even shift odd projection")
                    for s in (-1, 1):
                        check(
                            s * odd_shift
                            <= amplitude_B * min(cap, odd_counts[s] * bound),
                            "signed odd rotated shift",
                        )
                        limit = (1 << r) if not n % 4 else (1 << r) // 2
                        signed_count = (limit + s * re * (1 << h) // amplitude_B) // 2
                        eligible = signed_count - int(
                            (re * u + im * v) == s * amplitude_B
                        )
                        check(
                            s * rotated <= amplitude_B * min(cap, eligible * bound),
                            "signed rotated shift",
                        )
                        nonzero = limits[s] - int(
                            i % 2 == 0 and (u, v)[component] == s * a
                        )
                        check(
                            s * (sx, sy)[component] <= a * min(cap, nonzero * bound),
                            "binary parity signed Johnson",
                        )
                checks["moments"] += 1
        check(count * denominator == numerator, "Gaussian binomial")
    return checks


for q, N in ((7, 3), (8, 3), (9, 3), (2, 6)):
    counts = sum((test(q, n) for n in range(1, N + 1)), Counter())
    print("PASS", q, N, dict(sorted(counts.items())), flush=True)
