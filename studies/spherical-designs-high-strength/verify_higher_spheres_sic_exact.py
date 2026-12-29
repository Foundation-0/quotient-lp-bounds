#!/usr/bin/env python3
"""Independent integer replay of S^3 and S^4 certificates, then the SIC checks."""

import argparse
from fractions import Fraction as Q
from functools import lru_cache
from hashlib import sha256
from itertools import combinations, permutations, product
import json
from math import comb, factorial, prod
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
DATA = ROOT / "results" / "higher.json"
DIGEST = "ede9850a75b4a40f263f7d2eb247d6a8e6927ae3f12fac2328a08f0396d66e64"
PREC = 96
SCALE = 1 << PREC


def check(ok, message):
    if not ok:
        raise ValueError(message)


def mul(z, w):
    x, y = z
    a, b = w
    return x * a - y * b, x * b + y * a


def conjugate(z):
    return z[0], -z[1]


def gauss_powers(z, n):
    out = [(1, 0)]
    for _ in range(n):
        out.append(mul(out[-1], z))
    return out


def left(p, q):
    """Product of two quaternions represented by first columns in SU(2)."""
    a, b, c, d = p
    x, y, z, w = q
    return (
        a * x - b * y - c * z - d * w,
        a * y + b * x - c * w + d * z,
        c * x - d * y + a * z + b * w,
        c * y + d * x + a * w - b * z,
    )


def norm2(p):
    return sum(x * x for x in p)


def reduce_quaternion(q):
    from math import gcd

    f = gcd(*q)
    return tuple(x // f for x in q)


@lru_cache(None)
def binary_group(name):
    check(name in ("T", "O"), "unknown binary group")
    unit = (1, 0, 0, 0)
    gens = [(0, 1, 0, 0), (0, 0, 1, 0), (1, 1, 1, 1)]
    if name == "O":
        gens.append((1, 1, 0, 0))
    group = [unit]
    for q in group:
        for g in gens:
            z = reduce_quaternion(left(q, g))
            if z not in group:
                group.append(z)
    check(len(group) == (24 if name == "T" else 48), "group order")
    check((-1, 0, 0, 0) in group, "missing central sign")
    return group, gens


def form_product(p, q):
    out = [0] * (len(p) + len(q) - 1)
    for j, a in enumerate(p):
        for k, b in enumerate(q):
            out[j + k] += a * b
    return tuple(out)


def invariant(p, q):
    """Check f(g(X,Y)) = f(X,Y) at deg(f)+1 distinct values X/Y."""
    m = len(p) - 1
    for x in range(m + 1):
        a, b, c, d = left(q, (x, 0, 1, 0))
        u = gauss_powers((a, b), m)
        v = gauss_powers((c, d), m)
        s = t = y = 0
        for i, f in enumerate(p):
            if f:
                r, z = mul(u[i], v[m - i])
                s += f * r
                t += f * z
                y += f * x**i
        check(t == 0 and s == y * norm2(q) ** (m // 2), "noninvariant form")


def character(q, m):
    """Trace on the even symmetric power via eigenvalues z and 1/z."""
    h = Q(4 * q[0] * q[0], norm2(q)) - 2
    u, v = Q(1), 1 + h
    for _ in range(m // 2):
        u, v = v, h * v - u
    return u


@lru_cache(None)
def invariants(name, m):
    group, gens = binary_group(name)
    target = sum(character(q, m) for q in group) / len(group)
    A = (0, -1, 0, 0, 0, 1, 0)
    B = (1, 0, 0, 0, 14, 0, 0, 0, 1)
    C = (1, 0, 0, 0, -33, 0, 0, 0, -33, 0, 0, 0, 1)
    basis = []
    for i in range(m // 6 + 1):
        for j in range(m // 8 + 1):
            k = m - 6 * i - 8 * j
            if k not in (0, 12) or (name == "O" and (i + k // 12) % 2):
                continue
            p = (1,)
            for f in [A] * i + [B] * j + [C] * (k // 12):
                p = form_product(p, f)
            for g in gens:
                invariant(p, g)
            check(all(x == (-1) ** l * p[m - l] for l, x in enumerate(p)), "reality")
            basis.append(p)
    # Distinct orders at X=0 imply independence.
    check(
        len({next(i for i, v in enumerate(p) if v) for p in basis})
        == len(basis)
        == target,
        "binary invariant dimension",
    )
    return basis


def binary_modes(name, t, h):
    # Coefficients of f(uX - conj(v)Y, vX + conj(u)Y).
    for m in range(2, t + 1, 2):
        for p in invariants(name, m):
            for j in range(m // 2, m + 1, h):
                terms = {}
                for a, c in enumerate(p):
                    if c:
                        for b in range(a + 1):
                            if 0 <= j - b <= m - a:
                                e = b, m - a - j + b, j - b, a - b
                                terms[e] = (
                                    c
                                    * comb(a, b)
                                    * comb(m - a, j - b)
                                    * (-1) ** (a - b)
                                )
                components = (m // 2 % 2,) if 2 * j == m else (0, 1)
                yield terms, Q(0), components


def torus_modes(d, t, h, w):
    for k in range(2, t + 1, 2):
        for a in range(k + 1):
            for b in range((a - k) if a else 0, k - a + 1):
                if w < 0:
                    if (a + b) % (2 * h) or (a - b) % (-2 * w):
                        continue
                elif (a + w * b) % h:
                    continue
                for i in range((k - a - abs(b)) // 2 + 1):
                    l = k - a - abs(b) - 2 * i
                    if d == 4 and l:
                        continue
                    exps = a + i, i, max(0, b), max(0, -b)
                    if d == 5:
                        exps += (l,)
                    if a or b:
                        yield {exps: 1}, Q(0), (0, 1)
                    else:
                        moment = Q(
                            (1 << i) * factorial(i) * prod(range(1, l, 2)),
                            prod(range(d, d + k, 2)),
                        )
                        yield {exps: 1}, moment, (0,)


def shape(box):
    d, h, w, name, t = (box[k] for k in ("d", "h", "w", "family", "t"))
    centers, D, bits = box["center"], box["den"], box["radius_bits"]
    check(
        all(type(a) is int for a in (d, h, w, t, D, bits, box["n"]))
        and 0 < h <= 64
        and 3 <= t <= 49
        and t % 2
        and d in (4, 5)
        and 0 < bits <= 512
        and D > 0,
        "domain",
    )
    R = 1 << bits
    check(len(centers) > 0, "no generators")
    for x in centers:
        check(len(x) == d and all(type(y) is int for y in x), "point")
        for k in (0, 2):
            bounds = [(abs(a) * R + D) for a in x[k : k + 2]]
            check(max(bounds) > 2 * D and norm2(bounds) < (D * R) ** 2, "complex disk")
        if d == 5:
            check(D < abs(x[4]) * R < D * (R - 1), "height")
    if name == "cyclic":
        check(
            (d == 4 and ((h % 2 == 0 and w % 2 == 1 and w > 0) or -64 <= w < 0))
            or (d == 5 and w > 0),
            "antipodal orbit",
        )
        # Distinct squared radii separate different generators.
        z = sorted(norm2(x[:2]) for x in centers)
        check(
            all((b - a) * R > 8 * D * D for a, b in zip(z, z[1:])), "radius collision"
        )
        size = h * (2 if d == 5 else 1) * (-2 * w if w < 0 else 1)
        modes = torus_modes(d, t, h, w)
    else:
        check(d == 4 and w == 0, "binary action")
        group, _ = binary_group(name)
        size = len(group) * h
        # Check all projective line coincidences before the right phase lift.
        for i, x in enumerate(centers):
            for g in group:
                p = left(g, x)
                for j, y in enumerate(centers[: i + 1]):
                    if i == j and not any(g[1:]):
                        continue
                    a, b = mul(p[:2], y[2:])
                    c, e = mul(p[2:], y[:2])
                    check(
                        max(abs(a - c), abs(b - e)) * R > 32 * D * D, "line collision"
                    )
        modes = binary_modes(name, t, h)
    check(box["n"] == size * len(centers), "size")
    return modes


SHIFT = 280
FIX = 1 << SHIFT


def fixed_mul(z, w):
    a, b = mul(z, w)
    return a >> SHIFT, b >> SHIFT


def fixed_powers(z, n):
    out = [(FIX, 0)]
    for _ in range(n):
        out.append(fixed_mul(out[-1], z))
    return out


def evaluate(poly, x, powers):
    # Scaled Gaussian integers. Sum the Euler derivatives before dividing out
    # the variables, which are certified nonzero. Coordinates are real.
    d = len(x)
    A = [0] * (d + 1)
    B = [0] * (d + 1)
    for exp, c in poly.items():
        z = (FIX, 0)
        for k, e in enumerate(exp):
            if e:
                z = fixed_mul(z, powers[k][e])
        a, b = z[0] * c, z[1] * c
        A[d] += a
        B[d] += b
        for k, e in enumerate(exp):
            if e:
                A[k] += a * e
                B[k] += b * e
    for k in (0, 2):
        u, v = x[k : k + 2]
        N = u * u + v * v
        a, b = mul((A[k], B[k]), (u, -v))
        c, e = mul((A[k + 1], B[k + 1]), (u, v))
        A[k : k + 2] = [(a + c) * FIX // N, (e - b) * FIX // N]
        B[k : k + 2] = [(b + e) * FIX // N, (a - c) * FIX // N]
    if d == 5:
        A[4] = A[4] * FIX // x[4]
        B[4] = B[4] * FIX // x[4]
    return A, B


def equations(box):
    modes = shape(box)
    d, t, D = box["d"], box["t"], box["den"]
    centers, frozen = box["center"], box["frozen"]
    n = len(centers)
    check(D == FIX and 6 * t < D, "arithmetic scale")
    for x in centers:
        check(
            min(max(map(abs, x[k : k + 2])) for k in range(0, d, 2)) * (1 << 16) >= D,
            "Euler derivative divisor",
        )
    cols = [k for k in range(d * n) if k not in frozen]
    check(
        all(type(u) is int for u in frozen) and len(cols) + len(frozen) == d * n,
        "slice",
    )
    J = []
    E = Q(0)
    H = 2 * d

    def emit(raw, den, error):
        nonlocal E
        J.append([raw[j] * SCALE // den for j in cols])
        E = max(E, abs(error))

    powers = []
    for i, x in enumerate(centers):
        emit(
            [0] * (d * i) + [2 * a for a in x] + [0] * (d * (n - 1 - i)),
            D,
            Q(norm2(x), D * D) - 1,
        )
        z = [x[:2], conjugate(x[:2]), x[2:4], conjugate(x[2:4])]
        if d == 5:
            z.append((x[-1], 0))
        powers.append([fixed_powers(u, t) for u in z])
    for poly, target, components in modes:
        k = sum(next(iter(poly)))
        check(all(sum(e) == k and len(e) == d and min(e) >= 0 for e in poly), "degree")
        H = max(H, 4 * k * (k - 1) * n * sum(map(abs, poly.values())))
        values = [evaluate(poly, x, p) for x, p in zip(centers, powers)]
        # Each power has absolute error <= 2e/D. The rounded product
        # of these powers has error <= 6k/D. The Euler derivatives
        # multiply by at most k, then divide by a modulus >= 2^-16.
        W = sum(map(abs, poly.values()))
        check((6 * k * k * W * (1 << 16) + 1) * SCALE <= D, "Jacobian precision")
        excess = Q(6 * n * k * W, D)
        for ell in components:
            raw = [u for v in values for u in v[ell][:-1]]
            error = Q(sum(v[ell][-1] for v in values), D) - n * target
            emit(raw, D, abs(error) + excess)
    check(len(J) == len(cols) > 0, "Jacobian shape")
    return J, E, H


def candidate_inverse(J):
    # Truncated elimination only proposes a matrix. The product check below
    # needs no hypothesis about the accuracy of this stage.
    n = len(J)
    A = [row + [0] * i + [SCALE] + [0] * (n - 1 - i) for i, row in enumerate(J)]
    for k in range(n):
        p = max(range(k, n), key=lambda j: abs(A[j][k]))
        A[k], A[p] = A[p], A[k]
        pivot = A[k][k]
        check(pivot, "singular pivot")
        end = [x * SCALE // pivot for x in A[k][k + 1 :]]
        A[k][k + 1 :] = end
        for i, row in enumerate(A):
            b = row[k]
            if k != i and b:
                row[k + 1 :] = [
                    x - ((y * b) >> PREC) for x, y in zip(row[k + 1 :], end)
                ]
    return [row[n:] for row in A]


def contraction(J, E, H, bits):
    A = candidate_inverse(J)
    n = len(J)
    cols = list(zip(*J))
    err = 0
    for i, row in enumerate(A):
        C = [sum(map(int.__mul__, row, col)) for col in cols]
        C[i] -= SCALE * SCALE
        err = max(err, sum(map(abs, C)))
    norm = Q(max(sum(map(abs, row)) for row in A), SCALE)
    R = 1 << bits
    q = Q(err, SCALE * SCALE) + norm * (Q(2 * n, SCALE) + Q(H, R))
    eta = R * norm * E
    check(0 <= q < 1 and q + eta < 1, "contraction or inclusion")

    def upper(x):
        return -((-x.numerator * 10**18) // x.denominator)

    return [n, upper(q), upper(eta)]


def prove(box):
    return contraction(*equations(box), box["radius_bits"])


def positive_bernstein(row):
    # Multiplying each child's coefficients by 2^degree avoids denominators.
    work = [(row, 0)]
    while work:
        p, depth = work.pop()
        if min(p) >= 0:
            continue
        check(depth < 22 and p[0] >= 0 and p[-1] >= 0, "polynomial sign")
        lo, hi = [], []
        while len(p):
            lo.append(p[0] << (len(p) - 1))
            hi.append(p[-1] << (len(p) - 1))
            p = [a + b for a, b in zip(p, p[1:])]
        work.append((lo, depth + 1))
        work.append((hi[::-1], depth + 1))


def linear_bound(cert):
    # Normalized Gegenbauer polynomials, in x=(u-v)/(u+v).
    from math import lcm

    d, t, c = (cert[k] for k in ("d", "t", "coefficients"))
    check(
        d in (4, 5)
        and 5 <= t <= 47
        and t % 2
        and all(type(z) is int for z in c)
        and c[0] > 0
        and sum(c) > 0
        and all(z <= 0 for z in c[t + 1 :]),
        "Delsarte signs",
    )
    m = len(c) - 1
    s = [Q(0)] * (m + 1)
    P = [[Q(1)], [Q(-1), Q(1)]]
    for k in range(1, m):
        a = form_product((-1, 1), P[-1])
        b = form_product((1, 2, 1), P[-2])
        P.append([((2 * k + d - 2) * x - k * y) / (k + d - 2) for x, y in zip(a, b)])
    for k, p in enumerate(P):
        if c[k]:
            for i, u in enumerate(
                form_product(p, [comb(m - k, j) for j in range(m - k + 1)])
            ):
                s[i] += c[k] * u
    check(s[0] >= 0 and s[-1] == sum(c), "Gegenbauer endpoints")
    row = [z / comb(m, j) for j, z in enumerate(s)]
    D = lcm(*(v.denominator for v in row))
    positive_bernstein([int(v * D) for v in row])
    bound = -((-sum(c)) // c[0])
    basic = 2 * comb(d + t // 2 - 1, d - 1)
    check(bound > basic, "no improvement over dimension bound")
    return bound


def latitude_minimum(s, a):
    """Even and odd Legendre kernels for t=2s-2 and t=2s-1 on S^2."""
    check(0 < a < 1 and s >= 2, "kernel cut")
    # Values P_k(sqrt(a)) / sqrt(a)^(k mod 2).
    y = [Q(1), Q(1)]
    for k in range(1, s):
        y.append(((2 * k + 1) * a ** (k % 2) * y[k] - k * y[k - 1]) / (k + 1))
    check(min(y[:-1]) > 0 > y[-1], "kernel signs")
    K = sum((2 * k + 1) * y[k] ** 2 for k in range(s % 2, s, 2))
    return int(a ** (s % 2) * K) + 1


def latitude_screen():
    values = []
    for s in range(8, 92):
        a = 1 - Q(116, 5 * (2 * s + 1) ** 2)
        g = latitude_minimum(s, a)
        check(16 * g > s * (2 * s - 1) + 3, "order-eight screen")
        values.append(g)
    print(
        "S2 OBSTRUCTION full axial orbits t=14..181 generator lower bounds by paired strength"
    )
    print("S2 height", *values)


def fifth_power_bound():
    # d=5, t=5. p=(1+x)(7x^2-1)^2. At a fixed node, sum p and
    # sum (7x^2-1)^2. For N=30,31 the remaining terms force a neighbor.
    mean = 49 * Q(3, 35) - 14 * Q(1, 5) + 1
    check(72 / mean == 30, "dimension bound")
    for n in (30, 31):
        # For some other node x, 1+x cannot exceed this weighted mean.
        a = 1 - (n * mean - 72) / (n * mean - 36)
        b = 2 * a * a - 1
        check(
            a > 0
            and b > 0
            and b * b * 7 > 1
            and (1 + b) * (7 * b * b - 1) ** 2 > n * mean - 72,
            "unique neighbor",
        )
        if n == 30:
            # Pairing gives 15 equiangular lines with |inner product|^2=1/7.
            # Their Gram matrix has G^2=3G. S=sqrt(7)(G-I) would then
            # satisfy S^2=14I+sqrt(7)S, impossible off the diagonal.
            check(a == 1 and n // 2 == 3 * 5 and 2**2 < 7 < 3**2, "tight case")
        else:
            check(n % 2 == 1, "odd order pairing")
    return 32


def phi_mul(x, y):
    # u+v*phi where phi^2=phi+1.
    a, b = x
    c, d = y
    return a * c + b * d, a * d + b * c + b * d


def shell_points(name):
    if name == "F4":
        for row in binary_group("O")[0]:
            yield tuple((a, 0) for a in row), norm2(row)
    else:
        check(name == "H4", "shell group")
        for row in binary_group("T")[0]:
            yield tuple((a, 0) for a in row), norm2(row)
        seed = [(0, 0), (1, 0), (0, 1), (-1, 1)]
        for p in permutations(range(4)):
            if sum(p[i] > p[j] for i, j in combinations(range(4), 2)) % 2:
                continue
            for signs in product((-1, 1), repeat=3):
                s = (1,) + signs
                yield tuple(tuple(s[i] * a for a in seed[i]) for i in p), 4


def shell(record):
    name, n, t = (record[k] for k in ("name", "n", "t"))
    check((name, n, t) in [("F4", 48, 7), ("H4", 120, 11)], "shell")
    rows = list(shell_points(name))
    pts = set()
    for x, D in rows:
        u, v = zip(*(phi_mul(z, z) for z in x))
        check((sum(u), sum(v)) == (D, 0), "shell norm")
        if name == "F4":
            # All rays are primitive integer rows.
            check(all(abs(a) <= 1 and b == 0 for a, b in x), "F4 primitive")
        else:
            # Convert to common denominator 2.
            check(D in (1, 4), "H4 scale")
            if D == 1:
                x = tuple((2 * a, 2 * b) for a, b in x)
        pts.add(x)
    check(len(rows) == len(pts) == n, "shell duplicates")
    for x in pts:
        for i in range(4):
            a, b = x[i]
            check(x[:i] + ((-a, -b),) + x[i + 1 :] in pts, "reflection")
    k = t // 2
    for powers in product(range(k + 1), repeat=4):
        if sum(powers) != k:
            continue
        a = b = Q(0)
        for x, D in rows:
            value = (1, 0)
            for y, e in zip(x, powers):
                for _ in range(2 * e):
                    value = phi_mul(value, y)
            a += Q(value[0], D**k)
            b += Q(value[1], D**k)
        target = Q(
            n * prod(prod(range(1, 2 * e, 2)) for e in powers),
            prod(range(4, 4 + 2 * k, 2)),
        )
        check(a == target and b == 0, "shell moment")


# Equal-weight comparators only. Stronger strengths fill unlisted rows.
GRAF = {
    7: 48,
    9: 114,
    11: 120,
    13: 308,
    15: 336,
    17: 624,
    19: 720,
    23: 1344,
    27: 2352,
    29: 2520,
    31: 3552,
    35: 5040,
    39: 6600,
    47: 11760,
}
WOMERSLEY3 = {
    7: 48,
    9: 114,
    11: 120,
    13: 308,
    15: 458,
    17: 650,
    19: 890,
    21: 1184,
    23: 1538,
    25: 1954,
    27: 2440,
    29: 3000,
    31: 3642,
}
WOMERSLEY4 = {5: 40, 7: 110, 9: 252, 11: 506, 13: 1053}
ELZENAAR4 = {5: 40, 7: 110, 9: 252, 11: 506, 13: 916}


def comparator(d, t, n):
    tables = (GRAF, WOMERSLEY3) if d == 4 else (WOMERSLEY4, ELZENAAR4)
    best, degree = min(
        (count, u) for table in tables for u, count in table.items() if u >= t
    )
    check(n <= best, "table comparison")
    tag = "N0" if n == best else ("N1" if degree == t else "N1-stronger")
    return f"{tag} reference={best}@{degree}"


def load_checked(raw):
    check(sha256(raw).hexdigest() == DIGEST, "witness digest")
    return json.loads(raw)


def mutations(data, raw):
    failures = 0

    def reject(func, *args):
        nonlocal failures
        try:
            func(*args)
        except ValueError:
            failures += 1
            return
        raise RuntimeError("unexpected acceptance in " + func.__name__)

    for b in data["boxes"]:
        reject(shape, dict(b, radius_bits=0))
        reject(shape, dict(b, n=b["n"] - 1))
        reject(shape, dict(b, h=b["h"] + 1))
        x = b["center"][0][0]
        edited = raw.replace(str(x).encode(), str(x + 1).encode(), 1)
        reject(load_checked, edited)
        if len(b["center"]) > 1:
            reject(shape, dict(b, center=[b["center"][1]] + b["center"][1:]))
    for row in data["shells"]:
        reject(shell, dict(row, n=row["n"] + 1))
    for row in data["lower"]:
        c = row["coefficients"]
        reject(linear_bound, dict(row, coefficients=c[:-1] + [1]))
        reject(
            linear_bound,
            dict(row, coefficients=c[:1] + [-sum(map(abs, c)) * 2] + c[2:]),
        )
    # Preserve coefficient signs while forcing a negative interior value.
    row = data["lower"][0]
    c = row["coefficients"]
    reject(
        linear_bound, dict(row, coefficients=c[:2] + [sum(map(abs, c)) * 20] + c[3:])
    )
    # Exercise proof-level failures without the digest.
    small = next(b for b in data["boxes"] if b["d"] == 4 and b["t"] == 15)
    reject(prove, dict(small, radius_bits=480))
    reject(prove, dict(small, radius_bits=20))
    centers = [small["center"][0][:]]
    centers[0][0] += small["den"] // 1000
    reject(prove, dict(small, center=centers))
    reject(prove, dict(small, family="T", n=small["n"] // 2))
    small = next(b for b in data["boxes"] if b["d"] == 5 and b["t"] == 5)
    reject(prove, dict(small, w=1))
    reject(contraction, [[0]], Q(0), 1, 120)
    reject(contraction, [[SCALE]], Q(1), 1, 120)
    reject(latitude_minimum, 22, Q(1))
    reject(latitude_minimum, 22, Q(1, 2))
    return failures


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mutations", action="store_true")
    args = parser.parse_args()
    raw = DATA.read_bytes()
    data = load_checked(raw)
    for record in data["shells"]:
        shell(record)
        print("S3 N0", record["name"], "t=" + str(record["t"]), "n=" + str(record["n"]))
    for box in data["boxes"]:
        d, t, n = box["d"], box["t"], box["n"]
        m, q, e = prove(box)
        print(
            f"S{d - 1} {comparator(d, t, n)} t={t} n={n} equations={m} "
            f"q<={q}/10^18 eta/r<={e}/10^18"
        )
    latitude_screen()
    bounds = {(5, 5): fifth_power_bound()}
    check(bounds[5, 5] == data["fifth_bound"], "fifth bound")
    for row in data["lower"]:
        bound = linear_bound(row)
        check(bound == row["bound"], "lower-bound receipt")
        bounds[row["d"], row["t"]] = bound
    for d in (4, 5):
        counts = " ".join(f"{t}:{b}" for (e, t), b in sorted(bounds.items()) if e == d)
        print(f"S{d - 1} OBSTRUCTION t:lower {counts}")
    if args.mutations:
        print("Higher-sphere mutations rejected=" + str(mutations(data, raw)))
    sys.stdout.flush()
    flags = ["-I", "-B"] + ["-O"] * sys.flags.optimize
    for warning in sys.warnoptions:
        flags += ["-W", warning]
    subprocess.run(
        [sys.executable, *flags, str(ROOT / "verify_sic_exact.py"), *sys.argv[1:]],
        check=True,
    )


if __name__ == "__main__":
    main()
