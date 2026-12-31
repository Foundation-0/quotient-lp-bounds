#!/usr/bin/env python3
"""Exact normal-basis and polynomial checks for algebraic WH fiducials."""

import argparse
from copy import deepcopy
from fractions import Fraction
import hashlib
import json
from math import gcd, isqrt
from pathlib import Path

DATA = Path(__file__).resolve().parent / "results"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def prime(n):
    return n > 1 and all(n % s for s in range(2, isqrt(n) + 1))


def mul(u, v, S):
    if len(u) == 2:
        a, b = u
        x, y = v
        return (a * x + S * b * y, a * y + b * x)
    a, b, c, e = u
    x, y, z, w = v
    F = S // 2
    return (
        a * x + 2 * b * y + F * c * z + S * e * w,
        a * y + b * x + F * (c * w + e * z),
        a * z + c * x + 2 * (b * w + e * y),
        a * w + e * x + b * z + c * y,
    )


def add(u, v):
    return tuple(a + b for a, b in zip(u, v))


def times(a, v):
    return tuple(a * x for x in v)


def sign(u, S):
    if len(u) == 4:
        a, b, c, e = u
        y, z = sign((a, b), 2), sign((c, e), 2)
        if y * z >= 0:
            return y or z
        return y * sign(
            (a * a + 2 * b * b - (S // 2) * (c * c + 2 * e * e), 2 * a * b - S * c * e),
            2,
        )
    a, b = u
    if a * b >= 0:
        return (a + b > 0) - (a + b < 0)
    return (1 if a > 0 else -1) * (1 if a * a > S * b * b else -1)


def rotate(v, i):
    j = i % len(v)
    return v[-j:] + v[:-j]


def normal_ring(data):
    # z_i z_j = sum_k T[i,j,k] z_k / D, over the listed real base.
    S = data["radicand"]
    require(S > 1 and isqrt(S) ** 2 < S, "quadratic base")
    D = data["denominator"]
    rows = [[tuple(r) for r in row] for row in data["products"]]
    n = len(rows[0])
    h = n // 2
    special = data["dimension"] == 39

    def op(i, j):
        if special:
            return (i + j) % 4 + 4 * ((i // 4 + j // 4) % 2)
        return (i + j) % n

    def translate(v, i):
        if not special:
            return rotate(v, i)
        return [v[op(j, -(i % 4) % 4 + 4 * (i // 4))] for j in range(8)]

    require(
        D > 0
        and n == 2 * h
        and n >= 2
        and len(rows) == (8 if special else h + 1)
        and all(len(v) == n for v in rows),
        "normal basis shape",
    )
    if special:
        require(n == 8, "product group order")
    else:
        rows.extend(rotate(rows[n - j], j) for j in range(h + 1, n))
    neg = [next(j for j in range(n) if op(i, j) == 0) for i in range(n)]
    T = [[translate(rows[op(j, neg[i])], i) for j in range(n)] for i in range(n)]
    require(all(rows[j] == T[j][0] for j in range(n)), "commutativity")
    width = len(rows[0][0])
    require(width == 2 or (width == 4 and S in (10, 26)), "base field")
    unit = (1,) + (0,) * (width - 1)
    require(all(len(r) == width for row in rows for r in row), "base width")

    # Exact simultaneous integer dot products for multiplication by D*z_0.
    # Use a common radix for short vectors. Reject a carry even in the
    # highest digit. Larger powers use the direct routine below.
    bound = max(26, S) * max(abs(c) for col in rows for r in col for c in r)
    bits = 3 * (n * width * bound).bit_length() + 2
    limit = 1 << (bits - 1)
    mask = 2 * limit - 1
    packed = []
    for col in rows:
        for j in range(width):
            digits = [c for v in col for c in mul(v, rotate(unit, j), S)]
            packed.append(sum(c << (bits * k) for k, c in enumerate(digits)))

    def left(i, v):
        x = [c for t in translate(v, neg[i]) for c in t]
        if bound * sum(map(abs, x)) < limit:
            a = sum(c * m for c, m in zip(x, packed))
            out = []
            for _ in range(n):
                part = []
                for _ in range(width):
                    c = ((a + limit) & mask) - limit
                    part.append(c)
                    a = (a - c) >> bits
                out.append(tuple(part))
            require(a == 0, "packed multiplication overflow")
            return translate(out, i)
        return [
            tuple(map(sum, zip(*(mul(q, t, S) for q, t in zip(v, col)))))
            for col in zip(*T[i])
        ]

    # Associativity on all basis triples follows by translation and commutativity.
    # Cache the normalized triples z_0 (z_a z_b).
    triples = {}

    def triple(i, j):
        key = tuple(sorted((neg[i], op(j, neg[i]))))
        if key not in triples:
            triples[key] = left(0, T[key[0]][key[1]])
        return translate(triples[key], i)

    for i in range(n):
        for j in range(i):
            require(triple(i, j) == triple(j, i), "associativity")

    # Find t with sum_j z_j = t*1 by its action on z_0.
    u = left(0, [unit] * n)
    require(u[1:] == [(0,) * width] * (n - 1) and any(u[0]), "unit")
    t = tuple(Fraction(x, D) for x in u[0])

    def check_place(place):
        p, *roots, k = place
        require(prime(p) and (2 * S * D) % p and 0 < k < n, "residue prime")
        if width == 2:
            (r,) = roots
            require((r * r - S) % p == 0, "residue place")
            images = (1, r)
        else:
            r, s = roots
            require(
                (r * r - 2) % p == (s * s - S // 2) % p == 0,
                "biquadratic residue place",
            )
            images = (1, r, s, r * s)

        def residue(v):
            return sum(a * b for a, b in zip(v, images)) % p

        require(residue(u[0]), "residue unit")
        inv = pow(D, -1, p)
        M = [[[(residue(t) * inv) % p for t in q] for q in row] for row in T]

        def modprod(x, y):
            v = [0] * n
            for i, a in enumerate(x):
                for j, b in enumerate(y):
                    if a and b:
                        for l, c in enumerate(M[i][j]):
                            v[l] += a * b * c
            return [x % p for x in v]

        e = [1] + [0] * (n - 1)
        y = e
        for b in bin(p)[3:]:
            y = modprod(y, y)
            if b == "1":
                y = modprod(y, e)
        require(y == rotate(e, k), "Frobenius")
        return k

    places = data["frobenius"] if special else [data["frobenius"]]
    reached = {0}
    for place in places:
        k = check_place(place)
        for _ in range(n):
            reached.update([op(i, k) for i in reached])
    require(len(reached) == n, "Frobenius generators")
    # A nilpotent cannot survive a bijective Frobenius reduction. Every
    # idempotent is fixed by each tested Frobenius and hence is scalar.
    return T, t, left


def phase_polynomial(T, t, left, D, S, rho):
    n = len(T)
    h = n // 2
    # Power sums of U = -z_0^2/rho over K. Trace of each z_i is t.
    width = len(rho)
    unit = (1,) + (0,) * (width - 1)
    v = [unit] + [(0,) * width] * (n - 1)
    denom = 1
    scale = unit
    a, b = rho[0], rho[-1]
    c = (
        (Fraction(-a, a * a - S * b * b),)
        + (0,) * (width - 2)
        + (Fraction(b, a * a - S * b * b),)
    )
    powers = []
    for j in range(n):
        for _ in range(1 if j == 0 else 2):
            v = left(0, v)
            denom *= D
            common = gcd(denom, *(x for vj in v for x in vj))
            if common > 1:
                v = [tuple(x // common for x in vj) for vj in v]
                denom //= common
        scale = mul(scale, c, S)
        moment = tuple(Fraction(sum(row), denom) for row in zip(*v))
        powers.append(mul(mul(moment, t, S), scale, S))
    # Newton identities, highest coefficient first.
    poly = [unit]
    for j in range(1, n + 1):
        tot = (0,) * width
        for i in range(j):
            tot = add(tot, mul(poly[i], powers[j - i - 1], S))
        poly.append(tuple(Fraction(-x, j) for x in tot))
    # Distinct conjugates over the base and trivial stabilizer of the
    # polynomial under quadratic (or biquadratic) sign changes.
    require(all(T[0][0] != T[i][i] for i in range(1, n)), "relative degree")
    for bits in range(1, width):
        require(
            any(
                x
                for row in poly
                for i, x in enumerate(row)
                if (i & bits).bit_count() % 2
            ),
            "absolute degree",
        )
    require(poly == poly[::-1], "reciprocal polynomial")

    # H(Y) = Y^h R(Y+1/Y). A sign change of R on [-2,2] puts U on the circle.
    def test_at(x):
        a, b = 2, x
        out = poly[h]
        for j in range(1, h + 1):
            out = add(out, times(b, poly[h - j]))
            a, b = b, x * b - a
        return sign(out, S)

    require({-1, 1} <= {test_at(x) for x in range(-2, 3)}, "complex place")
    # Norm, eliminating the highest square root at each pass.
    f = poly
    while width > 1:
        new = []
        for j in range(2 * len(f) - 1):
            v = (0,) * width
            for i in range(max(0, j + 1 - len(f)), min(len(f), j + 1)):
                x = f[j - i]
                y = x[: width // 2] + times(-1, x[width // 2 :])
                v = add(v, mul(y, f[i], S if width == len(rho) else 2))
            require(not any(v[width // 2 :]), "norm")
            new.append(v[: width // 2])
        f = new
        width //= 2
    require(f[-1][0] == 1 and all(x.denominator == 1 for (x,) in f), "algebraic unit")
    return [int(x) for (x,) in f]


def check_diagonal(d, S, rho):
    # The diagonal moments follow from |z_i|^2=rho and |zero|^2=rho^2.
    s = mul(rho, rho, S)
    norm = add(s, times(d - 1, rho))
    target = mul(norm, norm, S)
    diag = add(mul(s, s, S), times(d - 1, s))
    off = add(times(2, mul(rho, s, S)), times(d - 2, s))
    require(
        times(d + 1, diag) == times(2, target) and times(d + 1, off) == target,
        "diagonal",
    )


def prime_sic(data):
    d = data["dimension"]
    g = data["generator"]
    D = data["denominator"]
    S = data["radicand"]
    r = isqrt((d + 1) // S)
    width = len(data["products"][0][0])
    rho = (2,) + (0,) * (width - 2) + (r,)
    zero = tuple(data["zero"])
    require(
        prime(d) and r * r * S == d + 1 and mul(zero, zero, S) == mul(rho, rho, S),
        "prime orbit amplitudes",
    )
    T, t, left = normal_ring(data)
    n = len(T)
    require((d - 1) % (3 * n) == 0 and ((d - 1) // n) % 2 == 1, "orbit lengths")
    require(
        len(set(T[0][n // 2])) == 1 and mul(t, T[0][n // 2][0], S) == times(D, rho),
        "paired modulus",
    )
    phase = phase_polynomial(T, t, left, D, S, rho)
    # Labels store the index of z_j. A negative index denotes the central value.
    label = [-1] * d
    for j in range(d - 1):
        u = pow(g, j, d)
        require(u and label[u] == -1, "multiplicative generator")
        label[u] = j % n
    a = pow(g, (d - 1) // 3, d)
    require(
        a != 1
        and (a * a + a + 1) % d == 0
        and all(label[i] == label[a * i % d] for i in range(d)),
        "Zauner action",
    )
    check_diagonal(d, S, rho)
    # G(1,k) suffices by Galois covariance. Cache products modulo cyclic
    # relabelling. Each value is scaled by D^3, including the zero label.
    cache = {}
    third = {}

    def quartic(indices):
        indices = sorted(i for i in indices if i >= 0)
        spec, shift = min(
            (tuple(sorted((j - i) % n for j in indices)), i) for i in indices
        )
        if spec not in cache:
            if len(spec) > 2:
                key = spec[1:3]
                if key not in third:
                    third[key] = left(key[1], T[0][key[0]])
                v = third[key]
                if len(spec) == 4:
                    v = left(spec[3], v)
            elif len(spec) == 2:
                v = T[0][spec[1]]
            else:
                v = [(1,) + (0,) * (width - 1)] + [(0,) * width] * (n - 1)
            for _ in range(4 - len(spec)):
                v = [mul(w, times(D, zero), S) for w in v]
            cache[spec] = v
        return rotate(cache[spec], shift)

    # Replacing k by -k conjugates the sum. Exchanging the two shifts
    # then scaling by k^{-1} gives an equivalent identity.
    tested = set()
    for k in range(1, d):
        if k in tested:
            continue
        inv = pow(k, -1, d)
        tested.update((k, d - k, inv, d - inv))
        totals = [[0] * width for _ in range(n)]
        for i in range(d):
            vals = quartic(
                (label[i], label[(i + 1 + k) % d], label[-i - 1], label[(-i - k) % d])
            )
            for row, coeffs in zip(totals, vals):
                for j, c in enumerate(coeffs):
                    row[j] += c
        require(not any(map(any, totals)), "fourth moments")
    return phase


def monomial_product(U, V):
    # Each entry (j,b) in row i means (Uv)_i = sqrt(-1)^b v_j.
    return tuple((V[j][0], (b + V[j][1]) % 4) for j, b in U)


def four_operators():
    X = ((1, 1), (0, 2), (3, 1), (2, 0))
    Z = ((2, 2), (3, 3), (0, 1), (1, 2))
    U = ((1, 0), (2, 0), (0, 0), (3, 0))
    I = tuple((i, 0) for i in range(4))

    def scalar(A, t):
        return tuple((i, (j + t) % 4) for i, j in A)

    def power(A, n):
        r = I
        for _ in range(n):
            r = monomial_product(A, r)
        return r

    def op(a, b):
        return monomial_product(power(X, a), power(Z, b))

    require(
        monomial_product(Z, X) == scalar(op(1, 1), 3)
        and power(X, 4) == power(Z, 4) == scalar(I, 2),
        "four-dimensional WH",
    )
    require(power(U, 3) == I, "permutation order")
    for V, W in ((X, scalar(op(0, 3), 1)), (Z, scalar(op(1, 3), 2))):
        require(monomial_product(U, V) == monomial_product(W, U), "order-three action")
    return [op(a, b) for a in range(4) for b in range(4)]


def tensor_sic(data):
    # H_4 times H_13 is the cyclic WH system up to phases and relabelling.
    require(
        (data["dimension"], data["generator"], data["radicand"]) == (52, 7, 53),
        "tensor parameters",
    )
    T, t, left = normal_ring(data)
    S, D, n = 53, data["denominator"], len(T)
    rho = (2, 1)
    require(
        n == 12 and len(set(T[0][6])) == 1 and mul(t, T[0][6][0], S) == (D, 0),
        "beta modulus",
    )
    phase = phase_polynomial(T, t, left, D, S, (1, 0))

    # Coordinates in the normal basis with common denominator L.
    a, b = t
    inv = (Fraction(a, a * a - S * b * b), Fraction(-b, a * a - S * b * b))
    den, A = data["alpha"]
    require(den > 0 and len(A) == n and A == rotate(A, 4), "short cycle")
    L = den * inv[0].denominator * inv[1].denominator
    one = tuple(int(c * L) for c in inv)
    require(mul(one, t, S) == (L, 0), "scaling")
    alpha = [times(L // den, c) for c in A]
    vectors = [rotate([(L, 0)] + [(0, 0)] * 11, i) for i in range(n)]
    vectors += [rotate(alpha, i) for i in range(4)]
    vectors += [[one] * n, [mul(one, (-2, -1), S)] * n]

    def matrix(v):
        # Product by D times the supplied numerator vector.
        return [left(i, v) for i in range(n)]

    matrices = [matrix(v) for v in vectors]

    def step(v, i):
        a, b = [0] * n, [0] * n
        for (x, y), col in zip(v, matrices[i]):
            if x or y:
                for j, (u, w) in enumerate(col):
                    a[j] += x * u + S * y * w
                    b[j] += x * w + y * u
        return list(zip(a, b))

    require(step(alpha, 14) == [times(D * L, mul(one, rho, S))] * n, "alpha modulus")
    g = data["generator"]
    labels = {pow(g, i, 13): i for i in range(n)}
    require(len(labels) == n, "tensor generator")
    v = [[16] + [(labels[j] + 4 * r) % n for j in range(1, 13)] for r in range(3)]
    v.append([17] + [12 + labels[j] % 4 for j in range(1, 13)])
    delta = pow(g, 4, 13)
    require(
        delta != 1
        and (delta**2 + delta + 1) % 13 == 0
        and all(
            v[r][delta * j % 13] == v[s][j]
            for r, s in enumerate((1, 2, 0, 3))
            for j in range(13)
        ),
        "tensor Zauner",
    )
    conjugate = [(i + 6) % 12 for i in range(12)] + [14, 15, 12, 13, 16, 17]
    require(
        all(rotate(w, 6) == vectors[conjugate[i]] for i, w in enumerate(vectors)),
        "tensor conjugation",
    )
    # The fourth row is multiplied by u, where u^2=(2-sqrt(53))/49.
    # Every product has overall denominator D^3 L^4 49^2.
    scalars = ((49**2, 0), (98, -49), (57, -4))
    memo = {}

    def quartic(term):
        key = tuple(sorted(term))
        if key not in memo:
            val = vectors[key[0]]
            for i in key[1:]:
                val = step(val, i)
            count = sum(i in (12, 13, 14, 15, 17) for i in key)
            memo[key] = count % 2, [mul(x, scalars[count // 2], S) for x in val]
        return memo[key]

    target = times(D**3 * L**3 * 49**2, mul(one, mul((53, 1), (53, 1), S), S))
    # For each 4-dimensional displacement, autocorrelate the coefficients
    # of the 13-dimensional clock. Only shifts 0,1 are needed by covariance.
    for index, F in enumerate(four_operators()):
        for shift in (0, 1):
            terms = []
            for j in range(13):
                row = []
                for r, (c, p) in enumerate(F):
                    x, y = v[r][(j + shift) % 13], v[c][j]
                    row.append((conjugate[x], y, p + 2 * (r == 3), (r == 3) + (c == 3)))
                terms.append(row)
            for lag in range(7):  # negative lags are conjugate
                total = [[[0, 0] for _ in range(n)] for _ in range(4)]
                for j, row in enumerate(terms):
                    for x, y, m, k in row:
                        for z, w, l, _ in terms[(j + lag) % 13]:
                            power, vals = quartic((conjugate[x], conjugate[y], z, w))
                            e = (l - m + 2 * k) % 4
                            signum = 1 if e < 2 else -1
                            for cell, (aa, bb) in zip(total[2 * power + e % 2], vals):
                                cell[0] += signum * aa
                                cell[1] += signum * bb
                expected = times(int(lag == 0) + 4 * int(index == shift == 0), target)
                require(
                    all(times(53, t) == expected for t in total[0])
                    and not any(any(t) for row in total[1:] for t in row),
                    "tensor fourth moments",
                )
    return phase


def composite_sic(data):
    # The multiplicative units modulo 39 act through C4 x C2. The second
    # factor is negation of the index and complex conjugation of the entry.
    require((data["generator"], data["radicand"]) == (2, 10), "composite parameters")
    T, t, left = normal_ring(data)
    D, S = data["denominator"], 10
    rho = (2, 0, 0, 2)
    require(
        len(set(T[0][4])) == 1 and mul(t, T[0][4][0], S) == times(D, rho),
        "composite paired modulus",
    )
    phase = phase_polynomial(T, t, left, D, S, rho)

    def translate(v, i):
        return [v[((j - i) % 4) + 4 * ((i // 4 + j // 4) % 2)] for j in range(8)]

    L = 328
    B = [[(L, 0, 0, 0)] + [(0, 0, 0, 0)] * 7]
    for den, vec in data["vectors"]:
        require(den > 0 and L % den == 0 and len(vec) == 8, "exceptional coordinates")
        B.append([times(L // den, c) for c in vec])
    require(
        len(B) == 4 and len(set(B[3])) == 1 and mul(t, B[3][0], S) == times(-L, rho),
        "central coordinate",
    )
    coords = {}
    for r, v in zip((1, 3, 13, 0), B):
        for i, a in enumerate((1, 2, 4, 8, -1, -2, -4, -8)):
            for j in (1, 16, 22):
                k = r * a * j % 39
                value = translate(v, i)
                require(coords.setdefault(k, value) == value, "stabilizer")
    require(
        len(coords) == 39 and pow(16, 3, 39) == 1 and (16 * 16 + 16 + 1) % 39 == 0,
        "composite Zauner",
    )
    require(
        all(
            translate(v, 4) == coords[-k % 39] and translate(v, 1) == coords[2 * k % 39]
            for k, v in coords.items()
        ),
        "composite covariance",
    )
    vectors = list({tuple(v) for v in coords.values()})
    label = [vectors.index(tuple(coords[k])) for k in range(39)]
    matrices = [[left(i, v) for i in range(8)] for v in vectors]

    def step(v, i):
        return [
            tuple(map(sum, zip(*(mul(q, t, S) for q, t in zip(v, col)))))
            for col in zip(*matrices[i])
        ]

    # For j != 0, |x_j|^2 = rho. The -rho at the origin encodes
    # -L*rho in the basis. The two diagonal sums are checked separately.
    for j in range(1, 39):
        require(
            step(coords[j], label[-j]) == [times(-D * L, x) for x in B[3]],
            "composite amplitudes",
        )
    check_diagonal(39, S, rho)
    memo = {}
    for r in (1, 3, 13):
        for k in range(1, 20):
            terms = []
            for i in range(39):
                key = tuple(
                    sorted(label[j % 39] for j in (i, -i - r, -i - k, i + r + k))
                )
                if key not in memo:
                    v = vectors[key[0]]
                    for a in key[1:]:
                        v = step(v, a)
                    memo[key] = tuple(c for row in v for c in row)
                terms.append(memo[key])
            require(not any(map(sum, zip(*terms))), "composite fourth moments")
    return phase


DIGEST = {
    39: "3d055b774b57c3b3143ff69647ab63846bb8bb5ff41bc902594611fad595929a",
    52: "618d209e94ff26805bf7ec89d2319a4b172b50e6a3e0bb60f786487d113ea836",
    67: "87dce63ac154d7e2287c91049cde780bc76a9c5589638cec375bfe92706a694e",
    103: "9f7f475a2fb93f40a44fd2ff5039b7cbb0d443dc2d44f826df6ce3e4360a5924",
    199: "7e6d41bf86e3a9d72359ebd100b93eb8b3aac862a3580651b0160b407ead1791",
}


def validate_bytes(raw, d):
    require(hashlib.sha256(raw).hexdigest() == DIGEST[d], "certificate digest")


def verify(data, d):
    require(data["dimension"] == d, "dimension")
    phase = {39: composite_sic, 52: tensor_sic}.get(d, prime_sic)(data)
    require(phase == data["phase_polynomial"], "unit polynomial")
    return len(phase) - 1


def mutations(raw, d):
    data = json.loads(raw)
    count = 0

    def reject(func, *args):
        nonlocal count
        try:
            func(*args)
        except ValueError:
            count += 1
            return
        raise RuntimeError("undetected SIC mutation")

    broken = deepcopy(data)
    broken["products"][0][0][0] += 1
    reject(verify, broken, d)
    broken = deepcopy(data)
    if d == 39:
        broken["frobenius"].pop()
    else:
        broken["frobenius"][-1] = 0
    reject(normal_ring, broken)
    broken = deepcopy(data)
    if d == 39:
        broken["vectors"][0][1][2][1] += 1
    elif d == 52:
        for j in range(0, 12, 4):
            broken["alpha"][1][j][0] += 1
    else:
        broken["zero"][0] -= 1
    reject(verify, broken, d)
    reject(validate_bytes, raw + b" ", d)
    if d in (67, 199):
        # A norm-preserving central sign change passes the field and diagonal
        # tests. It must fail the independent off-diagonal WH conditions.
        altered = dict(data, zero=[-x for x in data["zero"]])
        try:
            verify(altered, d)
        except ValueError as ex:
            require(str(ex) == "fourth moments", "wrong mutation path")
            count += 1
        else:
            raise RuntimeError("undetected sign change")
        reject(verify, dict(data, generator=1), d)
    if d == 52:
        altered = deepcopy(data)
        altered["phase_polynomial"][1] += 1
        reject(verify, altered, d)
    return count


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mutations", action="store_true")
    options = parser.parse_args()
    count = 0
    for d in DIGEST:
        raw = (DATA / f"sic{d}.json").read_bytes()
        validate_bytes(raw, d)
        data = json.loads(raw)
        degree = verify(data, d)
        print(
            f"SIC N0 d={d} rays={d * d} nonidentity={d * d - 1} unit_degree={degree} order=3"
        )
        if options.mutations:
            count += mutations(raw, d)
    if options.mutations:
        print(f"SIC mutations rejected={count}")


if __name__ == "__main__":
    main()
