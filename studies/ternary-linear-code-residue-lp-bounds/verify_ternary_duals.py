#!/usr/bin/env python3
"""Offline proof kernel for ternary linear-code LP duals. No solver imports, downloads or floating arithmetic."""

import csv
import gzip
import hashlib
import io
import json
import math
import re
import sys
from collections import Counter
from copy import deepcopy
from fractions import Fraction
from functools import lru_cache
from pathlib import Path

ROOT = Path(__file__).resolve().parent
CERT = ROOT / "certificates"
ART = ROOT / "prior_art"
PIN = "1e7bdb0dff6e02516a19c7800ce9001aa1425b48e91ee9b29af8661089568dd5"


def require(condition, msg):
    if not condition:
        raise ValueError(msg)


def ints(*xs):
    require(all(type(x) is int for x in xs), "non-integer datum")


def unique(items):
    d = dict(items)
    require(len(d) == len(items), "duplicate key")
    return d


def bad_number(x):
    raise ValueError("non-integer number " + x)


def parse(text):
    return json.loads(
        text,
        object_pairs_hook=unique,
        parse_float=bad_number,
        parse_constant=bad_number,
    )


def read(name):
    return parse((CERT / (name + ".json")).read_text())


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def receipt_checks():
    count = 0
    for receipt in sorted(ART.glob("*/receipts.jsonl")):
        for line in receipt.read_text().splitlines():
            r = parse(line)
            data = receipt.parent / r["file"]
            require(
                data.stat().st_size == r["bytes"] and sha(data) == r["sha256"],
                "receipt " + str(data),
            )
            require(
                r["url"].startswith(("http://", "https://"))
                and r["utc"].endswith(("Z", "+00:00")),
                "source metadata",
            )
            count += 1
    require(sha(ART / "grassl/gf3.html") == PIN, "wrong live snapshot")
    return count


def tables():
    # Use the cell titles independently of the producer's href parser.
    s = (ART / "grassl/gf3.html").read_text()
    cells = {}
    for n, k, L, U in re.findall(
        r'title="n=(\d+), k=(\d+)"[^>]*>(\d+)(?:-(\d+))?</A>', s
    ):
        n, k, lo, hi = map(int, (n, k, L, U or L))
        require(
            1 <= k <= n <= 243 and (n, k) not in cells and 1 <= lo <= hi <= n,
            "bad Grassl cell",
        )
        cells[n, k] = (lo, hi)
    require(len(cells) == 29646, "Grassl coverage")
    live = {}
    for n in range(20, 121):
        for d in range(8, min(n, 70) + 1):
            live[n, d] = tuple(
                max(k for k in range(1, n + 1) if cells[n, k][side] >= d)
                for side in (0, 1)
            )
    gaps = {(n, k, d) for (n, d), (lo, k) in live.items() if lo < k}
    require(len(live) == 5088 and len(gaps) == 3588, "rectangle changed")
    ref = {key: value[1] for key, value in live.items()}
    for row in csv.DictReader(
        (ART / "literature/differences.csv").read_text().splitlines()
    ):
        key = int(row["n"]), int(row["d"])
        require(int(row["Grassl"]) == live[key][1], "Grassl inversion mismatch")
        ref[key] = int(row["minimum"])
    require(
        sum(ref[key] < u for key, (l, u) in live.items()) == 389, "comparison coverage"
    )
    return gaps, live, ref


@lru_cache(maxsize=5)
def kernel(n):
    # K[j][i] is the coefficient of z^j in (1+2z)^(n-i) (1-z)^i.
    choose = [[math.comb(a, b) for b in range(a + 1)] for a in range(n + 1)]
    result = []
    for x in range(n + 1):
        positive = [c << b for b, c in enumerate(choose[n - x])]
        negative = [(-c if b % 2 else c) for b, c in enumerate(choose[x])]
        result.append(
            [
                sum(
                    negative[b] * positive[j - b]
                    for b in range(max(0, j + x - n), min(j, x) + 1)
                )
                for j in range(n + 1)
            ]
        )
    return tuple(zip(*result))


def spectrum(obj, n):
    require(type(obj) is dict, "sparse vector")
    out = {}
    for key, t in obj.items():
        i = int(key)
        ints(t)
        require(str(i) == key and 1 <= i <= n, "bad vector index")
        if t:
            out[i] = t
    return out


def lp(n, k, d, ex, z, strict=False):
    # Sum A <= t/den. Prove both sides of equality at the optimum.
    t, den, a, alpha, v = z
    ints(n, k, d, t, den, alpha, *ex)
    require(0 < k <= n and 0 < d <= n and min(t, den, alpha) > 0, "LP domain")
    a = spectrum(a, n)
    v = spectrum(v, n)
    require(
        all(i >= d and i not in ex and q > 0 for i, q in a.items()),
        "primal sign/support",
    )
    require(all(q > 0 for q in v.values()), "dual sign")
    K = kernel(n)
    require(den + sum(K[j][0] * q for j, q in v.items()) == t, "dual constant")
    require((alpha + sum(a.values())) * den == alpha * t, "duality gap")
    for i in range(d, n + 1):
        if i in ex:
            continue
        cost = den + sum(q * K[j][i] for j, q in v.items())
        require(cost <= 0, "dual column " + str((n, k, d, i)))
    for j in range(1, n + 1):
        row = K[j]
        val = alpha * row[0] + sum(q * row[i] for i, q in a.items())
        require(val >= 0, "negative transform")
        if not ex and n >= 20 and d >= 8 and (n, k, d) in OPEN:
            if j <= 2:
                require(val == 0, "ordinary optimum misses B1/B2")
    if strict:
        require(t < den * 3**k, "non-strict LP")
    return Fraction(t, den)


@lru_cache(None)
def histograms(h, other):
    # Enumerate diagonal units on exactly r coordinates. Nullity <= other.
    dist = {(1, 0, 0)}
    out = []
    for r in range(h + 1):
        if h - r <= other:
            for block in sorted(dist):
                out.append((r, tuple(z * 3 ** (h - r) for z in block)))
        dist = {
            tuple(x[a] + 2 * x[(a - u) % 3] for a in range(3))
            for x in dist
            for u in (1, 2)
        }
    require(all(sum(v) == 3**h for r, v in out), "rank count")
    return out


@lru_cache(None)
def multiplicity(n, d, r, i, kind):
    N = (1 << i) * math.comb(n, i)
    if kind == "johnson":
        # A fiber has constant weight i and mutual distance >= d.
        cap = 1
        for w in range(1, i + 1):
            if 2 * w >= d:
                cap = (2 * (n - i + w) * cap) // w
        ans = min(N, (3**r - 1) * cap)
        if (r + 1) * i < d:
            ans = min(ans, sum((1 << w) * math.comb(r, w) for w in range(1, i + 1)))
    else:
        require(2 * i < d, "distance required for injectivity")
        ans = min(N, 3**r - 1)
        if (r + 1) * i < d:
            ans = min(ans, (1 << i) * math.comb(r * i, i))
    return ans


def dual_rays(n, k, d, rays, kind):
    ints(n, k, d)
    require(1 <= k < n and 2 <= d <= n - k + 1 and rays, "parameter range")
    K = kernel(n)
    data = []
    for entry in rays:
        if kind == "gauss":
            p, w, z = entry
            L = []
        else:
            p, w, L, z = entry
        ints(*p, *w, z)
        require(len(p) == 3 and len(w) == d - 1 and z > 0, "ray shape")
        for i, a, u, c in L:
            ints(i, a, u, c)
            require(
                0 < i < d and 0 <= a < 3 and abs(u) == 1 and c > 0, "invalid multiplier"
            )
        for j in range(n + 1):
            val = p[j % 3] + sum(q * K[i][j] for i, q in enumerate(w, 1))
            val += sum(c * u * (2 if j % 3 == a else -1) * K[i][j] for i, a, u, c in L)
            require(val == z if j == 0 else val >= 0, "ray column " + str((n, k, d, j)))
        data.append((p, L, z))
    gaps = []
    T = 3 ** (n - k)
    for r, R in histograms(n - k, k):
        best = Fraction(0)
        for p, L, z in data:
            rhs = sum(x * y for x, y in zip(p, R))
            for i, a, u, c in L:
                rhs += (
                    c * multiplicity(n, d, r, i, kind) * max(u * (3 * x - T) for x in R)
                )
            best = max(best, Fraction(z - rhs, z))
        require(best > 0, "rank branch open " + str((n, k, d, r, R)))
        gaps.append(best)
    return min(gaps)


def proof_leaf(n, k, d, db):
    ints(n, k, d)
    require(n >= 0 and k >= 1 and d >= 1, "invalid dependency")
    if sum((d + 3**i - 1) // 3**i for i in range(k)) > n:
        return 0
    if (3**k) * sum(math.comb(n, i) * 2**i for i in range((d - 1) // 2 + 1)) > 3**n:
        return 0
    if n >= 21 and n - k <= 5 and d >= 4:
        return 0
    require((n, k, d) in db, "unproved or forward reference " + str((n, k, d)))
    return db[n, k, d][0]


def residual(n, k, d, ex, db):
    require(ex == sorted(set(ex)), "unordered or duplicate exclusion")
    depth = 0
    for w in ex:
        ints(w)
        require(k >= 2 and d <= w <= n and 2 * w < 3 * d, "residual hypothesis")
        h = (3 * d - 2 * w + 2) // 3
        depth = max(depth, 1 + proof_leaf(n - w, k - 1, h, db))
    return depth


def dependencies(rows):
    db = {}
    for n, k, d, kind, ex, z in rows:
        key = n, k, d
        require(key not in db, "duplicate dependency")
        depth = residual(n, k, d, ex, db)
        if kind == "lp":
            delta = 3**k - lp(n, k, d, ex, z, True)
            gap = delta / 3**k
        else:
            require(kind == "four" and not ex, "unknown dependency")
            gap = dual_rays(n, k, d, z, "fourier")
        db[key] = depth, gap
    return db


def primal_proof(n, k, d, ex, b, mode, rays, db):
    ints(n, k, d, b)
    require(
        0 <= b < k <= n and 1 <= d <= n and mode in ("extend", "primal"),
        "bad primal case",
    )
    depth = residual(n, k, d, ex, db)
    for j in range(1, b + 1):
        depth = max(depth, 1 + proof_leaf(n - j, k - j + 1, d, db))
    K = kernel(n)
    for p, raw, z in rays:
        ints(*p, z)
        w = spectrum(raw, n)
        require(
            len(p) == 3 and all(i <= b or v < 0 for i, v in w.items()),
            "primal multiplier sign",
        )
        for j in [0] + [x for x in range(d, n + 1) if x not in ex]:
            val = p[j % 3] + sum(v * K[i][j] for i, v in w.items())
            require(val == z if j == 0 else val >= 0, "primal ray column")
    gaps = []
    for rank, R in histograms(k, n - k):
        if mode == "extend" and rank == 1 and R[1] == 0:
            require(d % 3 == 2, "invalid extension")
            dep, gap = db[n + 1, k, d + 1]
            depth = max(depth, 1 + dep)
        else:
            gap = max(
                Fraction(z - sum(x * y for x, y in zip(p, R)), max(1, abs(z)))
                for p, w, z in rays
            )
        require(gap > 0, "primal rank branch open")
        gaps.append(gap)
    return min(gaps), depth


def even_bounds(n, k, d, ex, z):
    t, den, _, _, v = z
    M = 3**k
    E = t - M * den
    if E < 0:
        return "", ""
    K = kernel(n)
    w = spectrum(v, n)
    capA = []
    for i in range(d, n + 1):
        if i in ex:
            continue
        price = -den - sum(K[j][i] * q for j, q in w.items())
        if price > 0:
            capA.append((i, 2 * (E // (2 * price))))
    capB = [(j, 2 * (E // (2 * M * q))) for j, q in sorted(w.items())]

    def fmt(items, limit):
        return " ".join(f"{i}={v}" for i, v in items if v < limit)

    return fmt(capA, M - 1), fmt(capB, 3 ** (n - k) - 1)


def verify_special():
    """Verify the projective-line certificate for nonexistence of [79,6,>=51]_3."""
    from fractions import Fraction
    from itertools import combinations_with_replacement

    def require(ok, label):
        if not ok:
            raise ValueError("special [79,6,51] " + label)

    def gr(k, d):
        return sum(-(-d // (3**i)) for i in range(k))

    def residual(n, k, d, w):
        require(k >= 2 and d <= w <= n and 2 * w < 3 * d, "residual hypotheses")
        return n - w, k - 1, d - (2 * w) // 3

    def moments(n, k):
        # Zeroth, first and second weight sums over projective messages.
        # Each column is nonzero, each pair independent.
        require(k >= 2 and n >= 0, "moment hypotheses")
        first = n * 3 ** (k - 1)
        return (3**k - 1) // 2, first, first + 4 * (n * (n - 1) // 2) * 3 ** (k - 2)

    def excess(n, k, d):
        count, first, second = moments(n, k)
        return first - d * count, second - 2 * d * first + d * d * count

    def line_gap(n, k, d, w, vmax, refined=False):
        # For every triple through the fixed point check the majorant
        # P(t)=p0+p1*t+p2*t^2 by direct enumeration.
        count, first, second = moments(n - w, k - 1)
        if refined:
            require((n, k, d, w, vmax) == (79, 6, 51, 63, 63), "refined domain")
            R = residual(n, k, d, w)
            require(R == (16, 5, 9), "first projection")
            m, r, h = residual(*R, 13)
            require((m, r, h) == (3, 4, 1) and m < gr(r, h), "second projection")
            # ((9*(t-9)^2 + 108*(t-9))/5)
            den, p0, p1, p2 = 5, -243, -54, 9
        else:
            c = 2 * w - 3 * d
            den, p0, p1, p2 = 1, c * c, 6 * c, 9
        require(den > 0, "majorant denominator")
        seen = set()
        for a, b, e in combinations_with_replacement(range(d, vmax + 1), 3):
            t, mod = divmod(a + b + e - 2 * w, 3)
            if mod or t < 0 or t > n - w or (refined and t == 13):
                continue
            value = (a - d) ** 2 + (b - d) ** 2 + (e - d) ** 2
            require(
                den * value <= p0 + p1 * t + p2 * t * t, "pointwise line inequality"
            )
            seen.add(t)
        require(bool(seen), "empty line domain")
        if refined:
            require(seen == {9, 10, 11, 12, 14, 15, 16}, "allowed projected weights")
        required = excess(n, k, d)[1] - (w - d) ** 2
        bound = Fraction(p0 * count + p1 * first + p2 * second, den)
        require(required > bound, "strict line separation for w=" + str(w))
        return required - bound

    # The two independent leaves used for shortening and residuals.
    require(76 < gr(5, 51) and 75 < gr(4, 51), "projectivity of [77,5,51]")
    E, V = excess(77, 5, 51)
    require((E, V) == (66, 792), "length 77 moments")
    allowed = set()
    for w in range(51, 78):
        if 2 * w < 153:
            m, r, h = residual(77, 5, 51, w)
            if m < gr(r, h):
                continue
        allowed.add(w)
    require(allowed == {51, 54, 63, 77}, "length 77 spectrum")
    require(line_gap(77, 5, 51, 77, 77) == 76, "length 77 line gap")
    allowed.remove(77)
    require(
        V == 12 * E and all((w - 51) * (w - 63) <= 0 for w in allowed),
        "saturation of the two-weight inequality",
    )
    allowed = {w for w in allowed if (w - 51) * (w - 63) == 0}
    require(allowed == {51, 63} and E % 12 != 0, "integrality contradiction")
    no_77 = (77, 5, 51)

    require(13 < gr(5, 8), "minimum weight 7 is compulsory")
    m, r, h = residual(13, 5, 7, 7)
    require(
        (m, r, h) == (6, 4, 3) and 3**r * (1 + 2 * m) > 3**m,
        "disjoint radius-one spheres",
    )
    no_13 = (13, 5, 7)

    # A dependent pair of columns, including any pair containing a zero,
    # would yield the forbidden length-77 code by shortening.
    n, k, d = 79, 6, 51
    require((n - 2, k - 1, d) == no_77, "projectivity by shortening")
    E, V = excess(n, k, d)
    require((E, V) == (633, 6111), "length 79 moments")
    allowed = set(range(d, n + 1))
    for w in (61, 62, 67):
        m, r, h = residual(n, k, d, w)
        require(m < gr(r, h), "single residual gap")
        allowed.remove(w)
    for w in (64, 65, 66):
        m, r, h = residual(n, k, d, w)
        delete = m - no_13[0]
        require(
            0 <= delete < h and (m - delete, r, h - delete) == no_13,
            "puncturing the residual",
        )
        allowed.remove(w)
    gaps = [line_gap(n, k, d, w, n) for w in range(68, n + 1)]
    require(min(gaps) == 256, "high-weight separation")
    allowed.difference_update(range(68, n + 1))
    require(max(allowed) == 63, "upper weight before refinement")
    gap = line_gap(n, k, d, 63, max(allowed), True)
    require(gap == Fraction(918, 5), "refined separation")
    allowed.remove(63)
    require(all((w - d) ** 2 <= 9 * (w - d) for w in allowed), "last pointwise bound")
    require(V - 9 * E == 414 > 0, "terminal strict separation")
    return "special [79,6,51] PASS, line gaps 76, >=256 and 918/5, terminal gap 414"


def verify_cap():
    """Exact finite exclusion of 21-point caps in PG(4,3)."""
    from itertools import combinations, permutations, product

    def check(b, name):
        if not b:
            raise ValueError("cap proof: " + name)

    # A 21-cap has a hyperplane meeting it at least 9 times.
    # Fraction-free factorial moments count ordered tuples of distinct points.
    size = 21
    m0 = (3**5 - 1) // 2
    m1 = size * ((3**4 - 1) // 2)
    m2 = size * (size - 1) * ((3**3 - 1) // 2)
    m3 = size * (size - 1) * (size - 2) * ((3**2 - 1) // 2)
    for i in range(size + 1):
        p = (8 - i) * (i - 3) * (i - 4)
        check(
            p == 96 - 54 * i + 12 * i * (i - 1) - i * (i - 1) * (i - 2),
            "cubic identity",
        )
        check(i > 8 or p >= 0, "cubic sign")
    check(96 * m0 - 54 * m1 + 12 * m2 - m3 == -144, "moment obstruction")
    check(1 + (3**2 - 1) // 2 < 9, "a plane cannot contain nine cap points")

    def direction(v):
        a = next(x for x in v if x)
        return tuple(a * x % 3 for x in v)

    vectors = list(product(range(3), repeat=4))
    points = {direction(v) for v in vectors if any(v)}
    frame = {v for v in points if sum(v) == 1}
    check(len(points) == 40 and len(frame) == 4, "projective basis")
    others = sorted(points - frame)

    def forbidden(u, v):
        # The other two projective points in the span of u,v.
        return {
            direction(tuple((x + s * y) % 3 for x, y in zip(u, v))) for s in (1, -1)
        }

    on_line = {(u, v): forbidden(u, v) for u in points for v in points if u != v}
    initial = set().union(*(on_line[u, v] for u, v in combinations(frame, 2)))
    sections = set()

    def extend_section(current, candidates):
        if len(current) >= 9:
            sections.add(frozenset(current))
        for i, u in enumerate(candidates):
            if len(current) + len(candidates) - i < 9:
                return
            banned = set().union(*(on_line[u, v] for v in current))
            extend_section(
                current | {u}, [v for v in candidates[i + 1 :] if v not in banned]
            )

    extend_section(frame, [v for v in others if v not in initial])
    totals = {s: sum(len(H) == s for H in sections) for s in set(map(len, sections))}
    check(totals == {9: 144, 10: 24}, "all spanning sections")

    # Each explicitly enumerated image is equivalent under a genuine
    # invertible signed coordinate permutation. No other symmetry is assumed.
    reps = []
    pending = set(sections)
    while pending:
        H = min(pending, key=lambda S: (len(S), sorted(S)))
        reps.append(H)
        for perm in permutations(range(4)):
            for signs in product((1, 2), repeat=4):
                image = frozenset(
                    direction(tuple(s * v[j] % 3 for s, j in zip(signs, perm)))
                    for v in H
                )
                check(image in sections, "invalid section image")
                pending.discard(image)
    check(list(map(len, reps)) == [9, 9, 10], "section representatives")

    # The affine part can be translated to contain the origin. Every fresh
    # pair must avoid H at infinity and every fresh triple must be noncollinear.
    number = {x: i for i, x in enumerate(vectors)}
    check(vectors[0] == (0, 0, 0, 0), "affine origin")
    third = [
        [1 << number[tuple((-a - b) % 3 for a, b in zip(x, y))] for y in vectors]
        for x in vectors
    ]
    nodes = 0
    for H in reps:
        goal = size - len(H)
        allowed = [
            sum(
                1 << j
                for j, y in enumerate(vectors)
                if x != y
                and direction(tuple((a - b) % 3 for a, b in zip(x, y))) not in H
            )
            for x in vectors
        ]

        def extend_affine(chosen, remaining):
            nonlocal nodes
            nodes += 1
            check(len(chosen) < goal, "found a 21-cap")
            while len(chosen) + remaining.bit_count() >= goal:
                bit = remaining & -remaining
                remaining ^= bit
                i = bit.bit_length() - 1
                child = remaining & allowed[i]
                for j in chosen:
                    child &= ~third[i][j]
                extend_affine(chosen + (i,), child)

        extend_affine((0,), allowed[0])
    return (
        "PG(4,3) cap <= 20 PASS, 168 basis-containing sections, 3 orbits, "
        + str(nodes)
        + " affine nodes"
    )


def mutations(db, boost):
    def reject(label, f):
        try:
            f()
        except ValueError as e:
            print("REJECT", label, "-", e)
            return
        raise ValueError("accepted mutation " + label)

    ex, z = boost[49, 27, 15]
    broken = deepcopy(z)
    j = next(iter(broken[4]))
    broken[4][j] += 1
    reject("unit change in multiplier", lambda: lp(49, 27, 15, ex, broken, True))
    reject("remove essential A16 exclusion", lambda: lp(49, 27, 15, [], z, True))
    reject("forward reference to [33,26,5]", lambda: residual(49, 27, 15, [16], {}))
    reject("residual at boundary", lambda: residual(50, 24, 18, [27], db))
    q = next(x for x in read("gauss") if x["n"] == 52)
    reject(
        "omit a rank separator", lambda: dual_rays(52, 38, 9, q["rays"][:1], "gauss")
    )
    f = read("fourier")[0]
    next(row for ray in f["rays"] for row in ray[2])[3] = -1
    reject(
        "negative Fourier multiplier",
        lambda: dual_rays(f["n"], f["k"], f["d"], f["rays"], "fourier"),
    )
    reject("duplicate DAG entry", lambda: dependencies(read("dependencies")[:1] * 2))


def emit(path, rows, build):
    stream = io.StringIO(newline="")
    csv.writer(stream, lineterminator="\n").writerows(rows)
    b = stream.getvalue().encode("ascii")
    if build:
        path.write_bytes(b)
    else:
        require(path.read_bytes() == b, "index mismatch " + path.name)


def lower():
    verified = {}
    for n, k, d, rows in read("lower"):
        ints(n, k, d)
        require(
            len(rows) == k and all(len(x) == n and set(x) <= set("012") for x in rows),
            "generator shape",
        )
        words = [bytes(n)]
        for row in rows:
            v = bytes(map(int, row))
            words += [
                bytes((x + t * y) % 3 for x, y in zip(w, v))
                for w in words
                for t in (1, 2)
            ]
        delta = min(n - x.count(0) for x in words[1:])
        require(
            len(set(words)) == 3**k and delta == d,
            "generator rank or distance " + str((n, k, d, delta)),
        )
        verified[n] = k, d
    print("Enumerated generator matrices PASS", [(n, *v) for n, v in verified.items()])
    return verified


def compact():
    """Small coefficients for the four N1 equality cases. Verify anew."""
    cases = [
        (57, 7, 35, [43], [(62, 8, 1, -226, -340, 5)], (148, 57, 8, 1)),
        (99, 8, 62, [], [(91, 8, 1, -366, -378, -66)], (276, 90, 9, 1)),
        (108, 8, 68, [], [(100, 8, 1, -432, -444, -132)], (351, 99, 9, 1)),
        (
            111,
            8,
            70,
            [],
            [(103, 8, 1, -466, -154, -454), (467, 41, 5, -1787, -1391, -1346)],
            None,
        ),
    ]
    for n, k, d, ex, rows, extension in cases:
        if ex:
            require(
                (n, k, d, ex) == (57, 7, 35, [43])
                and 2 * 43 < 3 * d
                and (n - 43, k - 1, d - 86 // 3) == (14, 6, 7),
                "short proof residual",
            )
            proof_leaf(14, 6, 8, {})
            require((14 - 7, 6 - 1, 7 - 14 // 3) == (7, 5, 3), "nested residual")
            proof_leaf(7, 5, 3, {})
        K = kernel(n)
        cuts = []
        for a, b, c, *p in rows:
            w = [a, b, c]
            require(min(w) >= 0, "compact signs")
            F = [
                p[j % 3] - sum(t * K[i][j] for i, t in enumerate(w, 1))
                for j in range(n + 1)
            ]
            require(
                min(F[j] for j in range(d, n + 1) if j not in ex) >= 0, "compact sign"
            )
            cuts.append((F[0], p))
        slacks = []
        for r, R in histograms(k, n - k):
            if extension and r == 1 and R[1] == 0:
                require(d % 3 == 2, "short proof rank-one condition")
                continue
            slacks.append(max(z - sum(t * x for t, x in zip(p, R)) for z, p in cuts))
        require(min(slacks) > 0, "compact separation")
        if extension:
            den, *v = extension
            U = kernel(n + 1)
            F = [
                den + sum(q * U[i][j] for i, q in enumerate(v, 1)) for j in range(n + 2)
            ]
            require(
                min(v) >= 0 and den > 0 and max(F[d + 1 :]) <= 0 and F[0] < den * 3**k,
                "compact extension LP",
            )
        print(
            "Cubic PASS",
            n,
            k,
            d,
            "min branch gap",
            min(slacks),
            "extension bound",
            Fraction(F[0], den) if extension else "-",
        )


def verify(build):
    global OPEN
    count = receipt_checks()
    OPEN, live, ref = tables()
    print(
        "Snapshot PASS",
        count,
        "HTTP receipts, 29646 Grassl entries, 5088 cells, 3588 open",
    )
    print(verify_cap())
    print(verify_special())
    db = dependencies(read("dependencies"))
    boosted = read("residual")
    boost = {(n, k, d): (ex, z) for n, k, d, ex, z in boosted}
    require(len(boost) == len(boosted) and set(boost) <= OPEN, "residual targets")
    proofs = {}

    def save(n, k, d, new, kind, gap, depth, ex):
        key = n, d
        lo, old = live[key]
        require(
            k == old and lo <= new < old and gap > 0 and key not in proofs,
            "invalid improvement " + str((n, k, d, new, kind)),
        )
        proofs[key] = (new, kind, str(gap), depth, " ".join(map(str, ex)) or "-")

    seen = set()
    front = [
        [
            "n",
            "d",
            "k_lower",
            "k_upper",
            "ordinary_max",
            "residual_zeros",
            "restricted_max",
            "A_even_caps",
            "B_even_caps",
        ]
    ]
    counts = Counter()
    with gzip.open(CERT / "frontier.jsonl.gz", "rt", encoding="ascii") as data:
        for line in data:
            n, k, d, z = parse(line)
            key = n, k, d
            require(key in OPEN and key not in seen, "unexpected ordinary target")
            seen.add(key)
            opt = lp(n, k, d, [], z)
            ex, zz = boost.get(key, ([], None))
            depth = residual(n, k, d, ex, db)
            restricted = lp(n, k, d, ex, zz or z) if ex else opt
            require(restricted <= opt, "non-monotone restriction")
            counts["tighter"] += int(restricted < opt)
            if opt < 3**k:
                u = k - 1
                while opt < 3**u:
                    u -= 1
                save(n, k, d, u, "LP", 3 ** (u + 1) - opt, 0, [])
            elif restricted < 3**k:
                save(n, k, d, k - 1, "Res", 3**k - restricted, depth, ex)
            capA, capB = even_bounds(n, k, d, ex, zz or z)
            counts["A0"] += int(any(z.endswith("=0") for z in capA.split()))
            counts["B0"] += int(any(z.endswith("=0") for z in capB.split()))
            front.append(
                [
                    n,
                    d,
                    live[n, d][0],
                    k,
                    opt,
                    " ".join(map(str, ex)),
                    restricted,
                    capA,
                    capB,
                ]
            )
    require(seen == OPEN, "missing open cells")
    print(
        "Exact optima PASS",
        len(seen),
        "ordinary, B1=B2=0 on all supplied ordinary witnesses,",
        len(boost),
        "with residual zeros,",
        counts["tighter"],
        "strict LP drops",
    )
    print(
        "Rounding PASS",
        counts["A0"],
        "cells with additional A zeros,",
        counts["B0"],
        "with B zeros",
    )
    emit(CERT / "frontier.csv", front, build)
    print(
        "DAG PASS",
        len(db),
        "auxiliary nodes, max auxiliary depth",
        max(x[0] for x in db.values()),
    )
    for kind in ["gauss", "fourier", "johnson"]:
        rows = read(kind)
        total = 0
        for x in rows:
            n, k, d = x["n"], x["k"], x["d"]
            gap = dual_rays(n, k, d, x["rays"], kind)
            total += len(histograms(n - k, k))
            save(n, k, d, k - 1, kind.title(), gap, 0, [])
        print(
            kind,
            "PASS",
            len(rows),
            "cases,",
            total,
            "rank histograms,",
            sum(len(x["rays"]) for x in rows),
            "rays",
        )
    for n, k, d, ex, b, mode, rays in read("primal"):
        gap, depth = primal_proof(n, k, d, ex, b, mode, rays, db)
        save(n, k, d, k - 1, mode.title(), gap, depth, ex)
    save(79, 6, 51, 5, "Lines", 414, 2, [61, 62, 64, 65, 66, 67])
    for n, k, d in [(74, 49, 16), (106, 73, 20)]:
        u, _, gap, h, _ = proofs[n - 1, d - 1]
        require(u == k - 1 and d >= 2, "puncture antecedent")
        save(n, k, d, k - 1, "Puncture", Fraction(gap), h + 1, [])
    claims = [
        [
            "n",
            "d",
            "k_lower",
            "old_k_upper",
            "proved_k_upper",
            "method",
            "gap",
            "depth",
            "residual_zeros",
            "tag",
        ]
    ]
    for (n, d), (u, kind, gap, h, w) in sorted(proofs.items()):
        l, k = live[n, d]
        tag = "N0" if u >= ref[n, d] or (n, d) in PRECEDENT else "N1"
        claims.append([n, d, l, k, u, kind, gap, h, w, tag])
    emit(CERT / "claims.csv", claims, build)
    print("Methods", dict(sorted(Counter(r[5] for r in claims[1:]).items())))
    print(
        "Strict Grassl improvements",
        len(proofs),
        dict(sorted(Counter(r[-1] for r in claims[1:]).items())),
    )
    print(
        "Exact vs table lower", [(r[0], r[1], r[4]) for r in claims[1:] if r[2] == r[4]]
    )
    compact()
    checked = {
        (int(x["n"]), int(x["k"]), int(x["d"]))
        for x in csv.DictReader(
            (ART / "literature/targets.csv").read_text().splitlines()
        )
    }
    require(
        {
            (n, old, d)
            for n, d, l, old, u, kind, gap, h, w, tag in claims[1:]
            if tag == "N1"
        }
        == checked - {(74, 10, 44), (31, 24, 5)},
        "prior scan coverage",
    )
    witnesses = lower()
    require(
        {r[0] for r in claims[1:] if r[2] == r[4]} == set(witnesses),
        "missing construction",
    )
    for n, d, lo, old, u, *_ in claims[1:]:
        if lo == u:
            dim, minimum = witnesses[n]
            require(dim == u and minimum >= d, "lower/upper mismatch")
    mutations(db, boost)
    print("PASS arithmetic and seven semantic mutation tests")


PRECEDENT = {(74, 44)}


def main():
    require(
        sys.argv[1:] in ([], ["--write-indexes"]), "usage: verifier [--write-indexes]"
    )
    build = len(sys.argv) > 1
    verify(build)
    if not build:
        sealed = set()
        for line in (ROOT / "SHA256SUMS").read_text().splitlines():
            digest, name = line.split("  ", 1)
            require(name not in sealed and sha(ROOT / name) == digest, "seal " + name)
            sealed.add(name)
        required = {
            str(p.relative_to(ROOT))
            for f in [ART, CERT]
            for p in f.rglob("*")
            if p.is_file() and "__py" "cache__" not in p.parts
        }
        require(required <= sealed, "unsealed data")
        print("SHA256SUMS PASS")


if __name__ == "__main__":
    main()
