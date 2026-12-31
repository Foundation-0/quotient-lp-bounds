#!/usr/bin/env python3
"""Independent, offline integer verifier. No discovery code is imported."""

import csv
import hashlib
import json
import sys
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations
from math import comb as C, factorial as fac, prod
from pathlib import Path

ROOT = Path(__file__).resolve().parent


class Invalid(ValueError):
    pass


def require(test, detail):
    if not test:
        raise Invalid(detail)


def integer(x, lower=0, upper=None):
    require(type(x) is int and lower <= x and (upper is None or x <= upper), "integer domain")
    return x


def fields(record, names):
    require(type(record) is dict and set(record) == set(names.split()), "object fields")


def no_decimal(s):
    raise Invalid("nonintegral JSON number")


def unique(items):
    result = dict(items)
    require(len(result) == len(items), "duplicate field")
    return result


def read(path):
    return json.loads(
        path.read_bytes(),
        parse_float=no_decimal,
        parse_constant=no_decimal,
        object_pairs_hook=unique,
    )


@cache
def zonal(m, degree, left, right, common):
    # Choose the four sets of points first, then arrange the paired slots.
    neither = m - left - right + common
    return fac(degree) * sum(
        (-1) ** neg
        * fac(degree - neg)
        * fac(neg)
        * C(common, degree - neg)
        * C(neither, degree - neg)
        * C(left - common, neg)
        * C(right - common, neg)
        for neg in range(degree + 1)
    )


def pair_kernel(n, w, r, i):
    if w:
        e = sum(
            (-1) ** (i - h) * C(w - h, i - h) * C(w - r, h) * C(n - w + h - r, h)
            for h in range(i + 1)
        )
        k = zonal(n, r, w, w, w - i)
        require(k * C(w, i) * C(n - w, i) == e * zonal(n, r, w, w, w), "Hahn identity")
        return k
    prev, cur = 0, 1
    for j in range(r):
        num = (n - 2 * i) * cur - (n - j + 1) * prev
        require(num % (j + 1) == 0, "Krawtchouk recurrence")
        prev, cur = cur, num // (j + 1)
    require(
        cur == sum((-1) ** t * C(i, t) * C(n - i, r - t) for t in range(r + 1)),
        "Krawtchouk identity",
    )
    return cur


@cache
def shorten(blocks, d):
    # Constant coordinates and block complements have no effect on distances.
    if sum(k for _, k in blocks) * 2 < d:
        return 1
    dist = sum(Q(2 * k * (m - k), m) for m, k in blocks)
    candidates = [d // (d - dist)] if dist < d else []
    for h, (m, k) in enumerate(blocks):
        for remaining, den in ((k - 1, k), (k, m - k)):
            rest = list(blocks)
            del rest[h]
            t = min(remaining, m - 1 - remaining)
            if t:
                rest.append((m - 1, t))
            candidates.append(m * shorten(tuple(sorted(rest)), d) // den)
    return min(candidates)


def base_cap(lengths, counts, d):
    return shorten(
        tuple(sorted((m, min(u, m - u)) for m, u in zip(lengths, counts) if u and m > u)), d
    )


def types(n, d, w):
    # Swapping the three labelled words gives bijections between ordered types.
    radii = [0] + (list(range(d // 2, w + 1)) if w else list(range(d, n + 1, 2)))
    entries = {}
    for a, b, c in combinations_with_replacement(radii, 3):
        if a + b < c:
            continue
        if w:
            low = max(0, w - a - b)
            high = min(w - c, n - a - b - c)
        else:
            low, high = 0, 0 if a + b + c <= 2 * n else -1
        for core in range(low, high + 1):
            variants = []
            for i, j, k in sorted(set(permutations((a, b, c)))):
                if w:
                    common = (core + i + j - w, w - core - k)
                else:
                    common = ((i + j - k) // 2,)
                variants.append((i, j, k, common))
            entries[a, b, c, core] = variants
    return radii, entries


def triple(doc):
    fields(doc, "family n d w upper scale weights blocks")
    n = integer(doc["n"], 4, 36)
    d = integer(doc["d"], 4, min(12, n))
    w = integer(doc["w"], 0, n // 2)
    require(
        d % 2 == 0
        and (
            (w >= d // 2 and doc["family"] == "cw")
            or (w == 0 and n <= 28 and doc["family"] == "bin")
        ),
        "triple parameters",
    )
    M = integer(doc["upper"], 1) + 1
    scale = integer(doc["scale"], 1)
    lengths = (w, n - w) if w else (n,)
    radii, entries = types(n, d, w)
    pairs = {i: (0, i, i, w - i if w else 0) for i in radii}
    origin = pairs[0]
    co = Counter({k: scale for k in pairs.values()})
    for name, *params, z in doc["weights"]:
        require(type(z) is int and (name == "mass" or z >= 0), "dual sign")
        for arg in params:
            integer(arg)
        if name == "lp":
            (r,) = params
            integer(r, 1, w or n)
            for i, key in pairs.items():
                co[key] += z * pair_kernel(n, w, r, i)
        elif name in ("shift", "sub"):
            a, b, h = params
            if w:
                require(a <= w and b <= n - w, "subword lengths")
                slots = C(n, b) * C(n - b, a)
                use = {i: C(w - i, a) * C(n - w - i, b) for i in pairs}
            else:
                require(a <= n and b == 0 and name == "shift", "binary fiber")
                slots = C(n, a) * 2**a
                use = {i: C(n - i, a) for i in pairs}
            if name == "shift":
                for i, key in pairs.items():
                    co[key] += z * (M * M * use[i] + h * (h + 1) * slots - (2 * h + 1) * M * use[0])
            else:
                require(h == base_cap((n - a - b,), (w - a,), d), "shortening bound")
                co[origin] += z * h * use[0]
                for i, key in pairs.items():
                    co[key] -= z * use[i]
        elif name == "odd":
            (r,) = params
            require(not w and M % 2 and 1 <= r <= n, "odd Walsh sum")
            for i, key in pairs.items():
                co[key] += z * (M * M * pair_kernel(n, 0, r, i) - C(n, r))
        elif name == "split":
            i, j, k, h = params
            key = (*sorted((i, j, k)), 0)
            require(not w and key in entries and min(i, j, k) > 0, "split type")
            a = (j + i - k) // 2
            require(h == base_cap((i, n - i), (a, j - a), d), "split bound")
            co[pairs[i]] += z * h
            co[key] -= z
        elif name == "mass":
            (i,) = params
            require(i in pairs and i > 0, "mass shell")
            co[pairs[i]] -= z * M
            for key, variants in entries.items():
                co[key] += z * sum(u == i for u, _, _, _ in variants)
        elif name in ("cap", "cap2", "shell"):
            i, h = params
            require(i in pairs and i > 0, "unknown shell")
            if name != "shell":
                require(h == base_cap(lengths, (i,) * len(lengths), d), "shell cap")
            if name == "cap":
                co[origin] += z * h
                co[pairs[i]] -= z
            else:
                co[pairs[i]] += z * (h if name == "cap2" else -2 * h - 1)
                if name == "shell":
                    co[origin] += z * h * (h + 1)
                for key, variants in entries.items():
                    co[key] += (-z if name == "cap2" else z) * sum(
                        u == v == i for u, v, _, _ in variants
                    )
        else:
            raise Invalid("unknown inequality")
    require(type(doc["blocks"]) is list and doc["blocks"], "missing PSD blocks")
    for degrees, factors in doc["blocks"]:
        outside = degrees[:1] == ["outside"]
        if outside:
            require(not w, "binary outside block")
            degrees = degrees[1:]
        require(len(degrees) == len(lengths) and factors, "PSD dimension")
        for r, m in zip(degrees, lengths):
            integer(r, 0, m // 2)
        shells = range(2, n + 1, 2) if outside else radii
        idx = {
            i: p
            for p, i in enumerate(
                i for i in shells if all(min(i, m - i) >= r for m, r in zip(lengths, degrees))
            )
        }
        require(idx, "empty block")
        # Rectangular L, nonnegative diagonal D. Multiply out L D L^T.
        G = [[0] * len(idx) for _ in idx]
        for diag, col in factors:
            integer(diag)
            require(len(col) == len(idx) and all(type(x) is int for x in col), "PSD vector")
            for u, x in enumerate(col):
                for v, y in enumerate(col):
                    G[u][v] += diag * x * y
        if outside:
            # All even origins at distances i,j from two words k apart.
            for k, key in pairs.items():
                for u in range(k + 1):
                    for v in range(n - k + 1):
                        i = u + v
                        j = k - u + v
                        if i in idx and j in idx:
                            co[key] += (
                                C(k, u)
                                * C(n - k, v)
                                * G[idx[i]][idx[j]]
                                * zonal(n, degrees[0], i, j, v)
                            )
        for key, variants in entries.items():
            for i, j, _, common in variants:
                if i in idx and j in idx:
                    co[key] += (
                        (-1 if outside else 1)
                        * G[idx[i]][idx[j]]
                        * prod(zonal(m, r, i, j, t) for m, r, t in zip(lengths, degrees, common))
                    )
    # The ordered all-distinct triples have mass (M-1)(M-2).
    require(set(co) <= set(entries), "spurious variable")
    pair_max = max(co[k] for i, k in pairs.items() if i)
    tri_max = max((Q(co[k], len(v)) for k, v in entries.items() if k[0]), default=0)
    ceiling = co[origin] + (M - 1) * pair_max + (M - 1) * (M - 2) * tri_max
    gap = Q(M * scale - ceiling, scale)
    require(gap > 0, f"dual fails at {M}, slack in millionths {gap * 10**6 // 1}")
    return gap


@cache
def partitions(n):
    if not n:
        return ((),)
    return tuple(
        (i,) + tail
        for i in range(1, n + 1)
        for tail in partitions(n - i)
        if not tail or tail[0] <= i
    )


@cache
def determinant(lam):
    # Jacobi-Trudi. Group identical products of complete symmetric functions.
    out = Counter()

    def expand(i, remaining, sign, orders):
        if i < 0:
            out[tuple(sorted((a for a in orders if a), reverse=True))] += sign
            return
        for k, j in enumerate(remaining):
            degree = lam[i] - i + j
            if degree >= 0:
                expand(
                    i - 1,
                    remaining[:k] + remaining[k + 1 :],
                    sign * (-1) ** (i + k),
                    orders + [degree],
                )

    expand(len(lam) - 1, list(range(len(lam))), 1, [])
    return tuple((q, c) for q, c in out.items() if c)


@cache
def assignments(caps, cyc):
    # Fixed ordered set partitions with the indicated part sizes.
    if not cyc:
        return int(not caps)
    ans = 0
    for j, a in enumerate(caps):
        if a >= cyc[0]:
            rest = caps[:j] + caps[j + 1 :] + ((a - cyc[0],) if a > cyc[0] else ())
            ans += assignments(tuple(sorted(rest, reverse=True)), cyc[1:])
    return ans


@cache
def row_values(lam):
    n = sum(lam)
    return tuple(
        sum(c * assignments(shape, mu) for shape, c in determinant(lam)) for mu in partitions(n)
    )


@cache
def sizes(n):
    ans = tuple(fac(n) // prod(k**m * fac(m) for k, m in Counter(t).items()) for t in partitions(n))
    require(sum(ans) == fac(n), "conjugacy classes")
    return ans


@cache
def orthogonal(lam, other):
    n = sum(lam)
    require(
        sum(a * b * c for a, b, c in zip(row_values(lam), row_values(other), sizes(n)))
        == (lam == other) * fac(n),
        "character orthogonality",
    )


def character(doc):
    fields(doc, "n d constant terms upper")
    n = integer(doc["n"], 6, 20)
    d = integer(doc["d"], 4, n)
    den = integer(doc["constant"], 1)
    rows = {(n,): den}
    for shape, coef in doc["terms"]:
        require(type(shape) is list and all(type(u) is int for u in shape), "shape")
        lam = tuple(shape)
        require(lam in partitions(n) and lam not in rows, "partition")
        rows[lam] = integer(coef, 1)
    for lam in rows:
        for mu in rows:
            if lam >= mu:
                orthogonal(lam, mu)
    for pos, cyc in enumerate(partitions(n)):
        value = sum(coef * row_values(lam)[pos] for lam, coef in rows.items())
        if len(cyc) == n:
            require(integer(doc["upper"], 1) == value // den, "character floor")
        elif cyc.count(1) <= n - d:
            require(value <= 0, "positive on admissible class")
    return doc["upper"]


def distance_four(words, n):
    """Exhaustive ordered comparisons, 1 bit per target word, clipped at 4."""
    groups = []
    for offset in range(0, n, 8):
        width = min(8, n - offset)
        mask = (1 << width) - 1
        buckets = [0] * (1 << width)
        for idx, x in enumerate(words):
            buckets[(x >> offset) & mask] |= 1 << idx
        lookup = []
        for prefix in range(1 << width):
            layers = [0, 0, 0, 0]
            for other, indices in enumerate(buckets):
                distance = (prefix ^ other).bit_count()
                if distance < 4:
                    layers[distance] |= indices
            lookup.append(layers)
        groups.append((offset, mask, lookup))
    for idx, x in enumerate(words):
        # After each chunk, entry h has precisely the words at distance h
        # on all processed coordinates. Discarding distances >= 4 is safe.
        a, b, c, e = groups[0][2][x & groups[0][1]]
        for offset, mask, lookup in groups[1:]:
            u, v, y, z = lookup[(x >> offset) & mask]
            a, b, c, e = (
                a & u,
                (a & v) | (b & u),
                (a & y) | (b & v) | (c & u),
                (a & z) | (b & y) | (c & v) | (e & u),
            )
        require(a == 1 << idx and not (b | c | e), "distance below four")


def witness(doc):
    f = doc["family"]
    require(f in ("bin", "cw", "perm"), "unknown family")
    fields(doc, "family n d size words" + (" w" if f == "cw" else ""))
    n = integer(doc["n"], 1, {"bin": 28, "cw": 36, "perm": 20}[f])
    d = integer(doc["d"], 1, n)
    words = doc["words"]
    size = integer(doc["size"], 2)
    require(type(words) is list and len(words) == size, "cardinality")
    if f == "perm":
        alphabet = set(range(n))
        for p in words:
            require(
                type(p) is list
                and len(p) == n
                and all(type(i) is int for i in p)
                and set(p) == alphabet,
                "bad permutation",
            )
        require(len(set(map(tuple, words))) == size, "duplicate permutation")
        hist = Counter(sum(a != b for a, b in zip(p, q)) for p, q in combinations(words, 2))
        require(min(hist) >= d and sum(hist.values()) == C(size, 2), "permutation distance")
    else:
        if f == "cw":
            w = integer(doc["w"], 1, n)
        for x in words:
            integer(x, 0, (1 << n) - 1)
            if f == "cw":
                require(x.bit_count() == w, "weight mismatch")
        require(len(set(words)) == size, "duplicate word")
        if d == 4:
            distance_four(words, n)
        else:
            for x, y in combinations(words, 2):
                require((x ^ y).bit_count() >= d, "binary distance")
    return C(size, 2)


def incidence(doc):
    """Integer proof at size 135, independent of the floating search."""
    fields(
        doc,
        "family n d w upper pair_cap exterior_pair_cap exterior_point_cap "
        "shell_cap shift excess_cap saturated_max degree_cap high_min "
        "uncovered_at_cap saturated_per_high saturated_min",
    )
    for k, v in doc.items():
        if k != "family":
            integer(v)
    n, d, w = (doc[k] for k in ("n", "d", "w"))
    require(doc["family"] == "cw" and (n, d, w) == (33, 10, 7), "incidence domain")
    m = doc["upper"] + 1
    require(w - d // 2 == 2, "intersection")
    cap = (n - 2) // (w - 2)
    require(cap == doc["pair_cap"] and n - 2 - cap * (w - 2) == 1, "one missing third point")
    # For X fixed and two exterior points fixed, intersections with X
    # are disjoint pairs. Take the two successive Johnson floors.
    both = w // 2
    single = (n - w - 1) * both // (w - 3)
    shell = (n - w) * single // (w - 2)
    require(
        [both, single, shell]
        == [doc[k] for k in ("exterior_pair_cap", "exterior_point_cap", "shell_cap")],
        "shell floors",
    )
    h = cap - 1
    require(h == doc["shift"], "incidence shift")
    total = m * C(w, 2)
    excess = m * shell - 2 * h * total + h * (h + 1) * C(n, 2)
    require(excess == doc["excess_cap"] and excess >= 0, "excess")
    # Sum lambda = h times number of pairs + saturated - deficit.
    for j in range(cap + 1):
        require((j - h) * (j - cap) >= 2 * max(0, h - j), "deficit identity")
    high = total - h * C(n, 2) + excess // 2
    require(high == doc["saturated_max"], "upper saturated count")
    misses = C(w, 2) - single
    require(misses > 0, "uncovered per block")

    def free(r):
        return C(n - 1, 2) - C(w - 1, 2) * r

    possible = [
        r
        for r in range(min(m, C(n - 1, 2) // C(w - 1, 2)) + 1)
        if misses * (m - r) <= cap * free(r)
    ]
    require(possible and max(possible) == doc["degree_cap"], "point bound")
    r = max(possible)
    many = w * m - (r - 1) * n
    per = misses * (m - r) - h * free(r)
    require(
        many > 0
        and per > 0
        and many == doc["high_min"]
        and free(r) == doc["uncovered_at_cap"]
        and per == doc["saturated_per_high"],
        "uncovered multiplicity",
    )
    require(doc["saturated_min"] == many * per > high, "no contradiction")
    return doc["upper"]


@cache
def oriented(parts, flags, cyc):
    # Select the union of the marked blocks first. The sign is positive
    # precisely when its cycles have even total transposition length.
    standard = assignments(parts, cyc)
    if not any(flags):
        return standard
    marked = tuple(p for p, s in zip(parts, flags) if s)
    other = tuple(p for p, s in zip(parts, flags) if not s)
    signed = 0
    for count in range(sum(marked) % 2, len(cyc) + 1, 2):
        for ix in combinations(range(len(cyc)), count):
            chosen = tuple(cyc[i] for i in ix)
            if sum(chosen) != sum(marked):
                continue
            rest = tuple(c for j, c in enumerate(cyc) if j not in ix)
            signed += 2 * assignments(marked, chosen) * assignments(other, rest)
    return signed


def action(doc):
    fields(doc, "n d upper constant terms")
    n = integer(doc["n"], 6, 16)
    d = integer(doc["d"], 4, n)
    M = integer(doc["upper"], 1) + 1
    constant = integer(doc["constant"], 1)
    classes = partitions(n)
    scaled = [M * M * constant] * len(classes)
    for kind, shape, *extra, weight in doc["terms"]:
        integer(weight, 1)
        require(all(type(t) is int for t in shape) and tuple(shape) in classes, "action shape")
        parts = tuple(shape)
        if kind == "chi":
            require(not extra and parts != (n,), "character row")
            orthogonal(parts, parts)
            for i, x in enumerate(row_values(parts)):
                scaled[i] += M * M * weight * x
        elif kind == "act":
            (flags,) = extra
            require(len(flags) == len(parts), "flags")
            for flag, t in zip(flags, parts):
                integer(flag, 0, int(t >= 2))
            index = fac(n) // prod(map(fac, parts)) * (1 + int(any(flags)))
            h = M // index
            values = [oriented(parts, tuple(flags), c) for c in classes]
            require(
                values[0] == index and sum(a * b for a, b in zip(values, sizes(n))) == fac(n),
                "transitive action",
            )
            for i, x in enumerate(values):
                scaled[i] += weight * (M * M * x - index * ((2 * h + 1) * M - h * (h + 1) * index))
        else:
            raise Invalid("unknown group action")
    off = max(x for c, x in zip(classes, scaled) if c.count(1) <= n - d)
    require(scaled[0] + (M - 1) * off < M**3 * constant, "action residual")
    return M - 1


def recurrence(doc, known):
    fields(doc, "family n d w bit upper")
    f = doc["family"]
    n = integer(doc["n"], 2, 36)
    d = integer(doc["d"], 1, n - 1)
    w = integer(doc["w"], 0, n)
    bit = integer(doc["bit"], 0, 1)
    source = (f, n - 1, d, w - bit)
    require(source in known, "missing predecessor")
    if f == "cw":
        den = w if bit else n - w
        require(den > 0, "empty fiber")
        value = n * known[source] // den
    else:
        require(f in ("bin", "perm") and w == bit == 0, "shortening parameters")
        value = (2 if f == "bin" else n) * known[source]
    require(value == integer(doc["upper"], 1), "shortening floor")
    return value


def mutations():
    tests = []

    def reject(label, check, original, path, wrong):
        obj = json.loads(json.dumps(original))
        node = obj
        for key in path[:-1]:
            node = node[key]
        node[path[-1]] = wrong
        try:
            check(obj)
        except Invalid:
            tests.append(label)
            return
        raise Invalid("accepted mutation " + label)

    a = dict(family="cw", n=6, w=3, d=4, size=2, words=[7, 56])
    b = dict(family="bin", n=6, d=4, size=2, words=[0, 63])
    p = dict(family="perm", n=6, d=5, size=2, words=[list(range(6)), [1, 2, 3, 4, 5, 0]])
    for doc in (a, b, p):
        witness(doc)
    for name, doc, path, bad in [
        ("short list", a, ["size"], 3),
        ("weight", a, ["words", 1], 24),
        ("repeated support", a, ["words", 1], 7),
        ("weight valid distance two", a, ["words", 1], 11),
        ("length", b, ["n"], 5),
        ("negative mask", b, ["words", 0], -1),
        ("boolean mask", b, ["words", 0], True),
        ("binary d minus one", b, ["words", 1], 7),
        ("binary duplicate", b, ["words", 1], 0),
        ("bad symbol", p, ["words", 0, 3], 7),
        ("repeated symbol", p, ["words", 1, 4], 0),
        ("short permutation", p, ["words", 0], [0, 1, 2]),
        ("permutation duplicate", p, ["words", 1], list(range(6))),
        ("permutation d minus one", p, ["words", 1], [1, 2, 3, 0, 4, 5]),
    ]:
        reject(name, witness, doc, path, bad)
    v = ROOT / "certificates"
    cw = read(v / "triple_33_10_7.json")
    binary = read(v / "triple_17_6_0.json")

    def term(doc, kind):
        return next(i for i, row in enumerate(doc["weights"]) if row[0] == kind)

    reject("negative PSD pivot", triple, cw, ["blocks", 0, 1, 0, 0], -1)
    reject("Gram shape", triple, cw, ["blocks", 0, 1, 0, 1], [])
    reject("invalid degree", triple, cw, ["blocks", 0, 0, 0], 9)
    reject("PSD perturbation", triple, cw, ["blocks", 0, 1, 0, 1, 0], 10**60)
    reject("denominator zero", triple, cw, ["scale"], 0)
    reject("Hahn sign", triple, cw, ["weights", term(cw, "lp"), -1], -1)
    reject("Krawtchouk index", triple, binary, ["weights", term(binary, "lp"), 1], 20)
    reject("wrong subword ceiling", triple, cw, ["weights", term(cw, "sub"), -2], 0)
    reject("wrong shell ceiling", triple, cw, ["weights", term(cw, "cap"), -2], 0)
    reject("negative shift", triple, cw, ["weights", term(cw, "shift"), -2], -1)
    reject("split product", triple, binary, ["weights", term(binary, "split"), -2], 0)
    reject("removed inequalities", triple, cw, ["weights"], [])
    ch = read(v / "characters.json")[0]
    reject("partition size", character, ch, ["terms", 0, 0], [4, 1])
    reject("negative numerator", character, ch, ["terms", 0, 1], -2)
    reject("character floor", character, ch, ["upper"], 119)
    reject("character feasibility", character, ch, ["constant"], 1000)
    act = read(v / "actions.json")[0]
    mark = next(i for i, r in enumerate(act["terms"]) if r[0] == "act")
    reject("orientation", action, act, ["terms", mark, 2, 0], 2)
    reject("action objective", action, act, ["terms", 0, -1], 10**60)
    reject("no action rows", action, act, ["terms"], [])
    inc = read(v / "incidence.json")
    for k in ("degree_cap", "excess_cap", "high_min", "saturated_max", "exterior_point_cap"):
        reject("incidence " + k, incidence, inc, [k], inc[k] - 1)
    rec = read(v / "recursions.json")[0]

    def check_rec(x):
        recurrence(x, {("cw", 33, 10, 7): 134})

    check_rec(rec)
    reject("Johnson rounding", check_rec, rec, ["upper"], rec["upper"] + 1)
    reject("missing ancestor", check_rec, rec, ["bit"], 0)
    require(len(set(tests)) == len(tests) >= 15, "mutation diversity")
    return len(tests)


INDEX = "730b7640a5fd71163d3cb9041da39183d3850efe7a790effb3564e23d5994321"
REPORT = "REPORT.md"


def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def main():
    if len(sys.argv) > 1:
        require(
            sys.argv[1:] in (["--expect"], ["--expect", REPORT]), "usage: --expect [report name]"
        )
        require(INDEX in (ROOT / REPORT).read_text(encoding="utf-8"), "report fingerprint")
    folder = ROOT / "certificates"
    known = {}
    rows = []
    counts = Counter()
    total = 0

    def record(p, doc, kind, value):
        fam = doc.get("family", "perm")
        code = fam, doc["n"], doc["d"], doc.get("w", 0)
        if kind == "witness":
            require(code not in known or value <= known[code], "crossed bounds")
        else:
            known[code] = min(value, known.get(code, value))
        rows.append([p.relative_to(ROOT).as_posix(), *map(str, code), str(value), digest(p)])
        counts[kind] += 1

    for name, fn in (("characters", character), ("actions", action)):
        p = folder / (name + ".json")
        docs = read(p)
        for item in docs:
            record(p, item, name, fn(item))
    p = folder / "incidence.json"
    inc = read(p)
    record(p, inc, "incidence", incidence(inc))
    for p in sorted(folder.glob("triple_*.json")):
        item = read(p)
        triple(item)
        record(p, item, "triple", item["upper"])
    p = folder / "recursions.json"
    for item in read(p):
        record(p, item, "recursion", recurrence(item, known))
    for p in sorted((ROOT / "witnesses").glob("*.json")):
        item = read(p)
        total += witness(item)
        record(p, item, "witness", item["size"])
        print("PASS", p.stem, "size", item["size"])
    index = folder / "results.csv"
    with index.open(encoding="utf-8", newline="") as fp:
        reader = csv.reader(fp)
        require(
            next(reader) == ["path", "family", "n", "d", "w", "value", "sha256"], "index header"
        )
        require(sorted(reader) == sorted(rows), "results ledger")
    require(digest(index) == INDEX, "pinned ledger")
    require(
        {r[0] for r in rows}
        == {
            p.relative_to(ROOT).as_posix()
            for q in (folder, ROOT / "witnesses")
            for p in q.rglob("*.json")
        },
        "unregistered JSON",
    )
    print("PASS unordered pairs", total)
    for kind in sorted(counts):
        print("PASS", kind, counts[kind])
    print("PASS A(33,10,7) <=", known["cw", 33, 10, 7])
    print("PASS mutations rejected", mutations())
    print("PASS results.csv sha256", INDEX)


if __name__ == "__main__":
    main()
