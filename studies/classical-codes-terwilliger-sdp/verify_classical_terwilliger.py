"""Exact certificate checker. Run with python3 -I -B from any directory.

An optional single argument redirects the report: a writable path, or "-" to
skip writing it (for read-only release media)."""

import hashlib
import json
import math
import re
import sys
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from pathlib import Path

ROOT = Path(__file__).resolve().parent
PIN = "f52091f8807cf3a58ecbf3b5077527ae3566871362e9b41eae98cde6de78ecbd"
if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(4300)


def check(condition, reason):
    if not condition:
        raise ValueError(reason)


def keys(x, names):
    check(type(x) is dict and set(x) == set(names), "field set")


def array(x, length):
    check(type(x) is list and len(x) == length, "array length")
    return x


def integer(x):
    check(type(x) is int, "integer type")
    return x


def rational(x):
    check(
        type(x) is str and len(x) <= 1000 and re.fullmatch(r"(?:0|-?[1-9][0-9]*)(?:/[1-9][0-9]*)?", x),
        "rational syntax",
    )
    a = F(x)
    check(str(a) == x, "unreduced rational")
    return a


def bad(token):
    raise ValueError("forbidden numeric token")


def mapping(items):
    result = dict(items)
    check(len(result) == len(items), "duplicate key")
    return result


def parse(raw):
    check(type(raw) is bytes and len(raw) <= 8_000_000, "file size")
    try:
        obj = json.loads(
            raw.decode("utf-8"),
            object_pairs_hook=mapping,
            parse_int=lambda s: int(s) if s != "-0" and len(s) <= 1000 else bad(s),
            parse_constant=bad,
            parse_float=bad,
        )
    except RecursionError:
        raise ValueError("nesting depth") from None

    # This format uses printable ASCII only, including keys. Iterative walk:
    # no Python recursion limit on adversarially deep documents.
    stack = [obj]
    while stack:
        a = stack.pop()
        if type(a) is dict:
            for k, v in a.items():
                stack.append(k)
                stack.append(v)
        elif type(a) is list:
            stack.extend(a)
        elif type(a) is str:
            check(a.isascii() and a.isprintable(), "forbidden character")
        else:
            integer(a)
    return obj


def ldl(matrix):
    """Symmetric diagonal pivoting, fraction-free Schur complements."""
    n = len(matrix)
    for row in matrix:
        check(len(row) == n, "matrix dimensions")
    den = math.lcm(*(x.denominator for row in matrix for x in row))
    a = [[x.numerator * (den // x.denominator) for x in row] for row in matrix]
    check(all(a[i][j] == a[j][i] for i in range(n) for j in range(i)), "asymmetry")
    prev = 1
    for h in range(n):
        for i in range(h, n):
            check(a[i][i] >= 0, "negative pivot")
            if a[i][i] == 0:
                check(not any(a[i][h:]) and not any(r[i] for r in a[h:]), "coupled null pivot")
        k = max(range(h, n), key=lambda i: a[i][i])
        if not a[k][k]:
            return h
        if k != h:
            a[k], a[h] = a[h], a[k]
            for row in a:
                row[k], row[h] = row[h], row[k]
        p = a[h][h]
        for i in range(h + 1, n):
            for j in range(h + 1, i + 1):
                val, rem = divmod(p * a[i][j] - a[i][h] * a[h][j], prev)
                check(rem == 0, "inexact division")
                a[i][j] = a[j][i] = val
        prev = p
    return n


def C(n, r):
    return math.comb(n, r) if 0 <= r <= n else 0


@lru_cache(None)
def beta(n, k, i, j, t):
    return sum(
        (-1) ** (u - t) * C(u, t) * C(n - 2 * k, u - k) * C(n - k - u, i - u) * C(n - k - u, j - u)
        for u in range(max(k, t), min(i, j) + 1)
    )


def orbit(i, j, r, h):
    return (*sorted((i, j, r)), h)


def label(x):
    return ".".join(map(str, x))


def split_cost(total, boxes):
    if not boxes:
        check(not total, "empty category")
        return 0
    a, b = divmod(total, boxes)
    return a * a * boxes + (2 * a + 1) * b


@lru_cache(None)
def cap(d, groups):
    """Groups are disjoint coordinate sets with (count, alphabet size) categories."""
    length = sum(r for g in groups for r, z in g)
    if length < d:
        return 1
    limit = 1
    rate = F(length)
    for g in groups:
        size = sum(r for r, z in g)
        left = size
        for r, z in g:
            limit *= C(left, r) * z**r
            left -= r
            rate -= F(r * r, size * z)
    if rate < d:
        limit = min(limit, d // (d - rate))
        while limit > 1:
            cost = sum(split_cost(limit * r, sum(b for b, _ in g) * z) for g in groups for r, z in g)
            if length * limit**2 - cost >= d * limit * (limit - 1):
                break
            limit -= 1
    for i, g in enumerate(groups):
        size = sum(r for r, z in g)
        if size == 1 and g[0][1] == 1:
            continue
        for j, (r, z) in enumerate(g):
            if limit == 1:
                return 1
            sub = list(g)
            sub[j] = (r - 1, z)
            smaller = canonical(groups[:i] + groups[i + 1 :] + (sub,))
            limit = min(limit, size * z * cap(d, smaller) // r)
    return limit


def canonical(groups):
    return tuple(sorted(g for g in (tuple(sorted((r, z) for r, z in b if r)) for b in groups) if g))


class Model:
    def __init__(self, params, enhanced=False):
        q, n, d, w = self.params = tuple(params)
        self.m = w or n
        self.low = d // 2 if w else d
        self.dist = range(self.low, self.m + 1)
        self.pair = {i: orbit(0, i, i, w - i if w else 0) for i in [0, *self.dist]}
        self.zero = self.pair[0]
        self.v = [C(w, i) * C(n - w, i) if w else C(n, i) * (q - 1) ** i for i in range(self.m + 1)]
        self.obj = {x: self.v[i] for i, x in self.pair.items()}
        self.lp = [{self.pair[i]: self.eigen(k, i) for i in self.pair} for k in range(1, self.m + 1)]
        self.mult = {}
        self.cuts = {}
        self.blocks = {}
        # For each ordered shape, x denotes the triple and y the opposite
        # edge. A forbidden triple can still contribute y in the N blocks.
        self.profiles = defaultdict(list)
        for i in range(self.m + 1):
            for j in range(self.m + 1):
                for t in range(max(0, i + j - (w or n)), min(i, j) + 1):
                    choices = (
                        range(max(0, i + j - n + w), min(i, j) + 1)
                        if w
                        else range(t + 1 if q > 2 else 1)
                    )
                    for s in choices:
                        if w:
                            r, h = i + j - t - s, w - i - j + t
                            deg = C(i, t) * C(w - i, j - t) * C(i, s) * C(n - w - i, j - s)
                        else:
                            r, h = i + j - 2 * t + s, s
                            deg = (
                                C(i, t) * C(n - i, j - t) * C(t, h) * (q - 2) ** h * (q - 1) ** (j - t)
                            )
                        x = orbit(i, j, r, h)
                        y = self.pair.get(r)
                        if not all(a in self.pair for a in (i, j, r)):
                            x = None
                        if x is not None:
                            check(
                                self.mult.setdefault(x, self.v[i] * deg) == self.v[i] * deg,
                                "orbit size",
                            )
                            if x[0] and j <= r:
                                if w:
                                    groups = [
                                        (i, t, 1),
                                        (w - i, j - t, 1),
                                        (i, s, 1),
                                        (n - w - i, j - s, 1),
                                    ]
                                    parts = [[(a - b, 1), (b, z)] for a, b, z in groups]
                                else:
                                    parts = [
                                        [(i - t, 1), (t - s, 1), (s, q - 2)],
                                        [(n - i - j + t, 1), (j - t, q - 1)],
                                    ]
                                bound = cap(d, canonical(parts)) if enhanced else deg
                                g = math.gcd(deg, bound)
                                self.cuts["T." + label(x) + "." + str(i)] = {
                                    self.pair[i]: bound // g,
                                    x: -deg // g,
                                }
                        if i <= j and (x or y):
                            self.profiles[i, j].append((t, s, x, y))
        if enhanced:
            for i in self.dist:
                parts = [[(a - i, 1), (i, 1)] for a in (w, n - w)] if w else [[(n - i, 1), (i, q - 1)]]
                self.cuts["S." + str(i)] = {
                    self.zero: cap(d, canonical(parts)),
                    self.pair[i]: -self.v[i],
                }
        if enhanced and w:
            # For each t-subset of the anchor, count codewords containing it.
            for t in range(1, w):
                limit = cap(d, canonical([[(w - t, 1), (n - w, 1)]]))
                row = {x: -C(w - i, t) * self.v[i] for i, x in self.pair.items()}
                row[self.zero] += C(w, t) * limit
                if not any(row.values()):
                    continue
                self.cuts["D." + str(t)] = row
        if enhanced and not w and q >= 3 and d in (4, 5, 6):
            self.balls()
        self.free = sorted(set(self.mult) - {self.zero})
        if w:
            for a in range(w // 2 + 1):
                for b in range((n - w) // 2 + 1):
                    self.block(a, b, range(max(a, b), min(w - a, n - w - b) + 1))
        else:
            for a in range(n + 1 if q > 2 else 1):
                for k in range(a, (n + a) // 2 + 1):
                    self.block(a, k, range(k, n + a - k + 1))

    def parity(self, size):
        q, _, _, w = self.params
        check(q == 2 and not w and size % 2 == 1, "parity restriction")
        for k, poly in enumerate(self.lp, 1):
            row = {x: size * a for x, a in poly.items()}
            row[self.zero] -= 1
            self.cuts["O." + str(k)] = row

    def balls(self):
        """Average local packing around each centre given two fixed codewords."""
        q, n, d, w = self.params
        b = d // 2
        weights = [[1] * (b + 1)]
        if d % 2 == 0:
            weights = [[n // b] * b + [1]]
        else:

            def shell(size):
                return cap(d, canonical([[(size - b - 1, 1), (b + 1, q - 1)]]))

            weights.append([shell(n)] * b + [shell(n) - shell(n - b), 1])
        for i in self.pair:
            # On the i positions where u,v differ, centre symbols are
            # u, v, or neither. Outside, just record nonzero symbols.
            for a in range(i + 1):
                for h in range(i - a + 1 if q > 2 else 1):
                    for z in range(n - i + 1):
                        init = (a, i - a - h, h, n - i - z, z)
                        if i and init[0] > init[1]:
                            continue
                        counts = {(init, 0): 1}
                        for source, size in enumerate(init):
                            options = []
                            for target in range(3) if source < 3 else range(3, 5):
                                num = ([1, 1, q - 2, 1, q - 1][target]) - int(target == source)
                                if num:
                                    options.append((target, num))
                            for _ in range(size):
                                new = defaultdict(int, counts)
                                for (state, r), num in counts.items():
                                    if r + 1 >= len(weights[-1]):
                                        continue
                                    for target, mul in options:
                                        profile = list(state)
                                        profile[source] -= 1
                                        profile[target] += 1
                                        new[tuple(profile), r + 1] += num * mul
                                counts = new
                        for k, coef in enumerate(weights):
                            row = Counter({self.pair[i]: coef[0]})
                            for ((x, y, l, _, s), r), num in counts.items():
                                o = orbit(i, y + l + s, x + l + s, l)
                                if o in self.mult and r < len(coef):
                                    row[o] -= num * coef[r]
                            if row[self.pair[i]] > 0 and any(v < 0 for v in row.values()):
                                self.cuts["B." + label((i, a, h, z, k))] = {
                                    o: v for o, v in row.items() if v
                                }

    def eigen(self, k, i):
        q, n, d, w = self.params
        if w:
            return sum(
                (-1) ** (i - l) * C(w - l, i - l) * C(w - k, l) * C(n - w + l - k, l)
                for l in range(i + 1)
            )
        return sum((-1) ** l * C(k, l) * C(n - k, i - l) * (q - 1) ** (i - l) for l in range(i + 1))

    def block(self, a, b, ix):
        if not ix:
            return
        q, n, d, w = self.params
        rows = [{}, {}]
        for u, i in enumerate(ix):
            for v in range(u, len(ix)):
                j = ix[v]
                pos, neg = defaultdict(int), defaultdict(int)
                for t, s, x, y in self.profiles[i, j]:
                    if w:
                        coeff = beta(w, a, i, j, t) * beta(n - w, b, i, j, s)
                    elif t >= a:
                        # On a contrast coordinate, equality has eigenvalue
                        # +1 and distinct nonzero symbols have eigenvalue -1.
                        color = sum(
                            (-1) ** l * C(a, l) * C(t - a, s - l) * (q - 2) ** (s - l)
                            for l in range(min(s, a) + 1)
                        )
                        coeff = (
                            beta(n - a, b - a, i - a, j - a, t - a) * color * (q - 1) ** (i + j - t - a)
                        )
                    else:
                        continue
                    if x:
                        pos[x] += coeff
                        neg[x] -= coeff
                    if y:
                        neg[y] += coeff
                for z, entry in enumerate([pos, neg]):
                    if any(entry.values()):
                        rows[z][u, v] = {x: c for x, c in entry.items() if c}
        for tag, row in zip("PN", rows):
            self.blocks[f"{tag}.{a}.{b}"] = (ix, row)

    def primal(self, counts):
        x = {o: F(counts[o], v * counts[self.zero]) for o, v in self.mult.items()}
        check(not set(counts) - set(x) and x[self.zero] == 1, "primal support")
        check(all(dot(row, x) >= 0 for row in [*self.lp, *self.cuts.values()]), "primal inequality")
        ranks = []
        for ix, rows in self.blocks.values():
            mat = [[0] * len(ix) for i in ix]
            for (u, v), row in rows.items():
                mat[u][v] = mat[v][u] = dot(row, x)
            ranks.append(ldl(mat))
        return sum(ranks)


def dot(row, x):
    return sum(c * x[o] for o, c in row.items())


def code_check(model, words):
    q, n, d, w = model.params
    check(len(set(words)) == len(words) and words, "duplicate word")
    for s in words:
        check(type(s) is str and re.fullmatch(f"[0-{q - 1}]" + "{" + str(n) + "}", s), "word format")
        check(not w or s.count("1") == w, "weight")
    if q == 2:
        code = [int(s, 2) for s in words]
        if w:
            for u, v in combinations(code, 2):
                check((u ^ v).bit_count() >= d, "distance")
            t = w - d // 2 + 1
            if len(words) * C(w, t) == C(n, t):
                blocks = [
                    sub
                    for s in words
                    for sub in combinations([i for i, c in enumerate(s) if c == "1"], t)
                ]
                check(len(set(blocks)) == len(blocks), "design")
            return johnson_counts(code, n, w)
        # Certify translation equivalence using a subgroup of the stabilizer.
        pool = set(code)
        check(0 in pool, "missing origin")
        subgroup = {0}
        for u in code:
            if u not in subgroup and all(u ^ v in pool for v in code):
                subgroup |= {u ^ v for v in subgroup}
        reps = []
        while pool:
            u = min(pool)
            reps.append(u)
            pool -= {u ^ v for v in subgroup}
        hist = Counter()
        for u in reps:
            shifted = [v ^ u for v in code]
            weights = [v.bit_count() for v in shifted]
            check(all(i == 0 or i >= d for i in weights), "distance")
            # Bitsets give all intersections of two distance shells.
            byweight = {i: sum(1 << j for j, k in enumerate(weights) if k == i) for i in set(weights)}
            for y, i in zip(shifted, weights):
                row = defaultdict(int)
                for l, z in enumerate(shifted):
                    row[(y ^ z).bit_count()] |= 1 << l
                for j, bits in byweight.items():
                    for r, mask in row.items():
                        hist[i, j, r, 0] += (mask & bits).bit_count()
        return Counter({x: v for x, v in hist.items() if list(x[:3]) == sorted(x[:3]) and v})
    # The supplied nonbinary examples are additive. Verify translation closure.
    planes = [
        tuple(sum(1 << k for k, b in enumerate(s) if int(b) == a) for a in range(q)) for s in words
    ]
    pool = set(planes)
    check(planes[0][0] == (1 << n) - 1, "origin")
    check(all(n - p[0].bit_count() >= d for p in planes[1:]), "distance")
    hist = Counter()
    for u in planes:
        i = n - u[0].bit_count()
        for v in planes:
            diff = tuple(
                sum(u[a] & v[(a + b) % 3 if q == 3 else a ^ b] for a in range(q)) for b in range(q)
            )
            check(diff in pool, "translation closure")
            j, r = n - v[0].bit_count(), n - diff[0].bit_count()
            if i <= j <= r:
                hist[i, j, r, n - (u[0] | v[0] | diff[0]).bit_count()] += 1
    return hist


def johnson_counts(code, n, w):
    # Count sorted edge lengths only. The distribution of ordered triples
    # is unchanged by any relabeling of the three vertices.
    masks = []
    for k in range(n):
        masks.append(sum(1 << i for i, u in enumerate(code) if (u >> k) & 1))

    @lru_cache(None)
    def partition(u):
        if not u:
            return [(1 << len(code)) - 1]
        a = partition(u & (u - 1))
        bit = masks[(u & -u).bit_length() - 1]
        return [v & ~bit | z & bit for v, z in zip(a + [0], [0] + a)]

    shells = [partition(u)[::-1] for u in code]
    hist = Counter()
    for u, p in zip(code, shells):
        for v, b in zip(code, shells):
            i = w - (u & v).bit_count()
            common = partition(u & v)
            for j in range(i, w + 1):
                if p[j]:
                    for r in range(j, w + 1):
                        pool = p[j] & b[r]
                        if pool:
                            for h, s in enumerate(common):
                                count = (pool & s).bit_count()
                                if count:
                                    hist[i, j, r, h] += count
    partition.cache_clear()
    return hist


def ident(params, enhanced, odd=False):
    q, n, d, w = params
    return (f"J-{n}-{d}-{w}" if w else f"H{q}-{n}-{d}") + (
        "-odd" if odd else "-cut" if enhanced else ""
    )


def contract(m, mat, lin, cuts):
    """Sum all certified nonnegative forms, in raw orbit-probability units."""
    f = dict.fromkeys(m.mult, 0)

    def add(row, value):
        for o, a in row.items():
            f[o] += a * value

    keys(mat, m.blocks)
    rank = slots = 0
    for t, (ix, entries) in m.blocks.items():
        a = array(mat[t], len(ix))
        for row in a:
            for value in array(row, len(ix)):
                integer(value)
        rank += ldl(a)
        slots += len(ix)
        for (i, j), row in entries.items():
            add(row, a[i][j] * (1 if i == j else 2))
    for row, mul in zip(m.lp, array(lin, len(m.lp))):
        check(integer(mul) >= 0, "spectral multiplier")
        add(row, mul)
    check(type(cuts) is dict and cuts.keys() <= m.cuts.keys(), "cut inventory")
    for name, value in cuts.items():
        check(integer(value) >= 0, "cut multiplier")
        add(m.cuts[name], value)
    return f, rank, slots


def statement(meta):
    keys(meta, ["id", "params", "level", "lp", "bound", "upper", "tag", "witness"])
    q, n, d, w = p = tuple(integer(k) for k in array(meta["params"], 4))
    check(
        q in (2, 3, 4)
        and 1 <= d <= n <= 24
        and 0 <= w <= n // 2
        and (not w or (q == 2 and d % 2 == 0 and d <= 2 * w)),
        "parameters",
    )
    check(meta["level"] in ("base", "cut", "odd") and meta["tag"] == "N0", "level or novelty")
    check(
        type(meta["id"]) is str
        and re.fullmatch("[HJ][0-9-]+(?:cut|odd)?", meta["id"])
        and meta["id"] == ident(p, meta["level"] != "base", meta["level"] == "odd"),
        "statement ID",
    )
    bound = rational(meta["bound"])
    check(
        1 <= bound <= rational(meta["lp"]) and integer(meta["upper"]) == math.floor(bound),
        "claimed floor",
    )
    check(type(meta["witness"]) is str, "witness name")
    return p


def audit(doc, expected):
    keys(
        doc,
        ["statement", "lp_primal", "lp_dual", "den", "linear", "cuts", "matrices", "slacks", "words"],
    )
    meta = doc["statement"]
    p = statement(meta)
    check(meta == expected, "statement binding")
    m = Model(p, meta["level"] != "base")
    if meta["level"] == "odd":
        m.parity(meta["upper"] + 1)
    # Delsarte optimum by weak duality in both directions.
    z = {m.zero: F(1)}
    for i, value in zip(m.dist, array(doc["lp_primal"], len(m.dist))):
        z[m.pair[i]] = rational(value)
    check(min(z.values()) >= 0 and all(dot(row, z) >= 0 for row in m.lp), "LP primal")
    dual = [rational(a) for a in array(doc["lp_dual"], m.m)]
    check(
        min(dual) >= 0
        and all(sum(a * row[o] for a, row in zip(dual, m.lp)) <= -m.obj[o] for o in z if o != m.zero),
        "LP dual",
    )
    check(dot(m.obj, z) == 1 + sum(dual) == rational(meta["lp"]), "LP equality")
    den = integer(doc["den"])
    check(den > 0, "denominator")
    f, rank, slots = contract(m, doc["matrices"], doc["linear"], doc["cuts"])
    slacks = doc["slacks"]
    keys(slacks, [label(x) for x in m.free])
    values = []
    for x in m.free:
        slack = F(-f[x], den * m.obj.get(x, 1)) - int(x in m.obj)
        check(slack >= 0, "negative pair slack" if x in m.obj else "negative triple slack")
        check(slack == rational(slacks[label(x)]), "slack mismatch")
        values.append(slack)
    bound = 1 + F(f[m.zero], den)
    check(bound == rational(meta["bound"]), "dual constant")
    primal_rank = 0
    array(doc["words"], meta["upper"] if meta["witness"] else 0)
    if meta["witness"]:
        counts = code_check(m, doc["words"])
        total = 0
        for o, v in counts.items():
            total += v * {1: 1, 2: 3, 3: 6}[len(set(o[:3]))]
        size = len(doc["words"])
        check(
            total == size**2 * counts[m.zero]
            and sum(counts[o] for o in m.pair.values()) == size * counts[m.zero],
            "witness mass",
        )
        primal_rank = m.primal(counts)
    return dict(
        meta,
        orbits=len(m.free),
        blocks=len(m.blocks),
        pivots=slots,
        positive=rank,
        primal_rank=primal_rank,
        minimum=str(min(values)),
        gain=int(F(meta["lp"])) - int(bound),
        rational_gain=str(F(meta["lp"]) - bound),
        cuts=len(doc["cuts"]),
    )


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def inventory(raw, filenames, pin):
    records = parse(raw)
    check(type(records) is list and records, "inventory")
    names = []
    for row in records:
        keys(row, ["statement", "sha256"])
        statement(row["statement"])
        names.append(row["statement"]["id"] + ".json")
        check(
            type(row["sha256"]) is str and re.fullmatch("[a-f0-9]{64}", row["sha256"]), "digest syntax"
        )
    check(names == sorted(set(names)) == sorted(filenames), "file inventory")
    check(digest(raw) == pin, "manifest digest")
    return records


def bind(raw, row):
    check(digest(raw) == row["sha256"], "certificate digest")
    return audit(parse(raw), row["statement"])


def load_bytes(path):
    check(path.is_file() and not path.is_symlink(), "file type")
    with open(path, "rb") as stream:
        return stream.read(8_000_001)


def run():
    folder = ROOT / "certificates"
    check(not folder.is_symlink(), "certificate directory")
    paths = list(folder.iterdir())
    check(all(p.is_file() and not p.is_symlink() for p in paths), "file type")
    records = inventory(load_bytes(ROOT / "manifest.json"), [p.name for p in paths], PIN)
    results = []
    for row in records:
        raw = load_bytes(folder / (row["statement"]["id"] + ".json"))
        results.append(bind(raw, row))
    report = dict(verified=len(results), manifest=PIN, certificates=results)
    target = sys.argv[1] if len(sys.argv) > 1 else str(ROOT / "verification_report.json")
    if target != "-":
        Path(target).write_text(json.dumps(report, sort_keys=True, indent=2) + "\n", encoding="ascii")
    print(
        "Verified",
        len(results),
        "certificates,",
        sum(r["blocks"] for r in results),
        "dual blocks,",
        sum(r["orbits"] for r in results),
        "free orbits,",
        sum(bool(r["witness"]) for r in results),
        "sharp witnesses",
    )


if __name__ == "__main__":
    run()
