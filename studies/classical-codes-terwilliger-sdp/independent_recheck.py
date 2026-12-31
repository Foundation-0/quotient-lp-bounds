"""Standalone audit via signed transversals and direct type enumeration.

An optional single argument redirects the report: a writable path, or "-" to
skip writing it (for read-only release media)."""

import json
import os
import re
import sys
from collections import Counter
from fractions import Fraction
from functools import cache
from hashlib import sha256
from itertools import product
from math import comb, factorial, gcd, prod

HERE = os.path.dirname(os.path.realpath(__file__))
LOCK = "f52091f8807cf3a58ecbf3b5077527ae3566871362e9b41eae98cde6de78ecbd"
if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(4300)


def require(test, msg="malformed proof"):
    if not test:
        raise ValueError(msg)


def stop(x):
    raise ValueError("non-integer token")


def unique(pairs):
    d = {}
    for key, value in pairs:
        require(key not in d, "duplicate")
        d[key] = value
    return d


def decode(data):
    require(len(data) <= 8000000)
    try:
        value = json.loads(
            data.decode("ascii"),
            parse_float=stop,
            parse_constant=stop,
            parse_int=lambda x: stop(x) if len(x) > 1000 or x == "-0" else int(x),
            object_pairs_hook=unique,
        )
    except RecursionError:
        raise ValueError("nesting depth") from None
    stack = [value]
    while stack:
        node = stack.pop()
        if isinstance(node, dict):
            stack.extend(node.keys())
            stack.extend(node.values())
        elif isinstance(node, list):
            stack.extend(node)
        elif isinstance(node, str):
            require(re.fullmatch(r"[ -~]*", node) is not None)
        else:
            require(type(node) == int)
    return value


def number(s):
    require(type(s) == str and len(s) <= 1000 and re.fullmatch(r"(0|-?[1-9][0-9]*)(/[1-9][0-9]*)?", s))
    v = Fraction(s)
    require(str(v) == s)
    return v


def uint(n):
    require(type(n) == int and n >= 0)
    return n


def vector(v, length):
    require(type(v) == list and len(v) == length)
    return v


def psd(a):
    """Exact Schur elimination with the first available positive diagonal."""
    n = len(a)
    require(all(len(row) == n for row in a))
    require(all(a[i][j] == a[j][i] for i in range(n) for j in range(n)), "not symmetric")
    active = list(range(n))
    rank = 0
    while active:
        t = active.pop(0)
        diag = a[t][t]
        require(diag >= 0, "indefinite")
        if not diag:
            require(all(a[t][i] == 0 == a[i][t] for i in active), "nonzero null row")
            continue
        rank += 1
        for u in active:
            if a[u][t]:
                scale = Fraction(a[u][t], diag)
                for v in active:
                    a[u][v] -= scale * a[t][v]
    return rank


@cache
def harmonic(n, k, i, j, t):
    # k matched pairs. Fix the first orientation and let exactly s signs differ.
    total = 0
    for s in range(k + 1):
        both = t - k + s
        if 0 <= both <= i - k and 0 <= j - k - both <= n - i - k:
            total += (-1) ** s * comb(k, s) * comb(i - k, both) * comb(n - i - k, j - k - both)
    return total * comb(n - 2 * k, i - k)


@cache
def symbol(q, t, a, h):
    # Coefficient of X^h in (1-X)^a (1+(q-2)X)^(t-a).
    if t < a:
        return 0
    poly = [1]
    for m in range(t):
        scale = -1 if m < a else q - 2
        poly = [x + scale * y for x, y in zip(poly + [0], [0] + poly)]
    return poly[h]


def spectrum(q, n, w, k, i):
    if w:
        return sum(
            (-1) ** s * comb(k, s) * comb(w - k, i - s) * comb(n - w - k, i - s)
            for s in range(min(i, k) + 1)
        )
    # K_k(i)/K_k(0) is the spherical function at distance i.
    y = sum(
        (-1) ** s * comb(i, s) * comb(n - i, k - s) * (q - 1) ** (k - s) for s in range(min(i, k) + 1)
    )
    return Fraction(y * comb(n, i) * (q - 1) ** i, comb(n, k) * (q - 1) ** k)


def parts(xs):
    return factorial(sum(xs)) // prod(factorial(r) for r in xs)


def normalize(groups):
    return tuple(
        sorted(tuple(sorted((s, c) for s, c in g if c)) for g in groups if any(c for s, c in g))
    )


@cache
def local(d, groups):
    # Integer maximum can only fall when any one letter has been prescribed.
    total = 0
    possible = 1
    boxes = []
    for g in groups:
        m = sum(c for _, c in g)
        possible *= parts([c for s, c in g]) * prod(s**c for s, c in g)
        total += m
        boxes.extend((m * s, c) for s, c in g)
    if total < d:
        return 1
    delta = sum((Fraction(c * c, k) for k, c in boxes), Fraction(d - total))
    if delta > 0:
        possible = min(possible, d // delta)
        while possible > 1:
            eq = 0
            for k, c in boxes:
                lo, hi = divmod(possible * c, k)
                eq += (k - hi) * lo * (lo - 1) + hi * lo * (lo + 1)
            if eq <= (total - d) * possible * (possible - 1):
                break
            possible -= 1
    for g in set(groups):
        m = sum(c for s, c in g)
        if g == ((1, 1),):
            continue
        for s, c in set(g):
            if possible <= 1:
                return 1
            smaller = list(groups)
            smaller.remove(g)
            remaining = list(g)
            remaining.remove((s, c))
            remaining.append((s, c - 1))
            smaller.append(remaining)
            possible = min(possible, m * s * local(d, normalize(smaller)) // c)
    return possible


def encode_tuple(xs):
    return ".".join(str(v) for v in xs)


def triple(i, j, k, h):
    return tuple(sorted([i, j, k])) + (h,)


def shift(q, state):
    for family in ((0, 1, 2), (3, 4)):
        for old, new in product(family, repeat=2):
            copies = (1, 1, q - 2, 1, q - 1)[new] - (old == new)
            if state[old] and copies:
                successor = list(state)
                successor[old] -= 1
                successor[new] += 1
                yield tuple(successor), state[old] * copies


def packing(key, pair, universe, q, n, d):
    require(q >= 3 and d in (4, 5, 6))
    coord = tuple(int(x) for x in key.split(".")[1:])
    i, x, h, z, mode = coord
    require(
        key == "B." + encode_tuple(coord)
        and i in pair
        and 0 <= x <= i - h - x
        and h >= 0
        and 0 <= z <= n - i
        and mode in range(1 + d % 2)
    )
    b = d // 2
    if d % 2 == 0:
        weights = [n // b] * b + [1]
    elif mode:
        v = [local(d, normalize([[(q - 1, b + 1), (1, l - b - 1)]])) for l in (n, n - b)]
        weights = [v[0]] * b + [v[0] - v[1], 1]
    else:
        weights = [1] * (b + 1)
    u = pair[i]
    row = Counter({u: weights[0]})
    # Compute exact distance distributions using the Hamming graph recurrence.
    last = {}
    shell = {(x, i - h - x, h, n - i - z, z): 1}
    for radius, weight in enumerate(weights):
        step = Counter()
        for state, c in shell.items():
            a, both, other, _, ext = state
            o = triple(i, i - a + ext, i - both + ext, other)
            if o in universe:
                row[o] -= c * weight
            if radius + 1 < len(weights):
                for dest, mult in shift(q, state):
                    step[dest] += mult * c
                step[state] -= radius * (q - 2) * c
        if radius + 1 < len(weights):
            for s, c in last.items():
                step[s] -= (n - radius + 1) * (q - 1) * c
            require(all(c >= 0 and c % (radius + 1) == 0 for c in step.values()))
            last, shell = shell, {s: c // (radius + 1) for s, c in step.items() if c}
    require(row[u] > 0 and min(row.values()) < 0)
    return row


class Space:
    def __init__(self, p, extra):
        q, n, d, w = self.p = p
        r = w or n
        allowed = [0] + list(range(d // 2 if w else d, r + 1))
        self.edges = pair = {i: (0, i, i, w - i if w else 0) for i in allowed}
        self.freq = freq = {}
        self.types = types = {}
        self.rules = {}
        # Invert the three distances and the last invariant to Venn cells.
        for i, j in product(range(r + 1), repeat=2):
            group = []
            for l in allowed:
                for h in range((w if w else (n if q > 2 else 0)) + 1):
                    if w:
                        t, s = h - w + i + j, w - l - h
                        left = [t, i - t, j - t, h]
                        right = [s, i - s, j - s, n - w - i - j + s]
                        if min(left + right) < 0:
                            continue
                        multiplicity = parts(left) * parts(right)
                    else:
                        if (i + j + h - l) % 2:
                            continue
                        t = (i + j + h - l) // 2
                        s = h
                        cells = [t - h, h, i - t, j - t, n - i - j + t]
                        if min(cells) < 0:
                            continue
                        multiplicity = parts(cells) * (q - 1) ** (i + j - t) * (q - 2) ** h
                    o = triple(i, j, l, h) if i in pair and j in pair else None
                    if o is not None:
                        require(freq.setdefault(o, multiplicity) == multiplicity)
                    group.append((o, pair[l], t, s))
            types[i, j] = group
        self.weights = {x: freq[x] for x in pair.values()}
        for i in allowed[1:]:
            if extra:
                families = (
                    [[(1, w - i), (1, i)], [(1, n - w - i), (1, i)]]
                    if w
                    else [[(1, n - i), (q - 1, i)]]
                )
                self.rules["S." + str(i)] = {
                    pair[0]: local(d, normalize(families)),
                    pair[i]: -freq[pair[i]],
                }
            for j in allowed[1:]:
                for o, e, t, s in types[i, j]:
                    if not o[0] or j > e[1]:
                        continue
                    choices, rem = divmod(freq[o], freq[pair[i]])
                    require(not rem)
                    bound = choices
                    if extra:
                        if w:
                            families = [
                                [(1, i - t), (1, t)],
                                [(1, j - t), (1, w - i - j + t)],
                                [(1, i - s), (1, s)],
                                [(1, j - s), (1, n - w - i - j + s)],
                            ]
                        else:
                            families = [
                                [(1, i - t), (1, t - s), (q - 2, s)],
                                [(1, n - i - j + t), (q - 1, j - t)],
                            ]
                        bound = local(d, normalize(families))
                    factor = gcd(choices, bound)
                    self.rules["T." + encode_tuple(o) + "." + str(i)] = {
                        o: -(choices // factor),
                        pair[i]: bound // factor,
                    }
        if w and extra:
            for t in range(1, w):
                degree = local(d, normalize([[(1, n - w), (1, w - t)]]))
                inequality = {pair[0]: comb(w, t) * (degree - 1)}
                for i in allowed[1:]:
                    inequality[pair[i]] = -freq[pair[i]] * comb(w - i, t)
                if not any(inequality.values()):
                    continue
                self.rules["D." + str(t)] = inequality
        self.spectral = [{pair[i]: spectrum(q, n, w, k, i) for i in allowed} for k in range(1, r + 1)]
        self.extra = extra

    def indices(self):
        q, n, d, w = self.p
        if w:
            for a in range(w + 1):
                for b in range(n - w + 1):
                    levels = [i for i in range(w + 1) if min(i, w - i) >= a and min(i, n - w - i) >= b]
                    if levels:
                        yield a, b, levels
        else:
            for b in range(n + 1):
                for a in range(b + 1 if q > 2 else 1):
                    if 2 * b <= n + a:
                        yield a, b, list(range(b, n - b + a + 1))

    def coefficient(self, i, j, t, s, a, b):
        q, n, d, w = self.p
        if w:
            return harmonic(w, a, i, j, t) * harmonic(n - w, b, i, j, s)
        if t < a:
            return 0
        return (
            harmonic(n - a, b - a, i - a, j - a, t - a)
            * symbol(q, t, a, s)
            * (q - 1) ** ((i - a) + (j - t))
        )

    def evaluate(self, proof, meta, distribution):
        scale = uint(proof["den"])
        require(scale > 0)
        origin = self.edges[0]
        result = Counter()
        for row, c in zip(self.spectral, vector(proof["linear"], len(self.spectral))):
            for o, k in row.items():
                result[o] += k * uint(c)
        require(isinstance(proof["cuts"], dict))
        for name, c in proof["cuts"].items():
            if self.extra and name.startswith("B."):
                row = packing(name, self.edges, self.freq, *self.p[:3])
            else:
                require(name in self.rules, "invalid cut")
                row = self.rules[name]
            for o, k in row.items():
                result[o] += k * uint(c)
        matrices = proof["matrices"]
        require(type(matrices) == dict)
        seen = set()
        rank = size = primal_rank = 0
        for a, b, indices in self.indices():
            m = len(indices)
            size += 2 * m
            dual = []
            for side in ["P", "N"]:
                key = encode_tuple([side, a, b])
                seen.add(key)
                require(key in matrices, "missing block")
                y = vector(matrices[key], m)
                require(all(type(k) == int for row in y for k in vector(row, m)))
                rank += psd([r.copy() for r in y])
                dual.append(y)
            if distribution:
                plus = [[0] * m for _ in indices]
                minus = [[0] * m for _ in indices]
            for u, i in enumerate(indices):
                for v, j in enumerate(indices):
                    y, yp = dual[0][u][v], dual[1][u][v]
                    for x, edge, t, s in self.types[i, j]:
                        coef = self.coefficient(i, j, t, s, a, b)
                        if x:
                            result[x] += coef * (y - yp)
                        result[edge] += coef * yp
                        if distribution:
                            mass = distribution.get(x, 0)
                            plus[u][v] += coef * mass
                            minus[u][v] += coef * (distribution[edge] - mass)
            if distribution:
                primal_rank += psd(plus) + psd(minus)
        require(seen == matrices.keys(), "matrix coverage")
        require(1 + Fraction(result[origin], scale) == number(meta["bound"]), "constant")
        margins = {}
        for x in self.freq:
            if x == origin:
                continue
            target = self.weights.get(x, 0)
            residual = -result[x] - scale * target
            require(residual >= 0, "dual inequality")
            margins[encode_tuple(x)] = str(Fraction(residual, scale * (target or 1)))
        require(margins == proof["slacks"], "orbit list")
        return dict(
            id=meta["id"],
            lp=meta["lp"],
            bound=meta["bound"],
            upper=meta["upper"],
            blocks=len(seen),
            pivots=size,
            positive=rank,
            primal_rank=primal_rank,
            orbits=len(margins),
            minimum=str(min(map(number, margins.values()))),
        )

    def check_linear(self, proof, meta):
        edges = list(self.edges.values())
        x = [Fraction(1)] + [number(v) for v in vector(proof["lp_primal"], len(edges) - 1)]
        y = [number(v) for v in vector(proof["lp_dual"], len(self.spectral))]
        require(min(x + y) >= 0)
        for row in self.spectral:
            require(sum(a * row[o] for a, o in zip(x, edges)) >= 0, "primal LP violation")
        for o in edges[1:]:
            require(
                self.weights[o] + sum(a * row[o] for a, row in zip(y, self.spectral)) <= 0,
                "dual LP violation",
            )
        require(number(meta["lp"]) == 1 + sum(y) == sum(a * self.weights[o] for a, o in zip(x, edges)))


def binary_hist(points, n, d, w):
    size = len(points)
    hist = Counter()
    if not w:
        # Test linearity by growing a basis, independent of codeword order.
        span = {0}
        for u in points:
            if u not in span:
                span.update([v ^ u for v in span])
                if len(span) > size:
                    break
        if span == set(points):
            by_size = {}
            for u in points:
                k = u.bit_count()
                require(not k or k >= d, "distance")
                by_size.setdefault(k, []).append(u)
            for i, first in by_size.items():
                for j, second in by_size.items():
                    if i <= j:
                        pairs = Counter((u ^ v).bit_count() for u in first for v in second)
                        for k, value in pairs.items():
                            if j <= k:
                                hist[i, j, k, 0] = size * value
            return hist
    # Unordered triples with distinct vertices, then use orbit stabilizers.
    hist[0, 0, 0, w] = size
    bins = [{} for _ in points]
    for i, x in enumerate(points):
        for j in range(i + 1, size):
            length = (x ^ points[j]).bit_count()
            require(length >= d, "minimum distance")
            r = length // 2 if w else length
            hist[0, r, r, w - r if w else 0] += 2
            bins[i][r] = bins[i].get(r, 0) | (1 << j)
    bit = [sum(1 << j for j, x in enumerate(points) if x & (1 << k)) for k in range(n)]
    all_points = (1 << size) - 1

    @cache
    def levels(mask):
        # Carry-save bitplanes of all intersection sizes in parallel.
        planes = []
        while mask:
            carry = bit[mask.bit_length() - 1]
            mask ^= 1 << (mask.bit_length() - 1)
            for i, z in enumerate(planes):
                planes[i], carry = z ^ carry, z & carry
            planes.append(carry)
            if not planes[-1]:
                planes.pop()
        buckets = [all_points]
        for maskbit in planes:
            buckets = [s & ~maskbit for s in buckets] + [s & maskbit for s in buckets]
        return [(i, m) for i, m in enumerate(buckets) if m]

    tally = Counter()
    for i, x in enumerate(points):
        for j in range(i + 1, size - 1):
            y = points[j]
            r = (x ^ y).bit_count() // (2 if w else 1)
            cells = levels(x & y if w else 0)
            for a, u in bins[i].items():
                for b, v in bins[j].items():
                    both = u & v
                    if both:
                        for h, bucket in cells:
                            f = (both & bucket).bit_count()
                            if f:
                                tally[r, a, b, h] += f
    levels.cache_clear()
    for (r, a, b, h), v in tally.items():
        sym = prod(factorial(k) for k in Counter((r, a, b)).values())
        hist[triple(r, a, b, h)] += v * sym
    return hist


def witness(space, strings, size):
    q, n, d, w = space.p
    for text in vector(strings, size):
        require(type(text) == str and len(text) == n and re.fullmatch("[0-" + str(q - 1) + "]+", text))
        require(w == 0 or text.count("1") == w)
    require(len(set(strings)) == size)
    if q == 2:
        data = binary_hist([int(s, 2) for s in strings], n, d, w)
    else:
        data = Counter()
        code = {tuple(int(x) for x in s) for s in strings}
        for x in code:
            i = n - x.count(0)
            require(i == 0 or i >= d, "nonbinary distance")
            for y in code:
                diff = (
                    tuple((a - b) % 3 for a, b in zip(x, y))
                    if q == 3
                    else tuple(a ^ b for a, b in zip(x, y))
                )
                require(diff in code, "additive translations")
                j, k = n - y.count(0), n - diff.count(0)
                if i <= j <= k:
                    h = sum(1 for a, b in zip(x, y) if a and b and a != b)
                    data[i, j, k, h] += size
    require(data.keys() <= space.freq.keys())
    require(sum(data[e] for e in space.edges.values()) == size * size)
    require(sum(parts(Counter(o[:3]).values()) * freq for o, freq in data.items()) == size**3)
    density = {o: Fraction(data[o], v * size) for o, v in space.freq.items()}
    require(density[space.edges[0]] == 1)
    for row in space.spectral + list(space.rules.values()):
        require(sum(v * density[o] for o, v in row.items()) >= 0, "witness inequality")
    return density


def verify(doc, expected):
    require(
        set(doc) == set("statement den linear cuts matrices slacks words lp_primal lp_dual".split())
    )
    meta = doc["statement"]
    require(set(meta) == set("params id bound upper lp witness level tag".split()) and meta == expected)
    q, n, d, w = params = tuple(uint(u) for u in vector(meta["params"], 4))
    require(
        1 <= d <= n <= 24 and q in {2, 3, 4} and (not w or (q == 2 and d % 2 == 0 and d <= 2 * w <= n))
    )
    require(meta["level"] in ("base", "cut", "odd") and meta["tag"] == "N0")
    extra = meta["level"] != "base"
    name = ("J-%d-%d-%d" % (n, d, w) if w else "H%d-%d-%d" % (q, n, d)) + (
        "-" + meta["level"] if extra else ""
    )
    require(re.fullmatch(r"(J|H[234])(-[0-9]+){2,3}(-(cut|odd))?", meta["id"]) and meta["id"] == name)
    require(
        1 <= uint(meta["upper"]) == number(meta["bound"]) // 1
        and number(meta["bound"]) <= number(meta["lp"])
    )
    space = Space(params, extra)
    if meta["level"] == "odd":
        require(q == 2 and w == 0 and meta["upper"] % 2 == 0)
        count = meta["upper"] + 1
        for k, terms in enumerate(space.spectral, 1):
            space.rules["O." + str(k)] = {
                o: count * a - int(o == space.edges[0]) for o, a in terms.items()
            }
    space.check_linear(doc, meta)
    require(type(meta["witness"]) == str)
    density = None
    if meta["witness"]:
        density = witness(space, doc["words"], meta["upper"])
    else:
        require(doc["words"] == [])
    result = space.evaluate(doc, meta, density)
    result["witness_size"] = len(doc["words"])
    return result


def read(path, expected):
    require(os.path.isfile(path) and not os.path.islink(path))
    with open(path, "rb") as f:
        content = f.read(8000001)
    require(sha256(content).hexdigest() == expected, "checksum mismatch")
    return decode(content)


def main():
    manifest = read(os.path.join(HERE, "manifest.json"), LOCK)
    root = os.path.join(HERE, "certificates")
    require(type(manifest) == list and manifest and not os.path.islink(root))
    paths = [entry["statement"]["id"] + ".json" for entry in manifest]
    require(paths == sorted(os.listdir(root)) and len(paths) == len(set(paths)))
    proofs = []
    for record, name in zip(manifest, paths):
        require(
            set(record) == {"sha256", "statement"} and re.fullmatch("[0-9a-f]{64}", record["sha256"])
        )
        doc = read(os.path.join(root, name), record["sha256"])
        proofs.append(verify(doc, record["statement"]))
    target = sys.argv[1] if len(sys.argv) > 1 else os.path.join(HERE, "independent_recheck_report.json")
    if target != "-":
        with open(target, "w", encoding="ascii") as f:
            json.dump(
                {"verified": len(proofs), "manifest": LOCK, "certificates": proofs},
                f,
                indent=2,
                sort_keys=True,
            )
            f.write("\n")
    print(
        "Independently checked",
        len(proofs),
        "proofs and",
        sum(p["witness_size"] for p in proofs),
        "witness words",
    )


if __name__ == "__main__":
    main()
