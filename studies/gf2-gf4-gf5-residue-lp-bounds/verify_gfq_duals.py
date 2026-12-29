#!/usr/bin/env python3
"""Offline proof kernel. Only the standard library, no discovery code."""

import csv
import gzip
import hashlib
import json
from collections import Counter
from copy import deepcopy
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import comb
from pathlib import Path

ROOT = Path(__file__).resolve().parent
C = ROOT / "certificates"
SCOPE = {2: 128, 4: 130, 5: 130}
RECEIPT = "1f6619a9922eea851e7e06975d265cbd15c19f8309a552913b16ffb8f75cdefd"


def check(ok, why):
    if not ok:
        raise SystemExit(why)


def integer(*xs):
    if any(type(x) is not int for x in xs):
        raise SystemExit("not an integer")


def reject_number(s):
    raise SystemExit("non-integral JSON")


def dictionary(seq):
    m = dict(seq)
    check(len(m) == len(seq), "duplicate JSON key")
    return m


def parse(s):
    return json.loads(
        s,
        object_pairs_hook=dictionary,
        parse_float=reject_number,
        parse_constant=reject_number,
    )


def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def baseline():
    data = ROOT / "data"
    receipts = data / "receipts.jsonl"
    check(digest(receipts) == RECEIPT, "changed source receipt")
    live = {}
    for r in map(parse, receipts.read_text().splitlines()):
        q = r["q"]
        top = 130 if q == 5 else 256
        p = data / f"gf{q}.csv"
        check(digest(p) == r["csv_sha256"], "wrong table")
        rows = list(csv.reader(p.read_text().splitlines()))
        check(
            rows.pop(0) == ["n", "k", "lo", "hi"] and len(rows) * 2 == top * (top + 1),
            "coverage",
        )
        it = iter(rows)
        for n in range(1, top + 1):
            dims = [[0, 0] for _ in range(n + 1)]
            for k in range(1, n + 1):
                a, b, l, u = map(int, next(it))
                check((a, b) == (n, k) and 1 <= l <= u <= n, "Grassl cell")
                if n <= SCOPE[q]:
                    for side, maximum in enumerate((l, u)):
                        for d in range(1, maximum + 1):
                            dims[d][side] = k
            if n <= SCOPE[q]:
                for d, (lo, hi) in enumerate(dims[1:], 1):
                    check(1 <= lo <= hi <= n, "inversion")
                    if lo < hi:
                        live[q, n, d] = (lo, hi)
    prior = {key: {} for key in live}
    for name, pin in [
        (
            "bounds.csv",
            "6098467b5d6c2172f60e8d9ad8fe1684fddcd37c8591d1b17546fe60d72255e8",
        ),
        (
            "five/bounds.csv",
            "7da128ee3a991c8922c74dedbda3a7c515f6dafd7e953336d1c98ef5330b82e7",
        ),
    ]:
        check(digest(ROOT / "prior_art" / name) == pin, "prior table digest")
        rows = csv.reader((ROOT / "prior_art" / name).read_text().splitlines())
        check(next(rows) == ["q", "n", "d", "upper", "source"], "prior columns")
        for q, n, d, u, source in rows:
            key = int(q), int(n), int(d)
            if key in live:
                check(
                    source not in prior[key] and int(u) >= live[key][0],
                    "bad comparison",
                )
                prior[key][source] = int(u)
    check(all(prior.values()), "missing comparison")
    return live, prior


@lru_cache(48)
def polynomials(q, n):
    # Multiply a column polynomial by (1-z)/(1+(q-1)z).
    cols = [[comb(n, j) * (q - 1) ** j for j in range(n + 1)]]
    for _ in range(n):
        old = cols[-1]
        new = [1]
        for j in range(1, n + 1):
            new.append(old[j] - old[j - 1] - (q - 1) * new[-1])
        cols.append(new)
    return tuple(zip(*cols))


def sparse(m, n):
    check(type(m) is dict, "expected sparse vector")
    w = {}
    for s, v in m.items():
        integer(v)
        check(
            s.isascii() and s.isdigit() and str(int(s)) == s and 1 <= int(s) <= n,
            "coefficient index",
        )
        w[int(s)] = v
    return w


def dot(K, co, x):
    return sum(t * K[j][x] for j, t in co.items())


def support(q, n, d, removed):
    return [i for i in range(d, n + 1) if i not in removed and (q != 2 or i % 2 == 0)]


def optimal(q, n, k, d, removed, cert):
    num, den, aa, scale, vv = cert
    integer(num, den, scale)
    check(min(num, den, scale) > 0, "bad denominator")
    a = sparse(aa, n)
    v = sparse(vv, n)
    X = support(q, n, d, removed)
    check(set(a) <= set(X) and all(x >= 0 for x in a.values()), "primal support")
    check(all(x >= 0 for x in v.values()), "dual sign")
    K = polynomials(q, n)
    check(den + dot(K, v, 0) == num, "dual value")
    check(
        Fraction(num, den) == Fraction(scale + sum(a.values()), scale) < q**k,
        "duality or threshold",
    )
    for i in X:
        check(den + dot(K, v, i) <= 0, "positive dual column")
    for row in K[1:]:
        check(
            scale * row[0] + sum(t * row[i] for i, t in a.items()) >= 0,
            "negative MacWilliams transform",
        )


def plain(q, n, k, d, removed, side, p, coeff, val):
    w = sparse(coeff, n)
    integer(p, val)
    check(side in ("A", "B"), "side")
    dual = side == "B"
    allowed = set(range(1, d)) | set(removed) if dual else set()
    check(all(t <= 0 or j in allowed for j, t in w.items()), "ray sign")
    K = polynomials(q, n)
    cols = range(1, n + 1) if dual else support(q, n, d, removed)
    check(all(p + dot(K, w, j) >= 0 for j in cols), "ray support")
    check(p + dot(K, w, 0) == val > p * q ** (n - k if dual else k), "ray threshold")


def ranks(q, n, k):
    # Enumerate hull dimensions. The binary even Gram matrix is alternating.
    for h in range(min(k, n - k) + 1):
        s = k - h
        if q == 4:
            yield h, (-1) ** s
        if q == 2 and s % 2 == 0:
            yield h, 1
            if h:
                yield h, 0
            if s:
                yield h, -1


def phase(q, n, side, j, i=0):
    if q == 4:
        return (-1) ** j
    if side == "A":
        return (1, 0, -1, 0)[j % 4]
    x = (2 * j - 2 * (i % 2) - n) % 8
    return (1, 1, 0, -1, -1, -1, 0, 1)[x]


def amplitude(q, h, r):
    return (4**h // 2**r) if q == 4 else (2**h // 2 ** (r // 2))


def shift_cost(q, n, d, h, r, sgn, i, eps):
    A = amplitude(q, h, r)
    if q == 4:
        room = (4**r + eps * 2**r) // 2 - int(sgn == eps)
    else:
        maximum = 2**r
        if (n + 2 * i) % 4:
            maximum //= 2
        difference = phase(q, n, "B", 0, i) * (2**h // A)
        room = max(
            0, (maximum + eps * difference) // 2 - int(i % 2 == 0 and sgn == eps)
        )
    J = 1
    for w in range(1, i + 1):
        if 2 * w >= d:
            J = (q - 1) * (n - i + w) * J // w
    count = min(comb(n, i) * (q - 1) ** i, room * J)
    b = r + int(sgn == 0)
    if (b + 1) * i < d:
        count = min(
            count, sum(comb(b, j) * (q - 1) ** j for j in range(1, min(i, b) + 1))
        )
    return A * count


def rank_proof(q, n, k, d, ex, rays, extend):
    integer(extend)
    check(
        q in (2, 4) and extend in (0, 1) and (not extend or q == 4 and d % 2),
        "extension hypothesis",
    )
    K = polynomials(q, n)
    work = []
    for side, p, t, coeff, L, z in rays:
        integer(p, t, z)
        check(side in ("A", "B"), "rank side")
        dual = side == "B"
        w = sparse(coeff, n)
        if dual:
            check(all(i < d or i in ex for i in w), "uncertified dual equality")
        else:
            check(all(v <= 0 for v in w.values()) and not L, "primal multiplier sign")
        for i, u, c in L:
            integer(i, u, c)
            check(1 <= i < d and abs(u) == 1 and c > 0, "bad shift multiplier")

        def evaluate(j):
            return (
                p
                + t * phase(q, n, side, j)
                + dot(K, w, j)
                + sum(c * u * K[i][j] * phase(q, n, side, j, i) for i, u, c in L)
            )

        fixed = {0, n} if dual and q == 2 else {0}
        check(sum(evaluate(j) for j in fixed) == z, "rank constant")
        domain = range(1, n + 1) if dual else support(q, n, d, ex)
        check(
            all(evaluate(j) >= 0 for j in domain if j not in fixed), "rank column sign"
        )
        work.append((n - k if dual else k, p, t, L, z))
    gaps = []
    for hull, sign in ranks(q, n, k):
        if extend and k - hull == 1:
            continue
        best = None
        for h, p, t, L, z in work:
            r = h - hull
            s = (-1) ** r if q == 4 else sign
            upper = p * q**h + t * s * amplitude(q, h, r)
            for i, eps, c in L:
                upper += c * shift_cost(q, n, d, h, r, s, i, eps)
            best = z - upper if best is None else max(best, z - upper)
        check(
            best is not None and best > 0,
            "uncovered rank " + str((q, n, k, d, hull, sign)),
        )
        gaps.append(best)
    return min(gaps)


@lru_cache(31)
def lines(S):
    # Ordered tuples, without assuming any ordering among the other five points.
    out = {b: [] for b in S}
    for t in product(S, repeat=5):
        b = (-sum(t)) % 5
        if b in S:
            out[b].append(t)
    return out


def quinary(n, k, d, side, rays):
    check(side in ("A", "B"), "quinary side")
    h = k if side == "A" else n - k
    check(h >= 2, "no projective lines")
    M = 5**h
    K = polynomials(5, n)
    start = d if side == "A" else 1
    data = []
    for p, m in rays:
        integer(*p)
        co = sparse(m, n)
        check(
            len(p) == 5 and all(c >= 0 or side == "B" and j < d for j, c in co.items()),
            "line sign or shape",
        )
        data.append((p, [dot(K, co, j) for j in range(n + 1)]))
    for mask in range(1, 32):
        S = tuple(i for i in range(5) if mask & (1 << i))
        opts = lines(S)
        if not all(opts.values()):
            continue
        for p, u in data:
            low = max(
                4 * p[b] + (M // 5 - 1) * min(sum(p[x] for x in t) for t in opts[b])
                for b in S
            )
            if all(
                u[0] + (M - 1) * (p[j % 5] + u[j]) < low
                for j in range(start, n + 1)
                if j % 5 in S
            ):
                break
        else:
            raise SystemExit("uncovered quinary residue set " + str(S))


def pencil(q, n, k, d, w, removed, off, coeff, v):
    integer(v)
    check(v == 0 or q in (2, 4), "unknown phase")
    K = polynomials(q, w)
    J = polynomials(q, n - w)

    def potential(x, y):
        return sum(c * K[i][x] * J[j][y] for i, j, c in coeff) + (
            v * phase(q, n, "A", x + y) if v else 0
        )

    for i, j, c in coeff:
        integer(i, j, c)
        check(0 <= i <= w and 0 <= j <= n - w and c > 0, "bad split coefficient")
    const = potential(0, 0) + (q - 1) * potential(w, 0)
    best = None
    # Deficits w-x of the q inside weights are nonnegative and add to w.
    # Compute the exact maximum by q max-plus convolutions.
    allowed = set(support(q, n, d, removed))
    for t in range(1, n - w + 1):
        if t in off:
            continue
        choices = [(w - x, potential(x, t)) for x in range(w + 1) if x + t in allowed]
        partial = {0: 0}
        for _ in range(q):
            more = {}
            for a, b in choices:
                for u, val in partial.items():
                    if a + u <= w and (a + u not in more or val + b > more[a + u]):
                        more[a + u] = val + b
            partial = more
        if w in partial and (best is None or best < partial[w]):
            best = partial[w]
    check(best is not None, "empty pencil")
    return const + (q ** (k - 1) - 1) * best


def leaf(q, n, k, d):
    integer(n, k, d)
    check(n >= 0 and k >= 1 and d >= 1, "child parameters")
    if n < sum(1 + (d - 1) // q**i for i in range(k)):
        return True
    return q**k * sum(comb(n, j) * (q - 1) ** j for j in range((d - 1) // 2 + 1)) > q**n


def node(q, t, z, known):
    n, k, d = t
    integer(q, n, k, d)
    check(
        q in SCOPE and 1 <= k < n <= 131 and 1 <= d <= n and t not in known,
        "field, parameters or duplicate",
    )
    ty, *args = z
    deps = []

    def need(a, b, c):
        key = a, b, c
        if leaf(q, a, b, c):
            return
        check(key in known, "unproved or forward dependency " + str(key))
        deps.append(key)

    def residual(a, b, c, x):
        integer(x)
        check(
            b > 1 and c <= x <= a and (q - 1) * x < q * c, "strict residual condition"
        )
        return a - x, b - 1, (q * c - (q - 1) * x + q - 1) // q

    def excise(a, b, c, xs):
        check(xs == sorted(set(xs)), "residual list")
        for x in xs:
            need(*residual(a, b, c, x))

    label = None
    if q == 2 and d % 2:
        check(z == ["parity"], "odd distance")
        need(n + 1, k, d + 1)
    elif ty == "raise":
        check(args == [d], "raise threshold")
        integer(*args)
        excise(n, k, d, args)
        need(n, k, d + (2 if q == 2 else 1))
    elif ty == "line5":
        check(q == 5 and len(args) == 2, "field for line proof")
        quinary(n, k, d, *args)
        label = "Line residues"
    else:
        check(ty in ("lp", "ray", "rank", "pencil", "mix"), "unknown proof rule")
        ex = args[0]
        excise(n, k, d, ex)
        if ty in ("lp", "ray"):
            if ty == "lp":
                optimal(q, n, k, d, *args)
            else:
                plain(q, n, k, d, *args)
            label = "Residual" if ex else "LP"
        elif ty == "rank":
            gap = rank_proof(q, n, k, d, *args)
            if args[-1]:
                need(n + 1, k, d + 1)
            label = (
                "Extension"
                if args[-1]
                else ("Shift" if any(r[4] for r in args[1]) else "Residue")
            )
            if t in ((125, 111, 6), (59, 52, 5), (119, 111, 5)):
                print("Rank gap", q, t, gap)
        elif ty == "pencil":
            ex, cuts, limit = args
            integer(limit)
            check(d < limit <= n and len(cuts) > 0, "pencil endpoint")
            removed = set(ex)
            for w, off, co in cuts:
                check(w not in removed, "repeated center")
                excise(*residual(n, k, d, w), off)
                gap = -pencil(q, n, k, d, w, removed, off, co, 0)
                check(gap > 0, "split separation")
                if t in ((59, 6, 44), (81, 6, 58)):
                    print("Split gap", q, t, gap)
                removed.add(w)
            check(
                all(x >= limit for x in support(q, n, d, removed)),
                "unproved pencil weights",
            )
            need(n, k, limit)
            label = "Split"
        elif ty == "mix":
            ex, off, rays = args
            excise(*residual(n, k, d, d), off)
            for co, v, val in rays:
                integer(val)
                check(pencil(q, n, k, d, d, ex, off, co, v) == val, "mixed maximum")
            possible = (
                {0}
                if q == 5
                else {u * amplitude(q, k, k - h) for h, u in ranks(q, n, k)}
            )
            check(
                all(any(val < v * x for co, v, val in rays) for x in possible),
                "mixed rank gap",
            )
            need(n, k, d + (2 if q == 2 else 1))
            label = "Split" if q == 5 else "Split+rank"
    return label, deps


def load_dag(q):
    db = {}
    samples = {}
    with gzip.open(C / f"gf{q}.jsonl.gz", "rb") as f:
        for line in f:
            n, k, d, z = parse(line)
            t = n, k, d
            rec = node(q, t, z, db)
            db[t] = rec
            if z[0] not in samples:
                samples[z[0]] = (t, z)
            if t in ((125, 111, 6), (59, 6, 44), (116, 7, 83)):
                samples[t] = (t, z)
    return db, samples


def witness(q, n, k, dist, strings):
    integer(q, n, k, dist)
    check(
        q in SCOPE and 0 < k < n <= SCOPE[q] and len(strings) == k and 0 < dist <= n,
        "witness shape",
    )
    check(
        all(
            type(s) is str and len(s) == n and set(s) <= set("01234"[:q])
            for s in strings
        ),
        "witness symbol",
    )
    rows = [list(map(int, s)) for s in strings]

    # Polynomial basis 1, X with X^2=X+1 in the quaternary case.
    def times(a, b):
        if q != 4:
            return a * b % q
        c = (b if a & 1 else 0) ^ ((b << 1) if a & 2 else 0)
        return c ^ 7 if c >= 4 else c

    def neg(a):
        return -a % 5 if q == 5 else a

    def add(a, b):
        return (a + b) % 5 if q == 5 else a ^ b

    piv = []
    for j in range(n):
        r = len(piv)
        pos = next((i for i in range(r, k) if rows[i][j]), None)
        if pos is None:
            continue
        rows[pos], rows[r] = rows[r], rows[pos]
        inv = next(i for i in range(1, q) if times(i, rows[r][j]) == 1)
        rows[r] = [times(inv, x) for x in rows[r]]
        for i in range(k):
            if i != r and rows[i][j]:
                a = neg(rows[i][j])
                rows[i] = [add(x, times(a, y)) for x, y in zip(rows[i], rows[r])]
        piv.append(j)
    # The pivot columns project the row space bijectively onto all q^k inputs.
    check(
        len(piv) == k
        and all(rows[i][j] == int(i == u) for i in range(k) for u, j in enumerate(piv)),
        "generator rank",
    )
    dual = k > n - k
    G = rows
    if dual:
        G = []
        for j in range(n):
            if j not in piv:
                v = [0] * n
                v[j] = 1
                for i, b in enumerate(piv):
                    v[b] = neg(rows[i][j])
                G.append(v)
    size = q ** len(G)
    check(size <= 1000000, "unexpected enumeration size")
    counts = [0] * (n + 1)
    if q == 5:
        # Each byte holds one coordinate sum, with no inter-byte carry.
        check(4 * len(G) < 256, "carry")
        lookup = bytes(i % 5 for i in range(256))
        options = [
            [int.from_bytes(bytes(t * x % 5 for x in row), "little") for t in range(5)]
            for row in G
        ]
        for words in product(*options):
            b = sum(words).to_bytes(n, "little").translate(lookup)
            counts[n - b.count(0)] += 1
    else:

        def pack(row, t):
            lo = hi = 0
            for x in row:
                a = times(t, x)
                lo = 2 * lo + (a & 1)
                hi = 2 * hi + (a >> 1)
            return lo, hi

        options = [[pack(row, t) for t in range(q)] for row in G]

        def visit(i, lo, hi):
            if i == len(G):
                counts[(lo | hi).bit_count()] += 1
                return
            for a, b in options[i]:
                visit(i + 1, lo ^ a, hi ^ b)

        visit(0, 0, 0)
    check(counts[0] == 1 and sum(counts) == size, "enumeration cardinality")
    if dual:
        spectrum = []
        for row in polynomials(q, n):
            m, r = divmod(sum(x * y for x, y in zip(counts, row)), size)
            check(m >= 0 and r == 0, "dual integrality")
            spectrum.append(m)
        counts = spectrum
    check(
        sum(counts) == q**k
        and counts[0] == 1
        and all(x % (q - 1) == 0 for x in counts[1:]),
        "distinct words or scalar orbits",
    )
    check(counts[dist] > 0 and not any(counts[1:dist]), "witness distance")
    return counts[dist]


def claim(row, live, prior, db):
    q, n, d, lo, old, u, limit = map(int, row[:7])
    tag, matched, label, action = row[7:11]
    x, y, z = map(int, row[11:])
    key = (q, n, d)
    check(key in live and live[key] == (lo, old) and lo <= u < old, "claim interval")
    comp = prior[key]
    matches = "|".join(sorted(s for s, v in comp.items() if v <= u)) or "-"
    check(
        min(old, *comp.values()) == limit
        and matches == matched
        and tag == ("N1" if u < limit else "N0"),
        "prior comparison",
    )
    check((x, y, z) in db and db[x, y, z][0] == label, "unknown root or method")
    parity = int(q == 2 and d % 2 == 1)
    length = n + parity
    dist = d + parity
    expected = (
        "propagate" if (length, dist) != (x, z) else "extend" if parity else "direct"
    )
    check(expected == action and dist >= z, "puncturing distance")
    loss = max(0, length - x - (dist - z))
    check(u + 1 - loss == y, "shortening dimension")
    return key, (x, y, z), u == lo


def reach(graph, roots):
    done = set()
    active = set()

    def visit(t):
        if t in done:
            return
        check(t not in active and t in graph, "cyclic or missing dependency")
        active.add(t)
        for child in graph[t][1]:
            visit(child)
        active.remove(t)
        done.add(t)

    for t in roots:
        visit(t)
    check(len(done) == len(graph), "unused proof")


def mutations(db, samples, raw, live, prior, claims):
    labels = []
    reasons = {
        "sign": "dual sign",
        "unit": "dual value",
        "primal scaling": "duality or threshold",
        "wrong field": "dual value",
        "forward edge": "unproved or forward dependency (117, 7, 84)",
        "cycle": "cyclic or missing dependency",
        "duplicate node": "field, parameters or duplicate",
        "strict boundary": "strict residual condition",
        "forged zero": "unproved or forward dependency (29, 3, 4)",
        "shift sign": "bad shift multiplier",
        "rank coverage": "uncovered rank",
        "shift order": "bad shift multiplier",
        "split cut": "split separation",
        "line masks": "uncovered quinary residue set",
        "witness distance": "witness distance",
        "witness rank": "generator rank",
        "missing parity": "puncturing distance",
        "stronger conclusion": "shortening dimension",
        "duplicate key": "duplicate JSON key",
        "decimal": "non-integral JSON",
    }

    def reject(label, fn):
        try:
            fn()
        except SystemExit as e:
            check(str(e).startswith(reasons[label]), "unexpected rejection " + str(e))
            labels.append(label)
        else:
            raise SystemExit("mutation accepted " + label)

    t, record = samples[5]["lp"]
    for mode in ("sign", "unit"):
        broken = deepcopy(record)
        v = broken[2][4]
        j = next(i for i in v if v[i] > 0)
        v[j] = -v[j] if mode == "sign" else v[j] + 1
        reject(mode, lambda: node(5, t, broken, {}))
    bad = deepcopy(record)
    bad[2][3] += 1
    reject("primal scaling", lambda: node(5, t, bad, {}))
    reject("wrong field", lambda: node(4, t, record, {}))
    root = (116, 7, 83)
    reject("forward edge", lambda: node(4, root, samples[4][root][1], {}))
    cycle = deepcopy(db[4])
    cycle[117, 7, 84][1].append(root)
    reject("cycle", lambda: reach(cycle, [root]))
    reject("duplicate node", lambda: node(5, t, record, db[5]))
    reject(
        "strict boundary",
        lambda: node(5, (25, 6, 16), ["ray", [20], "A", 0, {}, 1], {}),
    )
    reject(
        "forged zero", lambda: node(5, (50, 4, 20), ["ray", [21], "A", 0, {}, 1], {})
    )
    key, r = samples[2][(125, 111, 6)]
    bad = deepcopy(r)
    bad[2][1][4][0][2] *= -1
    reject("shift sign", lambda: node(2, key, bad, {}))
    bad = deepcopy(r)
    bad[2].pop()
    reject("rank coverage", lambda: node(2, key, bad, {}))
    bad = deepcopy(r)
    bad[2][1][4][0][0] = 6
    reject("shift order", lambda: node(2, key, bad, {}))
    key, r = samples[5][(59, 6, 44)]
    bad = deepcopy(r)
    bad[2][0][2] = [[0, 1, 1]]
    reject(
        "split cut",
        lambda: node(5, key, bad, {k: v for k, v in db[5].items() if k != key}),
    )
    key, r = samples[5]["line5"]
    reject("line masks", lambda: node(5, key, ["line5", r[1], []], {}))
    bad = deepcopy(raw[0])
    bad[3] += 1
    reject("witness distance", lambda: witness(*bad))
    bad = deepcopy(raw[0])
    bad[4][0] = bad[4][1]
    reject("witness rank", lambda: witness(*bad))
    bad = next(r.copy() for r in claims if r[10] == "extend")
    bad[10] = "direct"
    reject("missing parity", lambda: claim(bad, live, prior, db[2]))
    bad = next(r.copy() for r in claims if r[10] == "propagate")
    bad[5] = str(int(bad[5]) - 1)
    reject("stronger conclusion", lambda: claim(bad, live, prior, db[2]))
    reject("duplicate key", lambda: parse('{"1":2,"1":3}'))
    reject("decimal", lambda: parse("[1.0]"))
    check(set(labels) == set(reasons), "mutation coverage")
    print("Rejected", len(labels), ", ".join(labels))


def compact():
    # Small-coefficient versions of the six candidate equalities.
    special = [
        (
            2,
            125,
            111,
            6,
            [
                ["B", 3633, -220, {"2": 113, "4": 3}, [], 59907456],
                [
                    "B",
                    4645,
                    -223,
                    {"2": 168, "4": 4},
                    [[2, -1, 15], [3, 1, 1]],
                    81012736,
                ],
            ],
            159104,
        ),
        (
            4,
            59,
            52,
            5,
            [
                ["B", 4777, -372, {"1": 116, "2": 121, "3": 4, "4": 2}, [], 79129600],
                [
                    "B",
                    2378,
                    -27,
                    {"1": 56, "2": 50, "3": 2, "4": 1},
                    [[2, 1, 9]],
                    39541496,
                ],
            ],
            101376,
        ),
        (
            4,
            119,
            111,
            5,
            [
                ["B", 10135, 526, {"1": 118, "2": 108, "3": 2, "4": 1}, [], 664864256],
                [
                    "B",
                    9882,
                    275,
                    {"1": 118, "2": 120, "3": 2, "4": 1},
                    [[2, 1, 12]],
                    666380288,
                ],
            ],
            118272,
        ),
    ]
    for q, n, k, d, rays, gap in special:
        check(rank_proof(q, n, k, d, [], rays, 0) == gap, "short rank certificate")

    # A higher true distance can be reduced to d by zeroing coordinates.
    def child(q, n, k, d, w):
        check(k >= 2 and d <= w <= n and (q - 1) * w < q * d, "short residual")
        return n - w, k - 1, d - (q - 1) * w // q

    for w in [65, 66]:
        e = child(4, 81, 6, 58, w)
        check(leaf(4, *child(4, *e, e[-1])), "short quaternary exclusion")
    e = child(4, 81, 6, 58, 58)
    check(leaf(4, *child(4, *e, 17)), "short residual spectrum")
    check(child(5, 59, 6, 44, 51) == (8, 5, 4), "short quinary exclusion")
    plain(
        5,
        8,
        5,
        4,
        [],
        "A",
        -120,
        {"1": -70, "2": -36, "3": -15, "4": -4, "7": -1},
        -275000,
    )
    check(leaf(5, *child(5, 59, 6, 44, 52)), "short quinary sphere")
    for q, n, d, ex, off, vec, gap in [
        (4, 81, 58, [65, 66], [17], [767, 102, 12, 48, 5, 2], 5376),
        (5, 59, 44, [51, 52], [], [75, 10, 1, 10, 1, 1], 315500),
    ]:
        co = [
            (i, j, c)
            for (i, j), c in zip([(0, 1), (0, 2), (0, 3), (2, 0), (2, 1), (3, 0)], vec)
        ]
        check(pencil(q, n, 6, d, d, ex, off, co, 0) == -gap, "short pencil")
    dual_lines = [
        (
            [0, 83831, 167661, 251492, -83831],
            [-114399, -47671, -5106, -1331, -100, -18],
        ),
        ([0, 240486, 180364, 120243, 60121], [-51107, -14803, -1907, -406, -36, -5]),
    ]
    quinary(
        56,
        47,
        7,
        "B",
        [(p, {str(i): v for i, v in enumerate(co, 1)}) for p, co in dual_lines],
    )
    print("Compact arguments PASS")


def main():
    compact()
    live, prior = baseline()
    db = {}
    samples = {}
    for q in SCOPE:
        db[q], samples[q] = load_dag(q)
        print("PASS GF", q, "open", sum(x[0] == q for x in live), "nodes", len(db[q]))
    rows = list(csv.reader((C / "claims.csv").read_text().splitlines()))
    check(
        rows.pop(0)
        == (
            "q,n,d,lower,upper,proved,prior,tag,matches,method,action,root_n,root_k,root_d".split(
                ","
            )
        ),
        "claim header",
    )
    seen = set()
    exact = {}
    used = {q: set() for q in SCOPE}
    stats = Counter()
    for row in rows:
        q = int(row[0])
        check(q in SCOPE, "claim field")
        key, root, equality = claim(row, live, prior, db[q])
        check(key not in seen, "duplicate claim")
        seen.add(key)
        used[q].add(root)
        stats[q, row[7]] += 1
        if equality:
            exact[key] = int(row[5])
    for q in SCOPE:
        reach(db[q], used[q])
    alternate = set()
    for data in (ROOT / "prior_art/five/qr.jsonl").read_text().splitlines():
        n, k, d, z = parse(data)
        check(
            z[0] == "line5" and (n, k, d) not in alternate and (5, n, d) in seen,
            "additional quinary proof",
        )
        node(5, (n, k, d), z, {})
        alternate.add((n, k, d))
    check(len(alternate) == 16, "quinary proof count")
    raw = parse((ROOT / "witnesses/core.json").read_bytes())
    completed = set()
    for q, n, k, d, G in raw:
        matches = [x for x in exact if x[:2] == (q, n) and exact[x] == k and x[2] <= d]
        check(matches and not set(matches) & completed, "witness target")
        completed.update(matches)
        print("Witness", q, n, k, d, "A_min", witness(q, n, k, d, G))
    check(completed == set(exact), "missing witness")
    check(
        stats
        == {
            (2, "N0"): 6,
            (2, "N1"): 84,
            (4, "N0"): 502,
            (4, "N1"): 49,
            (5, "N0"): 2438,
            (5, "N1"): 24,
        }
        and len(exact) == 14,
        "incomplete claim set",
    )
    mutations(db, samples, raw, live, prior, rows)
    print(
        "PASS",
        len(seen),
        "strict reductions",
        sorted(stats.items()),
        len(exact),
        "equalities",
    )


if __name__ == "__main__":
    main()
