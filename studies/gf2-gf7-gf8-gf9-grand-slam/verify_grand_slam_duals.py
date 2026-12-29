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
from itertools import product, combinations
from math import comb
from pathlib import Path

ROOT = Path(__file__).resolve().parent
C = ROOT / "certificates"
SCOPE = {2: 256, 7: 100, 8: 130, 9: 130}
RECEIPT = "9c3b991b4d19594cf819a6148346afee661a022525baf620864bfb4adbcb13fc"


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
        top = SCOPE[q]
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
                if q != 2 or n >= 129:
                    for side, maximum in enumerate((l, u)):
                        for d in range(1, maximum + 1):
                            dims[d][side] = k
            if q != 2 or n >= 129:
                for d, (lo, hi) in enumerate(dims[1:], 1):
                    check(1 <= lo <= hi <= n, "inversion")
                    if lo < hi:
                        live[q, n, d] = (lo, hi)
    prior = {key: {} for key in live}
    p = ROOT / "prior_art/bounds.csv"
    check(
        digest(p) == "6426db342043e0912914583b851054d0deda3915910f622e9a0c39993e46f7e9",
        "prior digest",
    )
    entries = csv.reader(p.read_text().splitlines())
    check(next(entries) == ["q", "n", "d", "upper", "source"], "prior columns")
    for f, n, d, u, s in entries:
        key = int(f), int(n), int(d)
        check(
            key in prior and s not in prior[key] and int(u) >= live[key][0], "prior row"
        )
        prior[key][s] = int(u)
    check(len(live) == 28085 and all(prior.values()), "incomplete grids")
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


def ranks(q, n, k):
    # Enumerate hull dimensions. The binary even Gram matrix is alternating.
    for h in range(min(k, n - k) + 1):
        s = k - h
        if q == 2 and s % 2 == 0:
            yield h, 1
            if h:
                yield h, 0
            if s:
                yield h, -1


def phase(q, n, side, j, i=0):
    if side == "A":
        return (1, 0, -1, 0)[j % 4]
    x = (2 * j - 2 * (i % 2) - n) % 8
    return (1, 1, 0, -1, -1, -1, 0, 1)[x]


def amplitude(q, h, r):
    return 2**h // 2 ** (r // 2)


def shift_cost(q, n, d, h, r, sgn, i, eps):
    A = amplitude(q, h, r)
    if q == 2:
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
        q == 2 and extend == 0,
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
        best = None
        for h, p, t, L, z in work:
            r = h - hull
            s = sign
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


def pencil(q, n, k, d, w, removed, off, coeff, dual=0):
    check(coeff and k >= 2, "empty split")
    K = polynomials(q, w)
    J = polynomials(q, n - w)

    def potential(x, y):
        return sum(c * K[i][x] * J[j][y] for i, j, c in coeff)

    for i, j, c in coeff:
        integer(i, j, c)
        check(
            0 <= i <= w and 0 <= j <= n - w and (0 < i + j < dual if dual else c > 0),
            "bad split coefficient",
        )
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
        q in SCOPE and 1 <= k < n <= 257 and 1 <= d <= n and t not in known,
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
        check(z == ["parity"], "parity required")
        need(n + 1, k, d + 1)
    elif ty == "raise":
        integer(*args)
        check(args == [d], "wrong minimum")
        excise(n, k, d, args)
        need(n, k, d + (2 if q == 2 else 1))
    elif ty == "cap":
        check(q == 7 and not args and (n, k, d) == (51, 47, 4), "cap parameters")
        label = "Cap"
    elif ty == "plane":
        check(q == 9 and not args, "plane")
        plane9(n, k, d)
        label = "Plane"
    elif ty == "baer":
        check(q == 9 and not args and (n, k, d) == (20, 3, 17), "Baer parameters")
        check(baer()[-1] == 0, "affine completion")
        label = "Baer"
    elif ty == "residues":
        residue_check(q, n, k, d, *args)
        label = "Line residues"
    elif ty == "dualsplit":
        check(q != 2 and len(args) == 1 and n - k >= 2, "dual split")
        h = n - k
        allowed = [
            w
            for w in range(1, n + 1)
            if w * (q**h - 1) <= n * (q - 1) * q ** (h - 1)
            and sum(comb(n - w, i) * (q - 1) ** i for i in range((d - 1) // 2 + 1))
            <= q ** (h - 1)
        ]
        check([w for w, co in args[0]] == allowed, "dual split coverage")
        for w, co in args[0]:
            integer(w)
            check(pencil(q, n, h, w, w, [], [], co, d) < 0, "dual split gap")
        label = "Dual split"
    else:
        check(ty in ("lp", "rank", "split"), "unknown proof rule")
        ex = args[0]
        excise(n, k, d, ex)
        if ty == "lp":
            optimal(q, n, k, d, *args)
            label = "Residual" if ex else "LP"
        elif ty == "rank":
            gap = rank_proof(q, n, k, d, *args)
            label = "Shift" if any(r[4] for r in args[1]) else "Residue"
            if t == (179, 164, 6):
                print("Binary 179 minimum rank gap", gap)
        else:
            ex, off, co = args
            excise(*residual(n, k, d, d), off)
            check(pencil(q, n, k, d, d, ex, off, co) < 0, "split separation")
            label = "Split"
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
            if z[0] == "rank" and any(r[4] for r in z[2]):
                samples["shift"] = (t, z)
            if z[0] == "lp" and not z[1]:
                samples["plain"] = (t, z)
            if rec[1]:
                samples["dependency"] = (t, z)
    return db, samples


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


def plane9(n, k, d):
    check((n, k, d) in {(29, 3, 25), (57, 3, 50), (67, 3, 59)}, "plane parameters")
    r = n - d
    check(n + 18 > 10 * r, "column multiplicity")
    if r == 4:
        # No singleton, at most 14 bisecants, hence at least 12 empty lines.
        moment = n * (n - 1) - 6 * 10 * n + 12 * 91
        empty = (moment - 2 * (n // 2) + 11) // 12
        check(10 * r - n < 3 * r and comb(empty, 2) > 91 - n, "empty line pairs")
        return
    # A full complement line would leave a (9-r)-fold affine blocker.
    b = 91 - n
    check(b - 10 < 9 * (10 - r) - (9 - r) and 10 * r - n - 9 == 4, "affine bound")
    # t_i counts lines of deficit i = r - |S intersect L|.
    M = 91 * r - 10 * n
    W = 3 * M - (r * (r - 1) * 91 - 20 * n * (r - 1) + n * (n - 1))
    for a in range(W // 3 + 1):
        for c in range(W // 3 - a + 1):
            y, rem = divmod(W - 3 * (a + c), 4)
            u, rem2 = divmod(M - a - 2 * y - 3 * c, 4)
            f = 91 - a - y - c - u
            if rem or rem2 or min(u, f) < 0:
                continue
            # f,a,y,c,u = t_0,...,t_4
            if (10 - r) * f > 6 * b:
                continue
            if y == 0 and c <= 1 and (11 - r) * a < b:
                continue
            if (r - 1) * a + (r - 2) * y + (r - 3) * c < 2 * (n - (r - 4) * u):
                continue
            for h in range(b + 1):
                x2 = comb(u, 2) - 3 * h
                x1 = (14 - r) * u - 3 * h - 2 * x2
                x0 = b - h - x2 - x1
                if min(x0, x1, x2) < 0:
                    continue
                check((13 - r) * c > 4 * x0 + 3 * x1 + x2, "feasible plane spectrum")


def add(a, b):
    return (a % 3 + b % 3) % 3 + 3 * ((a // 3 + b // 3) % 3)


def mul(a, b):
    return (a % 3 * (b % 3) - a // 3 * (b // 3)) % 3 + 3 * (
        (a % 3 * (b // 3) + b % 3 * (a // 3)) % 3
    )


def baer(limit=3):
    a = range(9)
    dirs = (1, 3, 4, 5)
    coset = [[min(add(x, mul(j, b)) for j in range(3)) for x in a] for b in dirs]
    cells = [
        [
            (
                tuple(i * 9 + add(y, mul(mul(2, i), x)) for i in a)
                + tuple(81 + 81 * j + c[x] * 9 + c[y] for j, c in enumerate(coset))
            )
            for y in a
        ]
        for x in a
    ]
    caps = [2] * 18 + [3] * 63 + [limit] * 324
    line = [0] * len(caps)
    counts = [0] * 10

    def visit(x):
        counts[x] += 1
        if x == 9:
            raise SystemExit("Baer solution")
        possible = [y for y in a if all(line[j] < caps[j] for j in cells[x][y])]
        for y, z in ([(0, 1)] if x == 0 else combinations(possible, 2)):
            m = cells[x][y] + cells[x][z]
            for j in m:
                line[j] += 1
            if all(line[j] <= caps[j] for j in m[9:13]):
                rem = 8 - x
                if x < 5 or all(
                    sum((3 - line[i + j]) % 3 for j in a) <= 2 * rem
                    and all(line[i + j] != 1 or rem > 1 for j in a)
                    for i in range(18, 81, 9)
                ):
                    visit(x + 1)
            for j in m:
                line[j] -= 1

    visit(0)
    return counts


def residue_check(q, n, k, d, side, rays):
    check(q in (7, 8, 9) and side in ("A", "B"), "residue side")
    h = k if side == "A" else n - k
    check(h >= 2, "no line")
    S = set(range(q))
    p = {7: 7, 8: 2, 9: 3}[q]
    M = q**h
    K = polynomials(q, n)
    for prices, w, L, b, c in rays:
        integer(*prices, b, c)
        check(
            S and len(prices) == q and (not c or q != 7) and 0 <= b < p and c >= 0,
            "line data",
        )
        v = sparse(w, n)
        check(
            all(t >= 0 or (side == "B" and i < d) for i, t in v.items()),
            "line multipliers",
        )
        correction = 0
        for i, l, t in L:
            integer(i, l, t)
            check(
                side == "B" and 1 <= i <= n and 1 <= l <= n and t > 0,
                "fiber multiplier",
            )
            bound = 1
            for a in range(1, i + 1):
                if 2 * a < d:
                    continue
                length = n - i + a
                bound = bound * length * (q - 1) // a
                gap = d - 2 * a + Fraction(q * a * a, (q - 1) * length)
                if gap > 0:
                    bound = min(bound, d // gap)
            correction += M * bound * K[l][0] * t

        def score(x):
            return dot(K, v, x) - sum(K[i][x] * K[l][x] * t for i, l, t in L)

        vals = [
            score(j) + prices[j % q] + c * (j % p == b)
            for j in range(d if side == "A" else 1, n + 1)
            if j % q in S
        ]
        if not vals:
            S = set()
            continue
        ceiling = score(0) + correction + (M - 1) * max(vals)
        # Minimum total price for each attainable residue using exactly q slots.
        costs = {0: 0}
        for _ in range(q):
            costs = {
                t: min(
                    prices[i] + costs[(t - i) % q] for i in S if (t - i) % q in costs
                )
                for t in range(q)
                if any((t - i) % q in costs for i in S)
            }
        S = {
            r
            for r in S
            if -r % q in costs
            and (q - 1) * prices[r]
            + (M // q - 1) * costs[-r % q]
            + (r % p == b) * c * (q ** max(0, h - p + 1) - int(b == 0))
            <= ceiling
        }
    check(not S, "uncovered residue")


def field_tables(q):
    def multiply(x, y):
        if q == 9:
            return mul(x, y)
        if q != 8:
            return x * y % q
        t = (
            (x if y & 1 else 0)
            ^ ((x << 1) if y & 2 else 0)
            ^ ((x << 2) if y & 4 else 0)
        )
        if t & 16:
            t ^= 22
        if t & 8:
            t ^= 11
        return t

    def plus(x, y):
        if q == 9:
            return add(x, y)
        return x ^ y if q in (2, 8) else (x + y) % q

    F = range(q)
    A = [[plus(x, y) for y in F] for x in F]
    T = [[multiply(x, y) for y in F] for x in F]
    neg = [row.index(0) for row in A]
    return A, T, neg


def high_rate(q, H, d, A, T):
    # Pack prime-field components in bytes. The sum of two digits fits in a byte.
    n = len(H[0])
    p, m = {2: (2, 1), 7: (7, 1), 8: (2, 3), 9: (3, 2)}[q]
    width = m * len(H)
    lut = bytes(x % p for x in range(256))

    def pack(v):
        return int.from_bytes(
            bytes(x // (p**j) % p for x in v for j in range(m)), "little"
        )

    def plus(x, y):
        return (
            x ^ y
            if p == 2
            else int.from_bytes(
                (x + y).to_bytes(width, "little").translate(lut), "little"
            )
        )

    C = [[pack(T[a][x] for x in col) for a in range(1, q)] for col in zip(*H)]
    # All nonzero scalings of singles and pairs. A repeated syndrome
    # between distinct errors means a dependency on their union.
    check(4 <= d <= 6, "unsupported high-rate threshold")
    singles = {v for row in C for v in row}
    check(0 not in singles and len(singles) == n * (q - 1), "one or two columns")
    pairs = set()
    for i, j in combinations(range(n), 2):
        for x in C[i]:
            for y in C[j]:
                t = plus(x, y)
                check(t not in singles and t, "three columns")
                pairs.add(t)
    distinct = len(pairs) == comb(n, 2) * (q - 1) ** 2
    if d == 4:
        check(not distinct, "witness distance")
        return
    check(distinct, "four columns")
    triple = set()
    found = False
    for i, j, l in combinations(range(n), 3):
        for y in C[j]:
            t = plus(C[i][0], y)
            for z in C[l]:
                v = plus(t, z)
                if v in pairs:
                    check(d == 5, "five columns")
                    return
                if d == 6 and not found:
                    if v in triple:
                        found = True
                    else:
                        triple.add(v)
    check(found and d == 6, "witness distance")


def witness(q, n, k, d, strings):
    integer(q, n, k, d)
    check(
        q in SCOPE and 1 <= k < n <= SCOPE[q] and 1 <= d <= n and len(strings) == k,
        "witness shape",
    )
    check(
        all(
            type(s) is str and len(s) == n and set(s) <= set("012345678"[:q])
            for s in strings
        ),
        "witness symbol",
    )
    R = [list(map(int, s)) for s in strings]
    A, T, neg = field_tables(q)
    piv = []
    for j in range(n):
        r = len(piv)
        i = next((u for u in range(r, k) if R[u][j]), None)
        if i is None:
            continue
        R[r], R[i] = R[i], R[r]
        inv = T[R[r][j]].index(1)
        R[r] = [T[inv][x] for x in R[r]]
        for i in range(k):
            if i != r and R[i][j]:
                a = neg[R[i][j]]
                R[i] = [A[v][T[a][u]] for u, v in zip(R[r], R[i])]
        piv.append(j)
    check(
        len(piv) == k
        and all(R[i][p] == int(i == j) for j, p in enumerate(piv) for i in range(k)),
        "generator rank",
    )
    if k > n - k:
        H = []
        for j in range(n):
            if j in piv:
                continue
            z = [0] * n
            z[j] = 1
            for i, b in enumerate(piv):
                z[b] = neg[R[i][j]]
            H.append(z)
        high_rate(q, H, d, A, T)
        return "columns"
    check(q**k <= 1000000, "unexpected dimension")
    weights = Counter()

    def visit(i, v):
        if i == k:
            weights[n - v.count(0)] += 1
            return
        for a in range(q):
            visit(i + 1, [A[x][T[a][y]] for x, y in zip(v, R[i])])

    visit(0, [0] * n)
    check(
        weights[0] == 1
        and sum(weights.values()) == q**k
        and weights[d]
        and not any(0 < i < d for i in weights),
        "witness distance",
    )
    return weights[d]


def mutations(db, samples, raw, live, prior, rows):
    passed = []

    def reject(title, reason, fun):
        try:
            fun()
        except SystemExit as exc:
            check(
                str(exc).startswith(reason),
                "unexpected rejection of " + title + " " + str(exc),
            )
            passed.append(title)
        else:
            raise SystemExit("accepted mutation " + title)

    t, z = samples[7]["plain"]
    j = next(i for i, c in z[2][4].items() if c > 0)
    bad = deepcopy(z)
    bad[2][4][j] *= -1
    reject("negative dual", "dual sign", lambda: node(7, t, bad, {}))
    bad = deepcopy(z)
    bad[2][4][j] += 1
    reject("coefficient unit", "dual value", lambda: node(7, t, bad, {}))
    bad = deepcopy(z)
    bad[2][3] += 1
    reject("primal denominator", "duality", lambda: node(7, t, bad, {}))
    reject("wrong field", "dual value", lambda: node(8, t, z, {}))
    reject("duplicate node", "field, parameters", lambda: node(7, t, z, db[7]))
    dep = next(q for q in SCOPE if "dependency" in samples[q])
    t, z = samples[dep]["dependency"]
    reject("forward edge", "unproved or forward", lambda: node(dep, t, z, {}))
    graph = {t: (None, [t])}
    reject("cycle", "cyclic or missing", lambda: reach(graph, [t]))
    reject("orphan", "unused proof", lambda: reach(graph, []))
    reject(
        "residual boundary",
        "strict residual",
        lambda: node(7, (55, 5, 30), ["lp", [35], []], {}),
    )
    reject(
        "invented zero",
        "unproved or forward",
        lambda: node(7, (55, 5, 30), ["lp", [31], []], {}),
    )
    t, z = samples[2]["shift"]
    for title, col, value in [
        ("shift sign", 1, 0),
        ("shift order", 0, t[2]),
        ("shift price", 2, -1),
    ]:
        bad = deepcopy(z)
        next(row[4] for row in bad[2] if row[4])[0][col] = value
        reject(title, "bad shift multiplier", lambda: node(2, t, bad, {}))
    bad = deepcopy(z)
    bad[2].clear()
    reject("missing ranks", "uncovered rank", lambda: node(2, t, bad, {}))
    reject(
        "split sign",
        "bad split coefficient",
        lambda: node(7, (66, 5, 54), ["split", [], [], [[1, 0, -1]]], {}),
    )
    reject(
        "split gap",
        "split separation",
        lambda: node(7, (66, 5, 54), ["split", [], [], [[0, 1, 1]]], {}),
    )
    t, z = deepcopy(samples[9]["dualsplit"])
    z[1].pop()
    reject("dual minima", "dual split coverage", lambda: node(9, t, z, {}))
    reject(
        "residue set",
        "uncovered residue",
        lambda: node(7, (66, 5, 54), ["residues", "A", []], {}),
    )
    bad = deepcopy(next(r for r in raw if r[0] == 7 and r[2] == 4))
    bad[3] += 1
    reject("minimum", "witness distance", lambda: witness(*bad))
    bad[4][0] = bad[4][1]
    reject("rank", "generator rank", lambda: witness(*bad))
    bad = deepcopy(next(r for r in raw if r[:2] == [2, 178]))
    bad[4][0] = "1" + "0" * 177
    reject("parity columns", "one or two columns", lambda: witness(*bad))
    bad = next(r.copy() for r in rows if r[10] == "extend")
    bad[10] = "direct"
    reject("parity loss", "puncturing distance", lambda: claim(bad, live, prior, db[2]))
    bad = next(r.copy() for r in rows if int(r[5]) > int(r[3]) and r[7] == "N1")
    bad[5] = str(int(bad[5]) - 1)
    reject(
        "stronger conclusion",
        "shortening dimension",
        lambda: claim(bad, live, prior, db[int(bad[0])]),
    )
    bad = rows[0].copy()
    bad[7] = "N0" if bad[7] == "N1" else "N1"
    reject(
        "false priority",
        "prior comparison",
        lambda: claim(bad, live, prior, db[int(bad[0])]),
    )
    reject("decimal", "non-integral JSON", lambda: parse("[1.0]"))
    reject("duplicate key", "duplicate JSON key", lambda: parse('{"1":1,"1":0}'))
    reject("boolean", "not an integer", lambda: integer(parse("true")))
    check(len(passed) == 27, "missing mutation")
    print("Rejected", len(passed), ", ".join(passed))


def compact():
    short = [
        ["B", 2579, -104, {"2": 63, "4": 1}, [], 84726424],
        [
            "B",
            7424,
            -22,
            {"2": 160, "4": 3},
            [[1, 1, 6], [2, 1, 15], [3, -1, 1]],
            254653848,
        ],
    ]
    check(rank_proof(2, 179, 164, 6, [], short, 0) == 4760, "compact binary rays")
    # A formal split enumerator at [21,3,18]_9. Checks feasibility of
    # the minimum-word relaxation only. It does not give a linear code.
    f = {(0, 0): 1, (18, 0): 8}
    for t, count, inside in [(2, 24, [16] * 9), (3, 56, [15] * 6 + [18] * 3)]:
        check(
            sum(inside) == 8 * 18 and len(inside) == 9 and min(inside) + t >= 18,
            "formal pencil",
        )
        for x in inside:
            f[x, t] = f.get((x, t), 0) + count
    check(sum(f.values()) == 729, "formal mass")
    for i, r in enumerate(polynomials(9, 18)):
        for j, v in enumerate(polynomials(9, 3)):
            value, rem = divmod(sum(a * r[x] * v[y] for (x, y), a in f.items()), 729)
            check(
                rem == 0 and value >= 0 and (value % 8 == 0 if i + j else value == 1),
                "formal split signs",
            )
    print("PASS compact binary rays and 76 formal split coefficients")


def main():
    compact()
    live, prior = baseline()
    db = {}
    samples = {}
    for q in SCOPE:
        db[q], samples[q] = load_dag(q)
        print(
            "PASS GF",
            q,
            "open",
            sum(k[0] == q for k in live),
            "nodes",
            len(db[q]),
            flush=True,
        )
    rows = list(csv.reader((C / "claims.csv").read_text().splitlines()))
    check(
        rows.pop(0)
        == "q,n,d,lower,upper,proved,prior,tag,matches,method,action,root_n,root_k,root_d".split(
            ","
        ),
        "claim columns",
    )
    used = {q: set() for q in SCOPE}
    seen = {}
    stats = Counter()
    exact = {}
    steps = 0
    for row in rows:
        q = int(row[0])
        check(q in SCOPE, "wrong field")
        key, t, equality = claim(row, live, prior, db[q])
        check(key not in seen, "duplicate claim")
        used[q].add(t)
        seen[key] = int(row[5])
        steps += int(row[4]) - int(row[5])
        stats[q, row[7]] += 1
        if equality:
            exact[key] = int(row[5])
    for q in SCOPE:
        reach(db[q], used[q])
    check(
        digest(C / "coverage.csv")
        == "118af60e80037c83dfce4ca0fc50bda18e274e51f8ea678e6fcb1528666b1854",
        "sweep digest",
    )
    audit = list(csv.reader((C / "coverage.csv").read_text().splitlines()))
    check(
        audit.pop(0) == ["q", "n", "d", "lower", "upper", "lp_floor"],
        "coverage columns",
    )
    survey = set()
    for r in audit:
        q, n, d, l, u, v = map(int, r)
        key = q, n, d
        check(
            key not in survey
            and live.get(key) == (l, u)
            and l <= seen.get(key, u) <= v,
            "coverage comparison",
        )
        survey.add(key)
    check(survey == set(live), "incomplete coverage")
    extra = set()
    for l in (C / "residues.jsonl").read_text().splitlines():
        q, n, k, d, z = parse(l)
        check(
            z[0] == "residues"
            and (q, n, k, d) not in extra
            and seen.get((q, n, d), n) < k,
            "alternate parameters",
        )
        node(q, (n, k, d), z, {})
        extra.add((q, n, k, d))
    check(len(extra) == 9, "alternative proof count")
    print("PASS line residue alternatives", len(extra))
    raw = parse((ROOT / "witnesses/core.json").read_bytes())
    complete = set()
    for q, n, k, d, G in raw:
        key = q, n, d
        check(exact.get(key) == k and key not in complete, "witness targets")
        count = witness(q, n, k, d, G)
        complete.add(key)
        print("Witness", q, n, k, d, count)
    check(complete == set(exact), "missing witness")
    check(
        stats
        == {
            (2, "N0"): 2129,
            (2, "N1"): 3233,
            (7, "N0"): 484,
            (7, "N1"): 8,
            (8, "N0"): 2414,
            (8, "N1"): 16,
            (9, "N0"): 2349,
            (9, "N1"): 4,
        }
        and len(exact) == 97,
        "claim count",
    )
    mutations(db, samples, raw, live, prior, rows)
    print(
        "PASS",
        len(seen),
        "strict reductions",
        steps,
        "dimension steps",
        sorted(stats.items()),
        len(exact),
        "equalities",
    )


if __name__ == "__main__":
    main()
