#!/usr/bin/env python3
"""Independent offline proof checker for exact binary stabilizer code bounds. Uses no search modules or solver."""

import csv, gzip, hashlib, json, re
from collections import Counter
from copy import deepcopy
from functools import lru_cache
from itertools import combinations, product
from math import comb
from pathlib import Path

ROOT = Path(__file__).resolve().parent
CSV = "d944959be0026217e5164c8b1a7c266669d4e988d72c3147c042e0ea9ee9d0b2"
RAW = "26245491ba119789eb338424ade4e6b5a74dd46e12df7cec47dd79845de4b0b6"
counts = Counter()


def need(x, msg):
    if not x:
        raise ValueError(msg)


def ints(*a):
    need(all(type(i) is int for i in a), "integer expected")


def unique(kv):
    x = dict(kv)
    need(len(x) == len(kv), "duplicate JSON key")
    return x


def fail(x):
    raise ValueError("forbidden numeric literal " + x)


def parse(text):
    return json.loads(
        text, parse_float=fail, parse_constant=fail, object_pairs_hook=unique
    )


def read(path):
    p = ROOT / path
    return parse(
        gzip.decompress(p.read_bytes()) if p.suffix == ".gz" else p.read_bytes()
    )


def rows(path):
    return list(csv.reader((ROOT / path).read_text().splitlines()))[1:]


def table():
    f = ROOT / "data/grassl.csv"
    r = read("data/receipt.json")
    need(
        hashlib.sha256(f.read_bytes()).hexdigest() == CSV == r["csv_sha256"],
        "Grassl CSV",
    )
    need(
        r["raw_sha256"] == RAW
        and r["raw_bytes"] == 5547032
        and r["utc"] == "2026-12-29T18:26:45Z"
        and r["cells"] == 33152
        and r["url"]
        == "https://www.codetables.de/QECC/Tables_color.php?q=4&n0=1&n1=256&k0=0&k1=256",
        "receipt",
    )
    d = {}
    for line in rows("data/grassl.csv"):
        n, k, l, h = map(int, line)
        need(0 <= k <= n <= 256 and 1 <= l <= h <= n and (n, k) not in d, "cell")
        d[n, k] = l, h
    need(len(d) == 33152, "coverage")
    return d


@lru_cache(6)
def polynomials(n):
    # Column i+1 times (1+3z) equals column i times (1-z).
    columns = [[comb(n, j) * 3**j for j in range(n + 1)]]
    for i in range(n):
        old = columns[i]
        new = [1]
        for j in range(1, n + 1):
            new.append(old[j] - old[j - 1] - 3 * new[-1])
        columns.append(new)
    return list(zip(*columns))


def pauli(s, n):
    need(type(s) is str and len(s) == n and set(s) <= set("IXYZ"), "Pauli row")
    return sum("IXZY".index(v) << (2 * j) for j, v in enumerate(s))


def wt(x, mask):
    return ((x | (x >> 1)) & mask).bit_count()


def basis_check(obj):
    need(
        set(obj) == {"n", "k", "d", "pure", "rows", "name", "logical"}, "witness schema"
    )
    n, k, d = (obj[x] for x in ["n", "k", "d"])
    ints(n, k, d)
    need(1 <= k < n <= 256 and 2 <= d <= n and type(obj["pure"]) is bool, "parameters")
    need(type(obj["rows"]) is list and len(obj["rows"]) == n - k, "generator count")
    H = [pauli(s, n) for s in obj["rows"]]
    mask = ((1 << (2 * n)) - 1) // 3
    dual = [((u & mask) << 1) | ((u >> 1) & mask) for u in H]

    def syn(x):
        return sum(((x & v).bit_count() & 1) << j for j, v in enumerate(dual))

    need(not any(map(syn, H)), "noncommuting rows")
    B = {}

    def reduce(x):
        for pivot in sorted(B):
            if x & pivot:
                x ^= B[pivot]
        return x

    for row in H:
        x = reduce(row)
        need(x != 0, "rank")
        B[x & -x] = x
    p = pauli(obj["logical"], n)
    need(wt(p, mask) == d and syn(p) == 0 and reduce(p) != 0, "logical witness")
    return H, mask, syn, reduce


def exact_code(obj):
    H, mask, syn, reduce = basis_check(obj)
    n, d = obj["n"], obj["d"]
    pure = obj["pure"]

    # One syndrome per short word in the pure case. Otherwise tag with
    # its coset modulo H. Include all smaller sizes, including zero.
    def atom(x):
        return syn(x) if pure else (syn(x), reduce(x))

    sites = [tuple(atom(u << (2 * i)) for u in (1, 2, 3)) for i in range(n)]
    m = (d - 1) // 2
    need(1 <= m <= 3 and d <= 7, "unsupported witness size")
    seen = {0} if pure else {0: 0}
    collision = False
    for w in range(1, d - m):
        record = w <= m
        for group in combinations(sites, w):
            for letters in product(*group):
                if pure:
                    s = letters[0]
                    if w >= 2:
                        s ^= letters[1]
                    if w == 3:
                        s ^= letters[2]
                    if s in seen:
                        raise ValueError("short normalizer")
                    if record:
                        seen.add(s)
                else:
                    s = t = 0
                    for a, b in letters:
                        s ^= a
                        t ^= b
                    if s in seen:
                        need(seen[s] == t, "short logical")
                        collision = True
                    elif record:
                        seen[s] = t
    need(pure != collision, "purity label")
    return H, mask, syn, reduce


def span(basis):
    out = [0]
    for g in basis:
        out += [g ^ u for u in out]
    return out


def supports(n, r, d):
    """Necessary pure weights by syndrome halves of all ball anticodes."""
    valid = set(range(d, n + 1))
    for f in range(d):
        N = n - f
        T = polynomials(N)[: (d + 1 - f) // 2]
        size = sum(v[0] for v in T)
        for w in range(d, N + 1):
            if ((size + abs(sum(v[w] for v in T))) << (2 * f)) > 1 << r:
                valid.discard(w)
    return valid


def modes(d):
    return [-1] + list(range(1, (d + 1) // 2))


def base_poly(n, r, d, typ, h, y, imp=False, caps=None):
    """Build the global part in the basis of absolute frequencies A."""
    M = 1 << r
    need(type(y) is dict and y, "empty dual")
    out = [0] * (n + 1)
    for key, c in y.items():
        ints(c)
        need(c != 0, "zero coefficient")
        if re.fullmatch("[bs][0-9]+", key):
            j = int(key[1:])
            need(0 <= j <= n and str(j) == key[1:], "degree")
            row = polynomials(n)[j]
            if key[0] == "b":
                need(j < d or c > 0, "logical sign")
                out[j] -= M * c
                for a, z in enumerate(row):
                    out[a] += z * c
            else:
                fixed = typ == "M" and (
                    j == 0 or (h is not None and j < ((d + 1) // 2 if h < 0 else d - h))
                )
                need(fixed or c > 0, "shadow sign")
                if fixed and j == h:
                    out[0] -= M * c
                for a, z in enumerate(row):
                    out[a] += z * (c if not a % 2 else -c)
        elif key == "imp":
            need(imp and c > 0, "degeneracy sign")
            out[0] -= c
            for i in range(1, d):
                out[i] += c
        elif key == "pack":
            need(typ == "M" and h == -1 and d % 2 == 0 and c > 0, "shadow packing")
            out[0] += c * M * (n // (d // 2))
            for a, z in enumerate(polynomials(n)[d // 2]):
                out[a] -= c * z * (-1) ** a
        elif re.fullmatch(r"p[0-9]+,[0-9]+", key):
            j, m = map(int, key[1:].split(","))
            need(caps is not None and c > 0 and 2 * n < 3 * j <= 3 * n, "Plotkin usage")
            out[0] += c * (3 * j - 2 * n) * m * m
            out[n] += c * (3 * j - 2 * (3 * j - 2 * n) * m)
            for i in range(1, j):
                need(i in caps, "missing pair cap")
                out[i] += 3 * c * (j - i) * caps[i]
        else:
            raise ValueError("unknown linear row " + key)
    return out


def negative(v, X, M, i=0):
    total = v[0] + (v[i] if i else 0)
    need(
        X and total + (M - 1 - int(i != 0)) * max(v[j] for j in X) < 0,
        "failed dual inequality",
    )


def moment(n, w, a, b, c, x, z, t):
    # One oriented word in a translation pair. Symmetrize at the caller.
    return ((comb(x, a) * comb(z, b) * comb(t, c)) << (2 * (a + b + c))) - comb(
        w, b
    ) * comb(w - b, a) * comb(n - w, c) * 3**c


def check_local(n, r, d, typ, h, X, caps, w, bound, y):
    ints(w, bound)
    need(w in X and bound >= 0 and bound % 2 == 0, "local assumptions")
    need(type(y) is dict and y, "local vector")
    y = y.copy()
    pc = y.pop("pair", 0)
    ints(pc)
    need(pc >= 0 and (not pc or bound), "ordered pair sign")
    terms = []
    for key in list(y):
        if re.fullmatch(r"m[0-9]+,[0-9]+,[0-9]+", key):
            a, b, c = map(int, key[1:].split(","))
            u = y.pop(key)
            ints(u)
            need(a + b + c < d and a + b <= w and c <= n - w, "moment exceeds strength")
            terms.append((a, b, c, u))
    v = base_poly(n, r, d, typ, h, y, caps=caps) if y else [0] * (n + 1)

    def value(x, z, t):
        s = v[w - x + t] + v[w - z + t]
        for a, b, c, u in terms:
            s += u * (moment(n, w, a, b, c, x, z, t) + moment(n, w, a, b, c, z, x, t))
        if x == z == 0 and t == n - w:
            s += 2 * pc
        return s

    baseline = value(w, 0, 0) - pc * bound
    other = (1 << (r - 1)) - 1
    # Iterate by the counts of zeros and equal letters. The discovery code
    # instead iterates by the two weights and solves for these counts.
    for x in range(w // 2 + 1):
        for z in range(x + (w % 2), w - x + 1, 2):
            for t in range(n - w + 1):
                if w - x + t in X and w - z + t in X:
                    need(
                        baseline + other * value(x, z, t) < 0, "failed local inequality"
                    )
    counts["local"] += 1


def branch(n, r, d, typ, path, h=None):
    X = supports(n, r, d)
    if typ == "E":
        X = {i for i in X if i % 2 == 0}
    caps = {i: 0 for i in range(1, n + 1) if i not in X}
    need(type(path) is list and len(path) > 0, "missing parity branch")
    for idx, op in enumerate(path):
        last = idx + 1 == len(path)
        need(type(op) is list and op, "step")
        if op[0] == "local":
            _, w, bound, y = op
            check_local(n, r, d, typ, h, X, caps, w, bound, y)
            if bound:
                caps[w] = bound - 2
            else:
                X.remove(w)
                caps[w] = 0
        elif op[0] == "zero":
            _, w, y = op
            ints(w)
            need(w in X, "zero hypothesis")
            negative(base_poly(n, r, d, typ, h, y), X, 1 << r, w)
            X.remove(w)
            caps[w] = 0
        elif op[0] == "end":
            _, y = op
            need(last, "dead step")
            negative(base_poly(n, r, d, typ, h, y), X, 1 << r)
            return
        elif op[0] == "empty":
            need(last and len(op) == 1 and not X, "nonempty support")
            return
        elif op[0] == "child":
            _, a, y = op
            ints(a)
            need(last and typ == "E" and 0 < a < d - 1 and 2 * a < r, "pure shortening")
            Y = {i for i in supports(n - a, r - 2 * a, d - a) if i % 2 == 0}
            negative(
                base_poly(n - a, r - 2 * a, d - a, "E", None, y), Y, 1 << (r - 2 * a)
            )
            return
        elif op[0] == "split":
            _, sub = op
            need(
                last
                and typ == "M"
                and h is None
                and type(sub) is list
                and len(sub) == len(modes(d)),
                "shadow coverage",
            )
            for j, p in zip(modes(d), sub):
                branch(n, r, d, typ, p, j)
            counts["split"] += 1
            return
        else:
            raise ValueError("unknown branch rule")
    raise ValueError("unterminated branch")


def frontier(obj):
    n, r, d, g, even, mixed = obj
    ints(n, r, d)
    need(1 < r < n <= 256 and 3 <= d <= n, "exclusion parameters")
    negative(base_poly(n, r, d, "G", None, g, imp=True), range(1, n + 1), 1 << r)
    branch(n, r, d, "E", even)
    branch(n, r, d, "M", mixed)
    return n, n - r, d - 1


def rains(obj):
    need(set(obj) == {"n", "k", "d", "C", "Y", "L"}, "archive schema")
    n, k, d, c, y, cap = (obj[i] for i in ["n", "k", "d", "C", "Y", "L"])
    ints(n, k, d, cap, *c, *y)
    need(
        0 < k < n <= 256 and len(c) == d <= n and 0 < len(y) <= n + 1,
        "archive dimensions",
    )
    need(min(c + y) >= 0 and c[0] > 0 and max(c + y) <= cap, "archive signs")
    K = polynomials(n)
    for i in range(n + 1):
        v = sum(a * K[j][i] for j, a in enumerate(c)) - (-1) ** i * sum(
            a * K[j][i] for j, a in enumerate(y)
        )
        need(v > ((c[i] << (n - k)) if i < d else 0), "Rains residual")
    return n, k, d - 1


def gap(row):
    n, r, d, a, e, m = row
    ints(n, r, d, *a.values())
    need(0 < r < n <= 256 and 1 < d < n, "gap inputs")
    A = [a.get(str(j), 0) for j in range(n + 1)]
    M = 1 << r
    need(
        len(a) == sum(i > 0 for i in A)
        and A[0] > 0
        and not any(A[1:d])
        and sum(A) == M * A[0],
        "gap primal support",
    )
    for j, p in enumerate(polynomials(n)):
        b = sum(x * y for x, y in zip(A, p)) - M * A[j]
        s = sum(x * y * (-1) ** i for i, (x, y) in enumerate(zip(A, p)))
        need(b >= 0 and s >= 0 and (b == 0 or j >= d), "gap primal row")
        if j == 0:
            need(0 < s < M * A[0], "fractional S0")
    negative(base_poly(n, r, d, "E", None, e), range(2, n + 1, 2), M)
    negative(base_poly(n, r, d, "M", None, m), range(1, n + 1), M)
    return n, n - r, d - 1


def state(n, d):
    ints(n, d)
    need(1 < d <= n <= 256, "state domain")
    total = 0
    for i in range(n + 1):
        v = 1
        for j in range(d - 1):
            v *= n - i - 2 * j
        need((n - i) % 2 or v >= 0, "state support")
        total += comb(n, i) * 3**i * v
    need(total < 0, "state polynomial expectation")
    return n, 0, d - 1


def fixture(obj):
    n, k, d = obj["n"], obj["k"], obj["d"]
    H, mask, syn, reduce = exact_code(obj)
    r = n - k
    C = set(span(H))
    parity = sum((wt(g, mask) % 2) << i for i, g in enumerate(H))
    # Find a syndrome section and a basis of the kernel by column operations.
    section = {}
    null = []

    def lift(x):
        out = 0
        while x and (i := x.bit_length()) in section:
            s, g = section[i]
            x ^= s
            out ^= g
        return x, out

    for j in range(2 * n):
        y, v = lift(syn(1 << j))
        v ^= 1 << j
        if y:
            section[y.bit_length()] = y, v
        else:
            null.append(v)
    rem, offset = lift(parity)
    need(not rem and len(null) == n + k and syn(offset) == parity, "shadow coset")
    B = span(null)
    S = [x ^ offset for x in B]

    def dist(words):
        return Counter(wt(v, mask) for v in words)

    a, b, s = map(dist, [C, B, S])
    need(
        a[0] == b[0] == 1
        and sum(a.values()) == 1 << r
        and sum(b.values()) == sum(s.values()) == 1 << (n + k),
        "coset mass",
    )
    need(min(wt(x, mask) for x in B if x not in C) == d, "direct distance")
    need(
        sum(v for i, v in a.items() if i % 2) == (1 << (r - 1) if parity else 0),
        "parity split",
    )
    need(sum((-1) ** (n + i) * v for i, v in s.items()) == 1 << n, "signed shadow mass")
    need(s[0] == int(not parity) and (parity or b == s), "even branch")
    for j, p in enumerate(polynomials(n)):
        need(b[j] >= a[j] and (j >= d or b[j] == a[j]), "normalizer counts")
        need(sum(v * p[i] for i, v in a.items()) == b[j] << r, "MacWilliams")
        need(
            sum((-1) ** i * v * p[i] for i, v in a.items()) == s[j] << r,
            "shadow normalization",
        )
    if obj["name"] == "Five":
        need(s[0] == 1 and s[3] == 30 and s[4] == 15, "shadow counterexample")
    if obj["name"] == "Shor":
        need(a[2] == b[2] == s[2] == 9, "Shor degeneracy")
    if not obj["pure"]:
        need(sum(a[i] for i in range(1, d)) >= 1, "impure cut")
        return
    h = min(s)
    if 2 * h < d:
        need(sum(s[j] for j in range(d - h)) == 1, "unique light shadow")
    if not d % 2:
        need(s[d // 2] <= n // (d // 2), "shadow packing")
    need(set(a) - {0} <= supports(n, r, d), "anticode weight support")
    for j in range(n):
        bits = 3 << (2 * j)
        shortened = {v for v in C if not v & bits}
        need(len(shortened) == 1 << (r - 2), "pure shortening dimension")
        need(all(wt(v & ~bits, mask) >= d - 1 for v in B if v), "pure puncture")
    # Test local identities on a representative of every present weight.
    F = {v for v in C if wt(v, mask) == n}
    L = len(F)
    pairs = Counter()
    for v in C:
        w = wt(v, mask)
        if w:
            t = sum((v ^ x) in F for x in F)
            need(t % 2 == 0, "pair integrality")
            pairs[w] += t
    need(
        sum(pairs.values()) == L * (L - 1)
        and 3 * sum(i * t for i, t in pairs.items()) <= 2 * n * L * L,
        "Plotkin",
    )
    for w in set(a) - {0}:
        u = next(x for x in C if wt(x, mask) == w)
        inside = (u | (u >> 1)) & mask
        outside = mask ^ inside
        hist = Counter()
        for v in C:
            t = wt(v, outside)
            x = w - wt(v, inside)
            z = w - wt(v ^ u, inside)
            need(
                (w - x - z) % 2 == 0 and w - x + t in a and w - z + t in a,
                "translation support",
            )
            hist[x, z, t] += 1
        for i in range(d):
            for j in range(d - i):
                for c in range(d - i - j):
                    if i + j <= w and c <= n - w:
                        need(
                            sum(
                                m * moment(n, w, i, j, c, *s0) for s0, m in hist.items()
                            )
                            == 0,
                            "local moment fixture",
                        )


def short_proof():
    # Independent small-polynomial proof for (39,30).
    K = polynomials(39)
    f = lambda i: (39 - i) * (28 - i) * (29 - i)
    c = [34320, 1488, 624, 48]
    for i in range(40):
        need(
            f(i) >= 0 and sum(K[j][i] * a for j, a in enumerate(c)) == 512 * f(i),
            "purity polynomial",
        )
    need(min(f(i) - c[i] for i in (1, 2, 3)) > c[0] - f(0), "forced purity")
    for a, u, z in [
        ([655, 43, 13, 1], [-60, 12], 665),
        ([1887, 89, 37, 3], [-102, 76, 2], 1995),
    ]:
        for i in range(40):
            v = sum(t * K[j][i] for j, t in enumerate(a)) + (-1) ** i * sum(
                t * K[j][i] for j, t in enumerate(u)
            )
            need(v >= 512 * z * (i == 0), "short shadow separator")
    need(655 < 665 and 1887 + 76 < 1995, "shadow contradiction")


def check_fixtures():
    cases = read("fixtures/codes.json")
    for a in cases:
        fixture(a)
    need(
        {"Five", "Steane", "Shor", "Eight"} <= {a["name"] for a in cases}
        and len(cases) == 10,
        "required fixtures",
    )
    # Stabilizer state test for the distinct k=0 convention, a Bell pair.
    A = [1, 0, 3]
    S = [sum((-1) ** i * r[i] * A[i] for i in range(3)) for r in polynomials(2)]
    need(
        S == [4, 0, 12] and sum(j * x for j, x in enumerate(S)) * 2 == 3 * sum(S),
        "state parity and moment",
    )
    return cases


def dependency(edge, verified):
    n, k, d, i = edge
    ints(n, k, d, i)
    # All referenced nodes must be in the strictly earlier, root-only layer.
    need(0 <= i < len(verified), "forward or circular dependency")
    N, K, D = verified[i]
    need(1 <= K <= k <= n <= N and d == D, "invalid propagation")
    return (n, k), d


def archived(archive):
    roots = [rains(a) for a in archive]
    need(len(set(roots)) == len(roots) == 399, "Rains roots")
    expected = {(int(n), int(k)): int(d) for n, k, d in rows("prior_art/kocupyr.csv")}
    out = {}
    for e in read("certificates/propagation.json"):
        p, d = dependency(e, roots)
        need(p not in out, "duplicate consequence")
        out[p] = (d, "archive-" + str(e[-1]), "N0")
    need(
        {p: x[0] for p, x in out.items()} == expected and len(out) == 1355,
        "published reductions",
    )
    return out, roots


@lru_cache(5000)
def volume(n, t):
    return sum(comb(n, i) * 3**i for i in range(t + 1))


def ball_screen(n, k, d):
    t = (d - 1) // 2
    f = 1 - d % 2
    M = 1 << (n - k)
    pure = (volume(n - f, t) << (2 * f)) > M
    if k == 0:
        # Test each partial product on the self-dual shadow support.
        w = [comb(n, i) * 3**i for i in range(n + 1)]
        for j in range(d - 1):
            for i in range(n + 1):
                w[i] *= n - i - 2 * j
            if sum(w) < 0:
                return 1, 1
        return int(pure), int(pure)
    if volume(n, t) <= M:
        return int(pure), 0
    # Walsh inversion of the ball autocorrelation, independent of the
    # producer's intersection formula.
    K = polynomials(n)
    sq = [sum(p[i] for p in K[: t + 1]) ** 2 for i in range(n + 1)]
    for i in range(2 * t + 1):
        z = sum(sq[j] * K[j][i] for j in range(n + 1))
        need(z >= 0 and z % (1 << (2 * n)) == 0, "autocorrelation")
        if (sq[i] << (2 * n)) < M * z:
            return int(pure), 0
    return int(pure), 1


def match(row):
    n, k, d, v = row
    ints(n, k, d)
    need(0 < k < n <= 256 and 1 < d <= n, "general match")
    negative(base_poly(n, n - k, d, "G", None, v), range(1, n + 1), 1 << (n - k))
    return n, k, d - 1


def ledger(T, upper, proofs, construct):
    prior = {}
    for n, k, d, hi, pad, pure, sign, ratio in rows("prior_art/upper_matches.csv"):
        p = int(n), int(k)
        need(p not in prior and int(sign) >= 0, "prior record")
        prior[p] = (int(d), min(int(hi), int(pad), int(pure)), int(sign))
    need(len(prior) == len(proofs), "prior coverage")
    for j, obj in enumerate(proofs):
        n, k, u = frontier(obj)
        p = n, k
        need(p not in upper and u < T[p][1], "strict or duplicate")
        d, ref, s = prior[p]
        need(d == u + 1, "reference threshold")
        tag = "N0" if ref <= u or s == 0 else "N1"
        upper[p] = (u, "frontier-" + str(j), tag)
    for example in read("certificates/gap.json"):
        n, k, u = gap(example)
        need(upper[n, k][0] == u, "unpaired gap")
    n, k, u = state(99, 35)
    need(
        any(
            a == "99" and b == "0" and int(e) <= 34
            for a, b, c, e in rows("prior_art/certbounds.csv")
        ),
        "state precedent",
    )
    upper[n, k] = (u, "state", "N0")
    checked = {p: v[0] for p, v in upper.items()}
    for record in read("certificates/matches.json"):
        n, k, u = match(record)
        need((n, k) not in checked and T[n, k][1] == u, "rechecked ceiling")
        checked[n, k] = u

    lower = {}
    seen = {}
    lower_sources = {
        (int(a), int(b)): int(c)
        for a, b, c, s in rows("prior_art/lower_matches.csv")
        if s
    }
    for j, code in enumerate(
        construct + read("fixtures/attainment.json") + read("certificates/meeting.json")
    ):
        exact_code(code)
        p = code["n"], code["k"]
        d = code["d"]
        need(d <= checked.get(p, T[p][1]), "endpoint conflict")
        seen[p] = max(d, seen.get(p, 0))
        if d > T[p][0]:
            need(
                p not in lower and j < len(construct) and lower_sources.get(p) == d,
                "prior lower match",
            )
            lower[p] = (d, "construction-" + str(j), "N0")
    need(set(lower) == set(lower_sources), "lower coverage")
    expected = []
    tags = Counter()
    gains = Counter()
    for p in sorted(upper.keys() | lower.keys()):
        l, h = T[p]
        a, lid, lt = lower.get(p, (l, "", ""))
        b, uid, ut = upper.get(p, (h, "", ""))
        need(l <= a <= b <= h and a - l + h - b > 0, "bad comparison")
        if p in lower:
            tags["L" + lt] += 1
        if p in upper:
            tags["U" + ut] += 1
        gains["L"] += a - l
        gains["U"] += h - b
        if a == b:
            need(checked.get(p) == a == seen.get(p), "two-sided proof missing")
            tags["C" + (ut or lt)] += 1
        expected.append(
            [*map(str, [*p, l, h, a, b]), lid, lt, uid, ut, str(int(a == b))]
        )
    need(rows("certificates/claims.csv") == expected, "claims ledger")
    opened = []
    for p, (l, h) in T.items():
        if l < h:
            pure, general = ball_screen(*p, h)
            need(not general or p in upper, "untracked screen hit")
            opened.append([*p, l, h, pure, general, int(p in upper), int(p in lower)])
    need(
        [list(map(int, v)) for v in rows("certificates/open.csv")] == opened,
        "open-cell screen",
    )
    print(
        "Table",
        len(T),
        "open",
        len(opened),
        "positive-k",
        sum(v[1] > 0 for v in opened),
    )
    print(
        "Direct frontier",
        len(proofs),
        "local proofs",
        counts["local"],
        "shadow splits",
        counts["split"],
    )
    print(
        "Strict upper",
        len(upper),
        "N0",
        tags["UN0"],
        "N1 candidates",
        tags["UN1"],
        "gain",
        gains["U"],
    )
    print(
        "Strict lower",
        len(lower),
        "N0",
        tags["LN0"],
        "N1 candidates",
        tags["LN1"],
        "gain",
        gains["L"],
    )
    print(
        "Two-sided closures",
        tags["CN0"] + tags["CN1"],
        "N0",
        tags["CN0"],
        "N1 candidates",
        tags["CN1"],
    )
    print(
        "Changed cells",
        len(expected),
        "open remaining",
        len(opened) - tags["CN0"] - tags["CN1"],
    )


def mutations(cases, archive, roots, proofs):
    bad = []

    def reject(label, fn, *args):
        try:
            fn(*args)
        except ValueError:
            bad.append(label)
            return
        raise ValueError("mutation accepted " + label)

    x = next(obj for obj in proofs if obj[:2] == [39, 9])
    reject("missing mixed branch", frontier, x[:-1] + [[]])
    reject("missing even branch", frontier, x[:4] + [[], x[5]])
    reject("assumed purity", frontier, x[:3] + [{}] + x[4:])
    z = deepcopy(x)
    z[4][0][1]["b1"] = 1 << 100
    reject("perturbed dual", frontier, z)
    z = deepcopy(x)
    z[3]["s0"] = -1
    reject("illegal general shadow sign", frontier, z)
    z = deepcopy(x)
    z[4][0][1]["s2"] = -1
    reject("false even support", frontier, z)
    reject("boolean", frontier, [True] + x[1:])
    reject("circular dependency", dependency, [34, 25, 3, len(roots)], roots)
    reject("reversed length", dependency, [257, 1, 3, 0], roots)
    reject("negative shadow", rains, dict(archive[0], Y=[-1]))
    reject("uncovered degree", rains, dict(archive[0], C=archive[0]["C"] + [1]))
    reject("duplicate key", parse, '{"k":1,"k":2}')
    reject("noninteger", parse, '{"k":1e0}')
    five = next(obj for obj in cases if obj["name"] == "Five")
    shor = next(obj for obj in cases if obj["name"] == "Shor")
    reject("Shor declared pure", exact_code, dict(shor, pure=True))
    reject("noncommuting", exact_code, dict(five, rows=["ZIIII"] + five["rows"][1:]))
    reject("rank", exact_code, dict(five, rows=[five["rows"][1]] + five["rows"][1:]))
    reject("fake logical", exact_code, dict(five, logical="IIIII"))
    reject("inflated distance", exact_code, dict(five, logical="XXXXX", d=5))
    z = deepcopy(next(q for q in proofs if q[:2] == [34, 9]))
    z[-1][0][1].pop()
    reject("incomplete shadow split", frontier, z)
    z = deepcopy(next(q for q in proofs if q[:2] == [34, 9]))
    z[4][0][3]["m4,0,0"] = 1
    reject("excess moment order", frontier, z)
    z = deepcopy(next(q for q in proofs if q[:2] == [34, 9]))
    z[4].pop(0)
    reject("omitted pair bound", frontier, z)
    z = read("certificates/gap.json")[0]
    z[3]["0"] += 1
    reject("forged primal", gap, z)
    reject("false state bound", state, 6, 4)
    need(len(set(bad)) >= 10, "mutation count")
    print("Adversarial mutations rejected", len(bad), "of", len(bad))


def main():
    T = table()
    cases = check_fixtures()
    short_proof()
    proofs = read("certificates/frontier.json")
    archive = read("certificates/kocupyr.json.gz")
    construct = read("construction/codes.json")
    # A larger pure example also exercises every degree-five local identity.
    extra = next(a for a in construct if (a["n"], a["k"], a["d"]) == (18, 3, 6))
    fixture(extra)
    cases.append(extra)
    upper, roots = archived(archive)
    print(
        "Fixtures",
        len(cases),
        "published rays",
        len(roots),
        "published consequences",
        len(upper),
    )
    ledger(T, upper, proofs, construct)
    mutations(cases, archive, roots, proofs)
    print("PASS exact binary stabilizer verification")


if __name__ == "__main__":
    main()
