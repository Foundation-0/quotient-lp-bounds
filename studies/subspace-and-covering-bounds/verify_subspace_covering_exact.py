#!/usr/bin/env python3
"""Independent integer/rational verifier. No search modules or third-party imports."""

import csv
import json
import sys
from collections import Counter
from copy import deepcopy
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from math import comb, prod
from pathlib import Path

ROOT = Path(__file__).resolve().parent


class Invalid(ValueError):
    pass


def require(condition, reason):
    if not condition:
        raise Invalid(reason)


def natural(x, minimum=0):
    require(type(x) is int and x >= minimum, "integer domain")
    return x


def fields(record, keys):
    require(type(record) is dict and set(record) == set(keys.split()), "fields")


def unique(items):
    result = dict(items)
    require(len(items) == len(result), "duplicate JSON key")
    return result


def read_json(path):
    return json.loads(path.read_text(encoding="utf8"), object_pairs_hook=unique)


def ratio(s):
    require(type(s) is str, "rational encoding")
    f = Fraction(s)
    require(s == str(f) and f >= 0, "noncanonical or negative rational")
    return f


def ceildiv(x, y):
    return (x + y - 1) // y


def subgrid():
    return set(product(range(2, 6), range(6, 14), (4, 6), (3, 4)))


def covgrid():
    return {(2, n, r) for r in range(1, 5) for n in range(1, 34)} | {
        (3, n, r) for r in (1, 2) for n in range(1, 16 - r)
    }


def key(row, names):
    return tuple(natural(row[c], 1) for c in names)


def check_words(row):
    fields(row, "q n R method size words")
    q, n, r = key(row, "qnR")
    require((q, n, r) in covgrid(), "cover grid")
    require(type(row["method"]) is str and row["method"], "method")
    words = row["words"]
    N = q**n
    require(type(words) is list and len(words) == natural(row["size"], 1), "cardinality")
    require(all(natural(w) < N for w in words), "word domain")
    require(len(set(words)) == len(words), "duplicate center")
    # Multi-source breadth-first expansion in the Hamming graph.
    seen = bytearray(N)
    for w in words:
        seen[w] = 1
    front = words
    count = len(words)
    steps = [q**i for i in range(n)]
    for _ in range(r):
        following = []
        for w in front:
            for step in steps:
                if q == 2:
                    x = w ^ step
                    if not seen[x]:
                        following.append(x)
                        seen[x] = 1
                else:
                    lo = w - (w // step % q) * step
                    for a in range(q):
                        x = lo + a * step
                        if not seen[x]:
                            following.append(x)
                            seen[x] = 1
        count += len(following)
        front = following
    require(count == N and seen.count(1) == N, "uncovered vector")
    return N


def point_sets(q, n, k, matrices):
    # The first nonzero row coefficient normalizes a projective point.
    gf4 = ((0, 0, 0, 0), (0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2))
    blocks = []
    point_number = {}
    for mat in matrices:
        require(type(mat) is list and len(mat) == k, "rank")
        prev = -1
        for j, row in enumerate(mat):
            require(type(row) is list and len(row) == n, "generator length")
            require(all(natural(a) < q for a in row), "field element")
            pivot = next((i for i, a in enumerate(row) if a), -1)
            require(pivot > prev and row[pivot] == 1, "rank or leading pivot")
            require(all(r[pivot] == int(j == i) for i, r in enumerate(mat)), "pivot column")
            prev = pivot
        if q == 2:
            span = [0]
            for row in mat:
                x = sum(a << i for i, a in enumerate(row))
                span += [y ^ x for y in span]
            blocks.append(sum(1 << i for i in span[1:]))
        else:
            points = set()
            for j in range(k):
                for tail in product(range(q), repeat=k - j - 1):
                    v = mat[j][:]
                    for a, r in zip(tail, mat[j + 1 :]):
                        if q == 4:
                            v = [x ^ gf4[a][y] for x, y in zip(v, r)]
                        else:
                            v = [(x + a * y) % q for x, y in zip(v, r)]
                    points.add(tuple(v))
            require(len(points) == (q**k - 1) // (q - 1), "point count")
            blocks.append(sum(1 << point_number.setdefault(pt, len(point_number)) for pt in points))
    return blocks


def check_subspaces(row):
    fields(row, "q n d k size method rows")
    q, n, d, k = key(row, "qndk")
    require((q, n, d, k) in subgrid(), "subspace grid")
    require(type(row["method"]) is str and row["method"], "method")
    mats = row["rows"]
    require(type(mats) is list and len(mats) == natural(row["size"], 1), "cardinality")
    blocks = point_sets(q, n, k, mats)
    dims = {(q**i - 1) // (q - 1): i for i in range(k + 1)}
    histogram = [0] * (k + 1)
    for u, v in combinations(blocks, 2):
        histogram[dims[(u & v).bit_count()]] += 1
    require(all(2 * (k - i) >= d for i, count in enumerate(histogram) if count), "pair distance")
    require(sum(histogram) == comb(row["size"], 2), "pair total")
    return histogram


@cache
def qbin(q, n, k):
    return prod(q**i - 1 for i in range(n - k + 1, n + 1)) // prod(q**i - 1 for i in range(1, k + 1))


def check_grassmann(q, n, h, delta, dual):
    # Distance-regular graph recurrence, eigenfunctions normalized at 0.
    require(type(dual) is list and len(dual) == h + 1, "dual length")
    poly = [Fraction(0)] * (h + 1)
    v = lambda i: (q**i - 1) // (q - 1)
    degree = q * v(h) * v(n - h)
    for j, s in enumerate(dual):
        weight = ratio(s)
        require(j or weight == 1, "trivial weight")
        theta = q ** (j + 1) * v(h - j) * v(n - h - j) - v(j)
        prev, value = Fraction(0), Fraction(1)
        for i in range(h + 1):
            poly[i] += weight * value
            up = q ** (2 * i + 1) * v(h - i) * v(n - h - i)
            down = v(i) ** 2
            rhs = (theta - degree + up + down) * value - down * prev
            if up:
                prev, value = value, rhs / up
            else:
                require(rhs == 0, "eigenvalue")
    require(all(f <= 0 for f in poly[delta:]), "Delsarte sign")
    t = max(0, h - delta + 1)
    require(poly[0] == Fraction(qbin(q, n, t), qbin(q, h, t)), "anticode value")
    return poly[0]


@cache
def descent(q, r, mass):
    if not mass or not r:
        return True
    return any(descent(q, r - 1, i) for i in range(mass % q**r, ceildiv(mass, q), q**r))


def check_sub_dual(row, known):
    fields(row, "q n k d dual section upper exclusion lmrd")
    q, n, d, k = key(row, "qndk")
    U = natural(row["upper"], 1)
    h, delta = min(k, n - k), d // 2
    lp = check_grassmann(q, n, h, delta, row["dual"])
    require(U <= lp, "LP domination")
    tag, *args = row["exclusion"]
    if h < delta:
        require(U == 1 and row["section"] is None and tag == "diameter" and not args, "diameter")
    else:
        a = 1 if h == delta else known[q, n - 1, d, h - 1]
        require(natural(row["section"], 1) == a, "section bound")
        P, V = qbin(q, n, 1), qbin(q, h, 1)
        D = P * a - V * (U + 1)
        if tag == "incidence":
            require(-V <= D < 0 and not args, "Johnson incidence")
        else:
            require(len(args) == 2 and natural(args[0], 1) == D, "excluded mass")
            cert = args[1]
            if tag == "length":
                require(len(cert) == h and type(cert[-1]) is int and cert[-1] < 0, "length sign")
                require(all(natural(x) < q for x in cert[:-1]), "digits")
                require(
                    sum(x * q**j * qbin(q, h - j, 1) for j, x in enumerate(cert)) == D, "expansion"
                )
                require(not descent(q, h - 1, D), "hyperplane descent")
            else:
                if tag == "holes":
                    require(a == 1 and h == delta, "partial spread")
                    tests = [("variance", natural(cert, 1))]
                else:
                    require(
                        tag == "lines" and h == delta + 1 and a * (V - 1) == P - 1, "missing lines"
                    )
                    require(type(cert) is list and len(cert) == D // V, "deficit range")
                    tests = cert
                for m, (test, claimed) in enumerate(tests, 1):
                    if test == "cubic":
                        require(tag == "lines", "line hypothesis")
                        a = ((q - 1) * D) % q**h
                        margins = []
                        # Exhaust all labelled vertices. Newton's identity
                        # gives the sum over ordered triples of distinct points.
                        for line in product((1, m), repeat=q + 1):
                            X = sum(line)
                            cubes = sum(x**3 for x in line)
                            squares = sum(x * x for x in line)
                            triples = X**3 - 3 * X * squares + 2 * cubes
                            margin = qbin(q, h - 1, 1) * triples
                            margin += (q + 1) * a * (q**h - a)
                            margin += (q**h - 2 * a + q - 2 - (q - 1) * D) * X
                            margins.append(margin)
                        require(natural(claimed, 1) == min(margins), "cubic line inequality")
                        continue
                    require(test == "variance", "unknown deficit argument")
                    residual = D - (m * V if tag == "lines" else 1)
                    # Missing lines remove one hyperplane point each.
                    residue = D - (m * qbin(q, h - 1, 1) if tag == "lines" else 0)
                    gap = (residual - q * residue) % q**h
                    need = gap * (q**h - gap)
                    require(
                        natural(claimed, 1) == need - (q - 1) * m * residual, "conditional variance"
                    )
    if n < 2 * k or k == 2:
        require(row["lmrd"] is None, "out-of-scope LMRD")
    else:
        r = n - k
        if d == 2 * k:
            rest = (q**r - 1) // (q**k - 1)
        elif k == 3:
            rest = qbin(q, r, 2)
        elif d == 6:
            rest = 1 if r == 4 else known[q, r, 4, min(3, r - 3)]
        else:
            rest = qbin(q, r, 2) * q ** (r - 2) * (q**2 + 1) + qbin(q, r, 3) // qbin(q, 4, 3)
        require(natural(row["lmrd"], 1) == q ** (r * (k - delta + 1)) + rest, "restricted LMRD")
    return U


@cache
def kraw(q, n):
    # K[x][j] is the coefficient of z^j in
    # (1-z)^x (1+(q-1)z)^(n-x), computed by polynomial multiplication.
    result = []
    for x in range(n + 1):
        p = [1] + [0] * n
        for i in range(n):
            for j in range(i + 1, 0, -1):
                p[j] += p[j - 1] * (-1 if i < x else q - 1)
        result.append(p)
    return result


def overlap_row():
    """Parity extension and disjoint 2- and 4-subsets for K_2(27,2)."""
    m, b, alpha, beta = 28, 16958, 2623, 242
    # h=0. Check all k,a before the nonnegative linear terms suffice.
    for k in range(1, ceildiv(b, alpha)):
        v = m - 2 * k
        p = v * ceildiv(v - 1, 3)
        for a in range(ceildiv(p, 4), ceildiv(b - alpha * k, beta)):
            disjoint = k * max(0, p - 3 * a)
            require(alpha * k + beta * a + disjoint >= b, "overlap inequality")
    # Sum over roots. In a disjoint pair the centers differ on six
    # coordinates and the root changes two of these from the first center.
    vector = [b + alpha * comb(m, 2) + beta * comb(m, 4)]
    for i in range(1, m):
        distance = i + i % 2
        vector.append({2: -alpha, 4: -beta, 6: comb(6, 2)}.get(distance, 0))
    return vector + [-b]


def check_cover_dual(row):
    fields(row, "q n R cuts dual t bound")
    q, n, r = key(row, "qnR")
    require((q, n, r) in covgrid(), "cover grid")
    t = ratio(row["t"])
    N = q**n
    I = range(n + 1)
    K = kraw(q, n)
    volumes = K[0]

    def transform(f):
        return [sum(a * b for a, b in zip(h, f)) for h in K]

    def inverse(f):
        values = transform(f)
        require(all(x % N == 0 for x in values), "convolution integrality")
        return [x // N for x in values]

    # Store radial inequalities in the eigenbasis, including the constant row.
    inequalities = [
        ([0] * (n + 1), -1),
        ([1] * (n + 1), 0),
        ([-1] * (n + 1), -1),
        (transform([int(i <= r) for i in I]), 1),
    ]
    for cut in row["cuts"]:
        if cut[0] == "pair":
            require(q == 2 and n > 2 * r + 1, "pair cut parameters")
            s, u, rhs = (natural(x, 1) for x in cut[1:])
            for count in range(1, ceildiv(n + 1, r) + 1):
                v = max(0, n + 1 - r * count)
                least = ceildiv(v * ceildiv(max(0, v - 1), r + 1), r + 2)
                require(s * count + u * least >= rhs, "unproved pair slope")
            coeffs = [rhs] * (r - 1) + [s, s, u, u] + [0] * (n - r - 2)
        else:
            divisor, recipe = cut
            natural(divisor, 1)
            require(type(recipe) is list and recipe, "cut terms")
            spectral = [0] * (n + 1)
            total = 0
            for weight, index, j in recipe:
                natural(weight, 1)
                require(natural(index) < len(inequalities) and natural(j) <= n, "cut dependency")
                f, b = inequalities[index]
                for i in I:
                    spectral[i] += weight * K[i][j] * f[i]
                total += weight * b * volumes[j]
            coeffs = [ceildiv(a, divisor) for a in inverse(spectral)]
            rhs = ceildiv(total, divisor)
        inequalities.append((transform(coeffs), rhs))

    # Work in the radial Fourier basis for products of slacks, then
    # return to coefficients of y_0=1,y_1,...,y_n and N/|C|.
    sums = [Fraction(0)] * (n + 2)
    for w, i, j, l in row["dual"]:
        weight = ratio(w)
        require(weight > 0 and natural(l) <= n and type(i) is type(j) is int, "dual term")
        if i == j == -2:
            require((q, n, r, l) == (2, 27, 2, 0), "overlap parameters")
            vector = overlap_row()
        elif i == j == -1:
            vector = [h[l] for h in K] + [0]
        else:
            require(0 <= i <= j < len(inequalities), "slack indices")
            f, b = inequalities[i]
            g, c = inequalities[j]
            vector = inverse([f[x] * g[x] * K[x][l] for x in I])
            vector[0] -= volumes[l] * (b * g[0] + c * f[0])
            vector.append(volumes[l] * b * c)
        for idx, v in enumerate(vector):
            sums[idx] += weight * v
    require(t > 0 and sums == [t] + [0] * n + [-1], "cover dual identity")
    require(natural(row["bound"], 1) == ceildiv(N * t.denominator, t.numerator), "cover rounding")
    return row["bound"]


def mutations(sub, cov, sub_rows, cov_rows, caps):
    """Each trial changes an already valid object and calls the real validator."""
    rejected = []

    def plant(label, original, validator, path, change):
        altered = deepcopy(original)
        at = altered
        for k in path[:-1]:
            at = at[k]
        k = path[-1]
        at[k] = change(at[k])
        require(altered != original, "mutation has no effect")
        try:
            validator(altered)
        except Invalid as exc:
            rejected.append((label, str(exc)))
            return
        raise Invalid("accepted mutation " + label)

    def drop(row):
        if "words" in row:
            row["words"].pop()
        else:
            row["rows"].pop()
        row["size"] -= 1
        return row

    h = cov[2, 7, 1]
    t = cov[3, 6, 1]
    s = sub[2, 6, 6, 3]
    for row in [h, t]:
        plant(f"drop q={row['q']} center and resize", [row], lambda a: check_words(a[0]), [0], drop)
    plant("duplicate center", h, check_words, ["words", 1], lambda _: h["words"][0])
    plant("out-of-domain center", h, check_words, ["words", 0], lambda _: 128)
    plant("cover size", t, check_words, ["size"], lambda a: a - 1)
    plant("invalid radius", h, check_words, ["R"], lambda _: 0)
    plant("unknown field", t, check_words, ["q"], lambda _: 4)
    plant("non-integral word", t, check_words, ["words", 0], lambda _: True)
    plant("dependent row", s, check_subspaces, ["rows", 0, 0], lambda _: [0] * 6)
    plant("pivot column", s, check_subspaces, ["rows", 0, 0, 1], lambda _: 1)
    plant("perturb nonpivot entry, preserve RREF", s, check_subspaces, ["rows", 0, 0, 3], lambda _: 1)
    plant("duplicate plane", s, check_subspaces, ["rows", 1], lambda _: s["rows"][0])
    plant("short row", s, check_subspaces, ["rows", 0, 0], lambda a: a[:-1])
    plant("bad GF(4) symbol", sub[4, 6, 6, 3], check_subspaces, ["rows", 0, 0, 0], lambda _: 4)
    plant("generator count", s, check_subspaces, ["size"], lambda _: 10)
    g = sub_rows[3, 10, 6, 4]
    fun = lambda row: check_sub_dual(row, caps)
    plant("weaken Grassmann dual", g, fun, ["dual", 1], lambda a: str(ratio(a) / 2))
    plant("negative Grassmann dual", g, fun, ["dual", 1], lambda _: "-1")
    plant("section cap", g, fun, ["section"], lambda a: a - 1)
    plant("omitted deficit case", g, fun, ["exclusion", 2], lambda a: a[:-1])
    plant("wrong lattice gap", g, fun, ["exclusion", 2, 0, 1], lambda a: a + 1)
    plant("wrong cubic minimum", g, fun, ["exclusion", 2, 3, 1], lambda a: a + 1)
    plant("stronger unrestricted claim", g, fun, ["upper"], lambda a: a - 1)
    plant("stronger LMRD claim", g, fun, ["lmrd"], lambda a: a - 1)
    plant("adic digit", sub_rows[2, 9, 6, 4], fun, ["exclusion", 2, 0], lambda a: 1 - a)
    plant("hole gap", sub_rows[4, 8, 6, 3], fun, ["exclusion", 2], lambda a: a - 1)
    z = cov_rows[2, 27, 2]
    fun = check_cover_dual
    plant("weaken cover dual", z, fun, ["dual", 0, 0], lambda a: str(ratio(a) / 2))
    plant("overlap shell", z, fun, ["dual", 0, 3], lambda _: 1)
    plant("negative multiplier", z, fun, ["dual", 1, 0], lambda _: "-1")
    plant("remove Krawtchouk term", z, fun, ["dual"], lambda a: a[:2] + a[3:])
    plant("wrong T", z, fun, ["t"], lambda a: str(ratio(a) + 1))
    plant("cover rounding", z, fun, ["bound"], lambda a: a + 1)
    plant("cyclic cut", cov_rows[2, 2, 1], fun, ["cuts", 0, 1, 0, 1], lambda _: 4)
    pair = next(row for _, row in sorted(cov_rows.items()) if any(c[0] == "pair" for c in row["cuts"]))
    i = next(i for i, c in enumerate(pair["cuts"]) if c[0] == "pair")
    plant("invalid pair intercept", pair, fun, ["cuts", i, 3], lambda a: a + 1)
    require(len(rejected) >= 15, "mutation coverage")
    return rejected


def indexed(rows, names, expected):
    result = {}
    for row in rows:
        index = key(row, names)
        require(index not in result, "duplicate parameters")
        result[index] = row
    require(set(result) == expected, "parameter inventory")
    return result


def references(kind):
    sub = kind == "subspace"
    columns = "q n d k" if sub else "q n R"
    source = ROOT / "prior_art" / (kind + ".csv")
    with source.open(newline="", encoding="utf8") as f:
        records = list(csv.DictReader(f))
    bounds = {}
    for row in records:
        idx = tuple(int(row[c]) for c in columns.split())
        lo, hi = int(row["L"]), int(row["U"])
        require(1 <= lo <= hi and idx not in bounds, "benchmark bounds")
        for prefix in ["printed"] if sub else ["Keri", "Leaps"]:
            a, b = row[prefix + "_L"], row[prefix + "_U"]
            if a or b:
                require(int(a) <= lo and hi <= int(b), "missed pinned comparator")
        bounds[idx] = (lo, hi)
    require(set(bounds) == (subgrid() if sub else covgrid()), "benchmark grid")
    return bounds


def compare(kind, bounds, proofs, examples):
    sub = kind == "subspace"
    records = []
    for idx, (lo, hi) in sorted(bounds.items()):
        row = proofs[idx]
        example = examples.get(idx, {}).get("size")
        left, right = (example, row["upper"]) if sub else (row["bound"], example)
        require(max(lo, left or lo) <= min(hi, right or hi), "contradiction with pinned range")

        def grade(delta):
            return "N1" if delta > 0 else "N0-match" if delta == 0 else "N0-weaker"

        lower = grade(left - lo) if left else ""
        upper = grade(hi - right) if right else ""
        if sub:
            prefix = ["A", *idx]
            lp = str(sum(map(ratio, row["dual"])))
        else:
            prefix = ["K", *idx, ""]
            lp = str(Fraction(idx[0] ** idx[1]) / ratio(row["t"]))
        records.append(
            prefix + [lo, hi, left or "", right or "", lower, upper, lp, row.get("lmrd") or ""]
        )
    return records


def run():
    cert = ROOT / "certificates"
    require(
        {p.name for p in cert.iterdir()} == {"subspace_upper.json", "cover_lower.json"},
        "certificate inventory",
    )
    extra = {(q, n, 4, 2) for q in range(2, 6) for n in range(4, 13)}
    sub_rows = indexed(read_json(cert / "subspace_upper.json"), "qndk", subgrid() | extra)
    cov_rows = indexed(read_json(cert / "cover_lower.json"), "qnR", covgrid())
    caps = {}
    for idx in sorted(sub_rows):
        caps[idx] = check_sub_dual(sub_rows[idx], caps)
    for row in cov_rows.values():
        check_cover_dual(row)
    sub, cov = {}, {}
    log = []
    pairs = vectors = matrices = 0
    for p in sorted((ROOT / "witnesses").iterdir()):
        row = read_json(p)
        if p.name.startswith("sub_"):
            idx = key(row, "qndk")
            q, n, d, k = idx
            require(idx not in sub and p.name == f"sub_{q}_{n:02d}_{d}_{k}.json", "subspace file")
            sub[idx] = row
            counts = check_subspaces(row)
            pairs += sum(counts)
            matrices += row["size"]
            log.append(f"{p.name} size={row['size']} pairs_by_intersection_dimension={counts}")
        else:
            idx = key(row, "qnR")
            q, n, r = idx
            require(idx not in cov and p.name == f"cover_{q}_{n}_{r}.json", "cover file")
            cov[idx] = row
            count = check_words(row)
            vectors += count
            log.append(f"{p.name} size={row['size']} covered={count}/{count}")
    require(len(sub) == 34 and len(cov) == 31, "witness inventory")
    rejected = mutations(sub, cov, sub_rows, cov_rows, caps)
    records = compare("subspace", references("subspace"), sub_rows, sub)
    records += compare("covering", references("covering"), cov_rows, cov)
    header = [
        "family",
        "q",
        "n",
        "d_or_R",
        "k",
        "prior_L",
        "prior_U",
        "proved_L",
        "proved_U",
        "lower_tag",
        "upper_tag",
        "LP_value",
        "LMRD_only_U",
    ]
    if sys.argv[1:] == ["--csv"]:
        writer = csv.writer(sys.stdout, lineterminator="\n")
        writer.writerow(header)
        writer.writerows(records)
        return
    require(len(sys.argv) == 1, "unexpected arguments")
    with (ROOT / "results.csv").open(newline="", encoding="utf8") as f:
        require(
            list(csv.reader(f)) == [header] + [list(map(str, row)) for row in records], "results table"
        )
    print("Subspace and covering exact replay")
    print(
        f"Grassmann duals {len(sub_rows)} including {len(extra)} sections, covering duals {len(cov_rows)}"
    )
    print(*log, sep="\n")
    print(f"Subspace witnesses {len(sub)}, matrices {matrices}, unordered pairs {pairs}")
    print(f"Covering witnesses {len(cov)}, vectors {vectors}, uncovered 0")
    for label, why in rejected:
        print(f"REJECT {label} ({why})")
    print(f"Mutations rejected {len(rejected)}/{len(rejected)}")
    for family in "AK":
        data = [row for row in records if row[0] == family]
        for i, side in [(9, "lower"), (10, "upper")]:
            tags = Counter(row[i] for row in data if row[i])
            print(family, side, sorted(tags.items()))
        print(family, "equal proved endpoints", sum(row[7] == row[8] for row in data))
        for row in data:
            if "N1" in row:
                print("Strict vs pinned sources", *[v for v in row[:11] if v != ""])
    print(f"PASS {len(records)} benchmark cells, matching results.csv")


if __name__ == "__main__":
    try:
        run()
    except (ValueError, KeyError, TypeError, IndexError, OSError, ArithmeticError) as exc:
        sys.exit("REJECTED " + str(exc))
