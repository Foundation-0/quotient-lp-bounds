#!/usr/bin/env python3
"""Independent exact verifier. Fourier slack reconstruction."""

import csv
import json
from collections import Counter
from copy import deepcopy
from fractions import Fraction
from functools import cache
from itertools import product
from math import comb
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


def ceildiv(x, y):
    return -(-x // y)


GRID = tuple(product([2], range(14, 39), range(2, 5))) + tuple(
    product([3, 4], range(6, 19), range(1, 4))
)


@cache
def pair_counts(q, m, d, r, s):
    """Counts of roots at distances r,s from two centers, and total shared positions."""
    counts = {(0, 0): (1, 0)}
    for i in range(m):
        if i < d:
            options = [(1, 0, 1), (0, 1, 1), (1, 1, q - 2)]
        else:
            options = [(0, 0, 1), (1, 1, q - 1)]
        next_counts = {}
        for (a, b), (number, intersection) in counts.items():
            for x, y, mult in options:
                if a + x <= r and b + y <= s and mult:
                    key = a + x, b + y
                    u, v = next_counts.get(key, (0, 0))
                    next_counts[key] = (
                        u + mult * number,
                        v + mult * (intersection + x * y * number),
                    )
        counts = next_counts
    return counts.get((r, s), (0, 0))


def support_row(q, n, r, c):
    """Directly enumerate every potentially tight size class in the local inequality."""
    binary = q == 2
    m = n + int(binary)
    s = r + 1 + int(binary)
    require(len(c) == (12 if binary else 7), "support row length")
    b, alpha, beta, eta, xi, delta, rho, *gammas = (natural(t) for t in c)
    require(b > 0, "support threshold")
    # At k >= ceil(m/r) all remaining summands are nonnegative.
    end = ceildiv(m, r)
    require(alpha * end + delta * end * (end - 1) >= b, "support tail")
    for k in range(1, end):
        for overlap in range(min(2, k)):
            free = m - r * k + overlap
            demand = free * (ceildiv(free - 1, r + 1) if binary else q - 1)
            # At a >= demand the disjoint-count floor is zero or increasing.
            # All G contributions are then zero for sufficiently large a.
            start = ceildiv(demand, s)
            stop = demand + r * k * (len(gammas) + 1)
            for a in range(start, stop + 1):
                wasted = a * s - demand
                y = max(0, k * a - (k if overlap else 1) * wasted)
                left = (
                    alpha * k
                    + beta * a
                    + eta * y
                    + 2 * xi * overlap
                    + delta * k * (k - 1)
                    + rho * k * a
                )
                if not overlap:
                    for ell, weight in enumerate(gammas, 1):
                        if ell >= k - 1 and weight:
                            use = max(0, r * k - wasted // (ell + 2 - k))
                            left += weight * (k - 1) * use
                require(left >= b, "support inequality")
    short = list(range(r % 2, r, 2)) if binary else list(range(r))
    vector = []
    for i in range(n + 1):
        d = i + i % 2 if binary else i
        total, inter = pair_counts(q, m, d, r, r)
        z = rho * pair_counts(q, m, d, r, s)[0]
        if d:
            z += delta * total + xi * inter
        if d == r + s:
            z += eta * comb(d, r)
        if len(short) == 1 and short[0] == 0:
            z -= alpha * int(d == r) + beta * int(d == s)
        if i == 0:

            def volume(j):
                return comb(m, j) * (q - 1) ** j

            z += b * sum(volume(j) for j in short) + alpha * volume(r) + beta * volume(s)
            z += (r + 1) * comb(m, r - 1) * sum(ell * w for ell, w in enumerate(gammas, 1))
        vector.append(z)
    return vector + [-b]


def opposite_row(q, n, r, c):
    require(q == 2 and r == 2 and len(c) == 6, "opposite row length")
    m = n + 1
    a, b, e, f, g, h = c
    limit = comb(m, 3)
    for u in range(m + 1):
        minimum = 0 if u else ceildiv(m, 3)
        choices = {minimum, limit}
        if h > 0:
            x = (h - e - g * u) // (2 * h)
            choices.update(v for v in (x, x + 1) if minimum <= v <= limit)
        for v in choices:
            require(
                a + b * u + e * v + f * u * (u - 1) + g * u * v + h * v * (v - 1) >= 0,
                "opposite inequality",
            )
    vector = []
    for i in range(n + 1):
        d = i + i % 2
        val = g * pair_counts(2, m, d, 1, 3)[0]
        if d:
            val += f * pair_counts(2, m, d, 1, 1)[0] + h * pair_counts(2, m, d, 3, 3)[0]
        else:
            val += b * m + e * limit
        vector.append(val)
    return vector + [a]


def refined_row(q, n, r, c):
    require((q, n, r) in {(4, 8, 1), (4, 10, 1), (2, 27, 2)} and len(c) == 8, "refined row")
    A, B, C, D, E, F, G, H = (natural(x) for x in c)
    require(A > 0, "refined threshold")
    m = n + int(q == 2)
    L = comb(m, r) * (q - 1) ** r
    if q == 4:
        require(D == H == 0, "quaternary terms")
        for k in range(1, L + 1):
            for w in range(ceildiv(k, 3), min(k, n) + 1):
                a = ceildiv(3 * (n - w), 2)
                J = k * (k - 1) - min(2 * k, 3 * (k - w), k * (k - 1))
                require(
                    B * k + C * a + E * J + F * k * a - G * k * (k - 1) >= A,
                    "quaternary slack",
                )
    else:
        require(G == 0 and 14 * B >= A, "binary tail")
        for k in range(1, 14):
            for w in range(2, 2 * k + 1):
                v = m - w
                p = v * ceildiv(v - 1, 3)
                cap = min(k, 2 * k - w + 1)
                last = max(p, ceildiv(cap * p, 4 * cap - k)) if k < 4 * cap else p
                for a in range(ceildiv(p, 4), last + 1):
                    nonfree = 4 * a - p
                    Y = max(0, k * a - cap * nonfree)
                    J = k * (k - 1) if w == 2 * k else 0
                    use = 4 if k == 2 and w == 4 and a == 48 else 0
                    require(
                        B * k + C * a + D * Y + E * J + F * k * a + H * use >= A,
                        "binary slack",
                    )
    vector = []
    s = r + 1 + int(q == 2)
    for i in range(n + 1):
        d = i + i % 2 if q == 2 else i
        val = F * pair_counts(q, m, d, r, s)[0]
        if d:
            val -= G * pair_counts(q, m, d, r, r)[0]
            val += (G * (L - 1) - B) * int(d == r) - C * int(d == s)
            val += D * comb(r + s, r) * int(d == r + s) + E * comb(2 * r, r) * int(d == 2 * r)
        else:
            val += A + B * L + C * comb(m, s) * (q - 1) ** s + 84 * H
        vector.append(val)
    return vector + [-A]


@cache
def build(q, n, r, params):
    cuts, extras, indices = json.loads(params)
    require(type(extras) is dict and type(cuts) is list, "row recipes")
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
    for cut in cuts:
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
                require(
                    natural(index) < len(inequalities) and natural(j) <= n,
                    "cut dependency",
                )
                f, b = inequalities[index]
                for i in I:
                    spectral[i] += weight * K[i][j] * f[i]
                total += weight * b * volumes[j]
            coeffs = [ceildiv(a, divisor) for a in inverse(spectral)]
            rhs = ceildiv(total, divisor)
        inequalities.append((transform(coeffs), rhs))

    require(
        set(extras) == {str(i) for i, _, _ in indices if i <= -2},
        "support recipe mismatch",
    )
    vectors = []
    for i, j, l in indices:
        require(type(i) is int and type(j) is int and natural(l) <= n, "row IDs")
        if i <= -2:
            require(i == j and i in {-2, -3, -4} and l == 0, "invalid special row")
            c = extras[str(i)]
            require(
                type(c) is list and all(type(v) is int for v in c),
                "special coefficient",
            )
            vector = {-2: support_row, -3: opposite_row, -4: refined_row}[i](q, n, r, c)
        elif i == j == -1:
            vector = [h[l] for h in K] + [0]
        else:
            require(0 <= i <= j < len(inequalities), "slack indices")
            f, b = inequalities[i]
            g, c = inequalities[j]
            vector = inverse([f[x] * g[x] * K[x][l] for x in I])
            vector[0] -= volumes[l] * (b * g[0] + c * f[0])
            vector.append(volumes[l] * b * c)
        vectors.append(vector)
    return vectors


def check_cover_dual(row):
    from math import lcm

    fields(row, "q n R cuts dual rows t bound")
    q, n, r = (natural(row[x], 1) for x in ("q", "n", "R"))
    require((q, n, r) in GRID, "parameter grid")
    t = ratio(row["t"])
    require(t > 0, "inverse-density bound")
    require(type(row["dual"]) is list and row["dual"], "empty dual")
    weights, indices = [], []
    for entry in row["dual"]:
        require(type(entry) is list and len(entry) == 4, "dual term arity")
        w = ratio(entry[0])
        require(w > 0, "dual sign")
        weights.append(w)
        indices.append(tuple(entry[1:]))
    require(indices == sorted(set(indices)), "duplicated or unordered dual terms")
    vectors = build(q, n, r, json.dumps([row["cuts"], row["rows"], indices]))
    denominator = lcm(*(w.denominator for w in weights))
    multipliers = [w.numerator * (denominator // w.denominator) for w in weights]
    total = [sum(a * b for a, b in zip(multipliers, col)) for col in zip(*vectors)]
    require(total == [t * denominator] + [0] * n + [-denominator], "cover dual identity")
    bound = natural(row["bound"], 1)
    require(bound == ceildiv(q**n * denominator, total[0]), "cover rounding")
    return {
        "rows": vectors,
        "multipliers": multipliers,
        "combined": total,
        "bound": bound,
    }


def negative(row):
    count = 0
    mutant = deepcopy(row)

    def attempt(seq, field, replacement):
        old = seq[field]
        seq[field] = replacement
        try:
            check_cover_dual(mutant)
        except Invalid:
            seq[field] = old
            return 1
        raise Invalid(f"accepted mutation {field} in {(row['q'], row['n'], row['R'])}")

    for term in mutant["dual"]:
        count += attempt(term, 0, str(ratio(term[0]) + Fraction(1, 999983)))
    count += attempt(mutant["dual"][0], 0, "-1")
    count += attempt(mutant, "bound", row["bound"] + 1)
    count += attempt(mutant, "t", str(ratio(row["t"]) + Fraction(1, 123457)))
    for label, values in mutant["rows"].items():
        count += attempt(values, 0, values[0] + (1 if label == "-2" else -1))
    if mutant["cuts"]:
        cut = mutant["cuts"][0]
        if cut[0] == "pair":
            count += attempt(cut, 3, 10**30)
        else:
            count += attempt(cut, 0, 0)
    return count


def main():
    root = ROOT / "certificates" / "covering"
    rows = read_json(root / "dual.json")
    require(type(rows) is list and len(rows) == len(GRID), "dual grid")
    ledger = [["q", "n", "R", "bound", "T_max"]]
    cases = {
        (2, 27, 2): "lean27.json",
        (4, 8, 1): "lean48.json",
        (4, 10, 1): "lean410.json",
    }
    mutations = 0
    tags = Counter()
    for row, key in zip(rows, GRID):
        require((row["q"], row["n"], row["R"]) == key, "dual order")
        source = check_cover_dual(row)
        if key in cases:
            artifact = read_json(root / cases[key])
            require(
                json.dumps(source, sort_keys=True) == json.dumps(artifact, sort_keys=True),
                "Lean integer data",
            )
        ledger.append([str(x) for x in (*key, row["bound"], row["t"])])
        mutations += negative(row)
        tags.update(row["rows"].keys())
    with (ROOT / "results" / "covering_lower.csv").open(newline="") as f:
        require(list(csv.reader(f)) == ledger, "lower table")
    print(
        f"Covering lower bounds: {len(rows)} duals, {sum(len(z['dual']) for z in rows)} terms, "
        f"{tags['-2'] + tags['-4']} support and {tags['-3']} opposite-parity rows, {mutations} mutations rejected."
    )


if __name__ == "__main__":
    main()
