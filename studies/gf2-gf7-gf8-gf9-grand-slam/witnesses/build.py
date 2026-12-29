"""Build the explicit lower-bound witnesses. Only the Python standard library."""

import json
from hashlib import sha256
import sys
from itertools import product
from math import comb
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def check(ok, reason):
    if not ok:
        raise ValueError(reason)


def arithmetic(q):
    # Powers of X modulo X^3+X+1 or 2+X modulo X^2+1, respectively.
    if q in (2, 7):
        plus = [[(x + y) % q for y in range(q)] for x in range(q)]
        times = [[(x * y) % q for y in range(q)] for x in range(q)]
    else:
        if q == 8:
            powers = [1, 2, 4, 3, 6, 7, 5]
            plus = [[x ^ y for y in range(q)] for x in range(q)]
        elif q == 9:
            powers = [1, 5, 3, 8, 2, 7, 6, 4]
            plus = [
                [(x % 3 + y % 3) % 3 + 3 * ((x // 3 + y // 3) % 3) for y in range(q)]
                for x in range(q)
            ]
        else:
            raise ValueError(q)
        times = [
            [
                powers[(powers.index(x) + powers.index(y)) % (q - 1)] if x and y else 0
                for y in range(q)
            ]
            for x in range(q)
        ]
    return plus, times, [r.index(0) for r in plus]


def reduce_rows(q, rows):
    plus, times, neg = arithmetic(q)
    A = [list(row) for row in rows]
    pivots = []
    for j in range(len(A[0])):
        r = len(pivots)
        p = next((s for s in range(r, len(A)) if A[s][j]), None)
        if p is None:
            continue
        A[r], A[p] = A[p], A[r]
        inv = times[A[r][j]].index(1)
        A[r] = [times[inv][t] for t in A[r]]
        for s, v in enumerate(A):
            if s != r and v[j]:
                addend = times[neg[v[j]]]
                A[s] = [plus[x][addend[y]] for x, y in zip(v, A[r])]
        pivots.append(j)
    return A[: len(pivots)], pivots


def kernel(q, H):
    R, pivots = reduce_rows(q, H)
    check(len(R) == len(H), "dependent check rows")
    neg = arithmetic(q)[2]
    G = []
    n = len(H[0])
    for j in range(n):
        if j not in pivots:
            c = [0] * n
            c[j] = 1
            for a, b in zip(pivots, R):
                c[a] = neg[b[j]]
            G.append(c)
    return G


def caps():
    # Two copies of an affine paraboloid with independent outer labels.
    cols = [
        (a, x, y, (x * x + y * y) % 7, 1 - a)
        for a in (1, 0)
        for x, y in product(range(7), repeat=2)
    ]
    for n in range(51, 59):
        yield 7, n, n - 5, 4, kernel(7, list(zip(*cols[:n])))


def quasi(q, polynomials, size):
    blocks = [list(map(int, s.ljust(size, "0"))) for s in polynomials]
    shifts = []
    for _ in range(size):
        shifts.append([x for b in blocks for x in b])
        blocks = [[b[-1]] + b[:-1] for b in blocks]
    return reduce_rows(q, shifts)[0]


def unpack(rows):
    return [list(map(int, s)) for s in rows]


def cyclic(q, digits, dimensions):
    g = list(map(int, digits))
    for k in dimensions:
        G = [[0] * i + g + [0] * (k - 1 - i) for i in range(k)]
        n = len(G[0])
        yield q, n, k, 6, G
        yield q, n - 1, k, 5, [v[:-1] for v in G]


def octary():
    times = arithmetic(8)[1]
    quad = [
        (1, x, y, times[x][x] ^ times[x][y] ^ times[y][y])
        for x, y in product(range(8), repeat=2)
    ]
    quad += [(0, 0, 0, 1)]
    arc = [(0, 1, t, times[t][t]) for t in range(8)] + [(0, 0, 1, 0), (0, 0, 0, 1)]
    return [list(r) for r in zip(*(quad + arc))]


def punctures(q, G, start, end, d_at_start):
    # Delete suffixes (puncture), leaving the message space unchanged.
    for n in range(start, end + 1):
        yield q, n, len(G), d_at_start + n - start, [r[:n] for r in G]


def line(n, r):
    # Every nonzero linear form vanishes on a single projective point.
    cols = [(0, 1)] * r + [(1, t) for t in range(9) for _ in range(r)]
    check(r < n <= len(cols), "length")
    return [list(row) for row in zip(*cols[:n])]


def baer(m, n):
    # Remove m Baer subplanes in PG(2,9). Keep one full secant in the complement.
    plus, times, _ = arithmetic(9)

    def points(q):
        for j in range(3):
            for suffix in product(range(q), repeat=2 - j):
                yield (0,) * j + (1,) + suffix

    def project(x):
        mul = times[times[next(a for a in x if a)].index(1)]
        return tuple(mul[a] for a in x)

    first = set(points(3))
    second = {
        project((x + 3 * z, y + 3 * ((x + z) % 3), z + 3 * y)) for x, y, z in first
    }
    check(len(second) == 13 and first.isdisjoint(second), "Baer intersection")
    excluded = first if m == 1 else first | second
    if m == 3:
        third = {tuple((a % 3) + 3 * ((-(a // 3)) % 3) for a in p) for p in second}
        check(len(third) == 13 and excluded.isdisjoint(third), "conjugate intersection")
        excluded |= third
    pts = sorted(set(points(9)) - excluded)
    # The line x+y+a z = 0 meeting the omitted planes in exactly m points.
    for a in range(9):
        order = sorted(pts, key=lambda p: bool(plus[plus[p[0]][p[1]]][times[a][p[2]]]))
        if sum(not plus[plus[x][y]][times[a][z]] for x, y, z in pts) == 10 - m:
            return [list(row) for row in zip(*order[:n])]
    raise ValueError("no longest secant")


def nonary():
    times = arithmetic(9)[1]
    plus = arithmetic(9)[0]
    quad = [
        (1, x, y, plus[times[x][x]][times[5][times[y][y]]])
        for x, y in product(range(9), repeat=2)
    ]
    quad += [(0, 0, 0, 1)]
    arc = [(0, 1, t, times[t][t]) for t in range(9)] + [(0, 0, 0, 1)]
    return [list(r) for r in zip(*(quad + arc))]


def records():
    coeff = json.loads((ROOT / "coefficients.json").read_text())
    receipts = [
        json.loads(s) for s in (ROOT / "receipts.jsonl").read_text().splitlines()
    ]
    check(sorted(coeff) == sorted(r["name"] for r in receipts), "source keys")
    for r in receipts:
        digest = sha256(json.dumps(coeff[r["name"]]).encode()).hexdigest()
        check(digest == r["parsed_sha256"], "changed construction input")
    A = unpack(coeff["2-234-12"])
    H = []
    for row in A:
        for scale in [[0, 1, 2, 3], [0, 2, 3, 1]]:
            H.append(
                [
                    bit
                    for x in row
                    for bit in [
                        (scale[x] & 1),
                        (scale[x] >> 1),
                        (scale[x] & 1) ^ (scale[x] >> 1),
                    ]
                ]
            )
    yield 2, 234, 12, 111, [[0] + r[1:] for r in H]
    yield 2, 235, 12, 112, [r + [0] for r in H]
    yield 2, 235, 12, 111, [[0] + r[1:] + [0] for r in H]
    yield 2, 236, 12, 112, [r + [0, 0] for r in H]
    yield from punctures(2, unpack(coeff["2-252-12"]), 251, 252, 119)
    tails = unpack(coeff["2-179-163"])
    sidon = [[int(i == j) for j in range(163)] + r for i, r in enumerate(tails)]
    # H = [tails^T | I]. Distinct subset sums through size two exclude weights 1 to 4.
    cols = [int(row, 2) for row in coeff["2-179-163"]] + [
        1 << j for j in range(14, -1, -1)
    ]
    sums = {0, *cols} | {a ^ b for j, a in enumerate(cols) for b in cols[:j]}
    check(len(sums) == 1 + 178 + comb(178, 2), "binary syndrome collision")
    check(cols[0] ^ cols[1] ^ cols[2] ^ cols[149] ^ cols[163] == 0, "weight five")
    yield 2, 178, 163, 5, sidon
    yield 2, 179, 163, 6, [r + [sum(r) % 2] for r in sidon]

    yield from caps()
    yield from cyclic(7, coeff["7-29-23"], (23, 24))
    yield 7, 66, 4, 54, quasi(7, coeff["7-66-4"][0], 6)
    yield 7, 80, 4, 66, quasi(7, coeff["7-80-4"][0], 8)
    small, big = [quasi(7, group, 24) for group in coeff["7-73-4"]]
    check(len(reduce_rows(7, small + big)[0]) == len(big) == 4, "nested code")
    v = next(r for r in big if len(reduce_rows(7, small + [r])[0]) == 4)
    yield 7, 73, 4, 60, [r + [0] for r in small] + [v + [1]]

    yield from cyclic(8, coeff["8-37-30"], (29, 30))
    G = octary()
    yield 8, 67, 4, 56, [r[:67] for r in G]
    yield 8, 74, 4, 62, [[0] + r[1:74] for r in G]
    yield 8, 75, 4, 63, [[0] + r[1:] for r in G]
    yield 8, 76, 4, 64, [r + [0] for r in G]
    yield from punctures(8, unpack(coeff["8-85-4"]), 82, 85, 69)
    yield from punctures(8, unpack(coeff["8-94-4"]), 90, 93, 76)
    yield from punctures(8, unpack(coeff["8-101-4"]), 98, 101, 83)
    yield from punctures(8, quasi(8, coeff["8-109-4"][0], 7), 106, 111, 90)
    yield 8, 122, 4, 104, [r[:65] + r[:57] for r in G]
    yield 8, 130, 4, 111, [[0] + r[1:65] + r[:65] for r in G]

    for minimum_n, maximum_n, r in [(20, 21, 3), (29, 31, 4), (57, 61, 7), (67, 71, 8)]:
        for n in range(minimum_n, maximum_n + 1):
            yield 9, n, 2, n - r, line(n, r)
    yield from cyclic(9, coeff["9-44-37"], (37,))
    J = unpack(coeff["9-33-4"])
    yield from punctures(9, J, 31, 33, 25)
    yield from punctures(9, [r[1:] for r in J[1:]], 30, 32, 25)
    yield 9, 49, 3, 42, baer(3, 49)
    yield from punctures(9, baer(2, 62), 58, 62, 50)
    yield from punctures(9, baer(1, 72), 68, 72, 59)
    N = nonary()
    yield 9, 74, 4, 63, [[0] + r[1:74] for r in N]
    yield 9, 83, 4, 71, [[0] + r[1:83] for r in N]
    yield 9, 84, 4, 72, [r[:84] for r in N]
    yield from punctures(9, unpack(coeff["9-94-4"]), 91, 94, 78)
    yield from punctures(9, unpack(coeff["9-100-4"]), 100, 102, 86)
    yield 9, 109, 4, 94, unpack(coeff["9-109-4"])
    yield 9, 118, 4, 102, unpack(coeff["9-118-4"])


def projective_counts(q, G):
    """One word per orbit, normalized at its first nonzero message position."""
    n = len(G[0])
    times = arithmetic(q)[1]
    encode = list(range(q))
    if q == 9:
        check(2 * len(G) < 16, "nibble carry")
        encode = [x % 3 + 16 * (x // 3) for x in range(q)]
        table = bytes((x % 16) % 3 + 3 * ((x // 16) % 3) for x in range(256))
    if q == 7:
        check(6 * len(G) < 256, "byte carry")
        table = bytes(x % q for x in range(256))
    options = [
        [int.from_bytes(bytes(encode[m[x]] for x in row), "little") for m in times]
        for row in G
    ]
    count = [1] + [0] * n

    def visit(i, v):
        if i == len(G):
            b = v.to_bytes(n, "little")
            if q in (7, 9):
                b = b.translate(table)
            count[n - b.count(0)] += q - 1
            return
        for value in options[i]:
            visit(i + 1, v ^ value if q in (2, 8) else v + value)

    for i, row in enumerate(options):
        visit(i + 1, row[1])
    check(count[0] == 1 and sum(count) == q ** len(G), "orbit accounting")
    return count


def minimum(q, G):
    n = len(G[0])
    if 2 * len(G) <= n:
        counts = projective_counts(q, G)
        j = next(i for i in range(1, n + 1) if counts[i])
        return j, counts[j]
    H = kernel(q, G)
    spectrum = projective_counts(q, H)
    for j in range(1, n + 1):
        total = sum(
            a
            * sum(
                (-1) ** t * (q - 1) ** (j - t) * comb(i, t) * comb(n - i, j - t)
                for t in range(j + 1)
            )
            for i, a in enumerate(spectrum)
            if a
        )
        m, r = divmod(total, q ** len(H))
        check(r == 0 and m >= 0, "transform")
        if m:
            return j, m
    raise ValueError("empty code")


def main():
    items = []
    for q, n, k, d, G in sorted(records()):
        check(len(G) == k and all(len(row) == n for row in G), "shape")
        check(len(reduce_rows(q, G)[0]) == k, "rank")
        d0, words = minimum(q, G)
        check(d0 == d, (q, n, k, d, d0))
        print(q, n, k, d, words)
        items.append([q, n, k, d, ["".join(map(str, row)) for row in G]])
    text = json.dumps(items, indent=1) + "\n"
    if len(sys.argv) == 2:
        with Path(sys.argv[1]).open("x", encoding="ascii") as out:
            out.write(text)
    else:
        check(text == (ROOT / "core.json").read_text(), "different generators")
    print("Reconstructed", len(items), "full-rank generators")


if __name__ == "__main__":
    main()
