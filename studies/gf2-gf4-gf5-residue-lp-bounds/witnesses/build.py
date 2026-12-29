"""Reproduce explicit generator matrices and compute first nonzero coefficients."""

import json, sys
from pathlib import Path
from math import comb
from collections import Counter

ROOT = Path(__file__).resolve().parent


def check(ok, why):
    if not ok:
        raise SystemExit(str(why))


def field(q):
    global add, mul, minus
    if q == 4:
        add = [[x ^ y for y in range(4)] for x in range(4)]
        mul = [[0, 0, 0, 0], [0, 1, 2, 3], [0, 2, 3, 1], [0, 3, 1, 2]]
    elif q in (2, 5):
        add = [[(x + y) % q for y in range(q)] for x in range(q)]
        mul = [[x * y % q for y in range(q)] for x in range(q)]
    else:
        raise ValueError(q)
    minus = [r.index(0) for r in add]


def echelon(rows, order=None):
    n = len(rows[0])
    pivot = []
    rows = [list(r) for r in rows]
    for i in range(n) if order is None else order:
        t = len(pivot)
        j = next((u for u in range(t, len(rows)) if rows[u][i]), None)
        if j is None:
            continue
        rows[t], rows[j] = rows[j], rows[t]
        m = mul[mul[rows[t][i]].index(1)]
        basis = rows[t] = [m[x] for x in rows[t]]
        for j, row in enumerate(rows):
            if j != t and row[i]:
                shift = mul[minus[row[i]]]
                rows[j] = [add[x][shift[y]] for x, y in zip(row, basis)]
        pivot.append(i)
    return rows[: len(pivot)], pivot


def bch(data):
    length, d, b = data
    check((length, d, b) == (63, 42, 1), "BCH parameters")
    # F64 = F2[a]/(a^6+a+1), represented by coefficient bits.
    powers = [1]
    for _ in range(62):
        powers.append(powers[-1] * 2 ^ (67 if powers[-1] >= 32 else 0))
    check(len(set(powers)) == 63, "primitive")
    roots = sorted(
        set(range(length))
        - {(-i * j) % 63 for i in (1, 4, 16) for j in range(b, b + d - 1)}
    )
    g = [1]
    for i in roots:
        scaled = [powers[(powers.index(x) + i) % 63] if x else 0 for x in g]
        g = [x ^ y for x, y in zip([0] + g, scaled + [0])]
    return "".join(str([0, 1, powers[21], powers[42]].index(x)) for x in g)


def quasi(blocks, length):
    blocks = [list(map(int, b.ljust(length, "0"))) for b in blocks]
    for i in range(length):
        yield [x for row in blocks for x in row[-i:] + row[:-i]]


def generator(q, n, k, data):
    if q == 2:
        check(data == [129, 3, 0], "binary BCH parameters")
        # x has order 129 modulo x^14 + x^9 + x^7 + x^5 + 1.
        P = 17057
        a = 1
        for i in range(1, 130):
            a = (a << 1) ^ (P if a >= 8192 else 0)
            check((a == 1) == (i == 129), "order")
        g = list(map(int, bin(P ^ (P << 1))[:1:-1]))
        rows = [([0] * j + g + [0] * (k - j - 1))[:124] for j in range(k)]
        if n == 125:
            rows = [row + [sum(row) % 2] for row in rows]
        return rows
    if (q, n, k) == (4, 81, 5):
        return [list(map(int, row[:n])) for row in data]
    if (q, n, k) == (5, 59, 5):
        A = []
        for group in data:
            blocks = [list(map(int, s.ljust(5, "0"))) for s in group]
            for _ in range(5):
                A.append([v for b in blocks for v in b])
                blocks = [[mul[3][b[-1]]] + b[:-1] for b in blocks]
        A = echelon(A)[0]
        return [row[:59] for row in A]
    if n == 123:
        row = list(map(int, data[0]))
        rows = []
        for i in range(126):
            rows.append(row[:-1])
            row = [mul[2][row[-1]]] + row[:-1]
        M, pivot = echelon(rows, [123, 124] + list(range(123)))
        check(len(M) == 8 and pivot[:2] == [123, 124], "puncture/shorten")
        return [r[:123] for r in M[2:]]
    if n == 116:
        A = echelon(list(quasi(data, 13)))[0]
        check(len(A) == 6, "length 117")
        return [r[:-1] for r in A]
    if (n, k) == (29, 21):
        G = generator(q, 30, 22, data)
        A, piv = echelon(G, [29] + list(range(29)))
        check(piv[0] == 29, "length 29 shortening")
        return [row[:-1] for row in A[1:]]
    if n == 30:
        A = list(quasi(data[:2], 15)) + list(quasi(data[2:], 15))
        return echelon(A)[0]
    g = list(map(int, bch(data) if n == 59 else data[0]))
    check(len(g) + k - 1 == n, "degree")
    return [[0] * j + g + [0] * (k - j - 1) for j in range(k)]


def dual(n, G):
    rows, piv = echelon(G)
    check(len(G) == len(rows), "rank")
    H = []
    for i in range(n):
        if i in piv:
            continue
        v = [0] * n
        v[i] = 1
        for r, j in zip(rows, piv):
            v[j] = minus[r[i]]
        H.append(v)
    return H


def weights(q, n, G):
    # Enumerate each projective message once, normalizing its first nonzero symbol.
    B = Counter()

    def addrow(row, j):
        if j == len(G):
            B[row.count(0)] += q - 1
            return
        addrow(row, j + 1)
        for m in mul[1:]:
            addrow([add[x][m[y]] for x, y in zip(row, G[j])], j + 1)

    # Count zero positions as we descend. Shift to Hamming weights after the loop.
    for j, v in enumerate(G):
        addrow(v, j + 1)
    W = Counter({n - i: b for i, b in B.items()})
    check(not W[0] and sum(W.values()) + 1 == q ** len(G), "enumeration")
    W[0] = 1
    return W


def first(q, n, G):
    H = dual(n, G)
    if len(G) <= len(H):
        B = weights(q, n, G)
        j = min(j for j in B if j)
        return j, B[j]
    B = weights(q, n, H)
    for i in range(1, n + 1):
        z = sum(
            b
            * sum(
                (-1) ** t * (q - 1) ** (i - t) * comb(w, t) * comb(n - w, i - t)
                for t in range(i + 1)
            )
            for w, b in B.items()
        )
        check(z >= 0 and z % q ** len(H) == 0, "transform")
        if z:
            return i, z // q ** len(H)
    raise SystemExit("no positive coefficient")


def main():
    co = json.loads((ROOT / "coefficients.json").read_text())
    result = []
    for q, n, k, d in [
        (2, 124, 110, 5),
        (2, 125, 110, 6),
        (4, 28, 21, 5),
        (4, 29, 21, 6),
        (4, 29, 22, 5),
        (4, 30, 22, 6),
        (4, 59, 51, 5),
        (4, 81, 5, 58),
        (4, 116, 6, 83),
        (4, 119, 110, 5),
        (4, 120, 111, 5),
        (5, 59, 5, 44),
        (5, 98, 90, 5),
        (5, 123, 6, 94),
    ]:
        field(q)
        G = generator(q, n, k, co[f"{q}-{n}-{k}"])
        check(len(G) == k and all(len(x) == n for x in G), (q, n, k, len(G)))
        minimum, multiplicity = first(q, n, G)
        print(q, n, k, minimum, multiplicity, flush=True)
        check(minimum == d, "distance")
        result.append([q, n, k, minimum, ["".join(map(str, row)) for row in G]])
    blob = json.dumps(result, indent=1) + "\n"
    if len(sys.argv) == 1:
        check((ROOT / "core.json").read_text() == blob, "witness mismatch")
    else:
        with Path(sys.argv[1]).open("x") as f:
            f.write(blob)


if __name__ == "__main__":
    main()
