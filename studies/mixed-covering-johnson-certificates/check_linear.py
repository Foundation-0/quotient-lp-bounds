"""Small-field exact checks, independent of the compiled searches."""
import itertools
import json
from math import comb
from pathlib import Path
import re

BASE = Path(__file__).resolve().parent
FOLDER = BASE / "linear"
SRC = BASE / "sources"


def require(condition, description):
    if not condition:
        raise ValueError(description)


def no_real(token):
    raise ValueError("noninteger number")


def data(record):
    return json.loads(record, parse_float=no_real, parse_constant=no_real)


def mul16(x, y):
    t = ((x if y & 1 else 0) ^ (2*x if y & 2 else 0)
         ^ (4*x if y & 4 else 0) ^ (8*x if y & 8 else 0))
    while t >= 16:
        t ^= 19 << (t.bit_length() - 5)
    return t


M = [[mul16(x, y) for y in range(16)] for x in range(16)]
INV = [0] + [row.index(1) for row in M[1:]]
BAR = [mul16(mul16(x, x), mul16(x, x)) for x in range(16)]


def rank16(vectors):
    pivots = {}
    for v in vectors:
        for i in range(len(v)):
            h = v[i]
            if h:
                if i not in pivots:
                    row = M[INV[h]]
                    pivots[i] = [row[x] for x in v]
                    break
                row = M[h]
                v = [x ^ row[y] for x, y in zip(v, pivots[i])]
    return len(pivots)


def quantum(record):
    G, n, k = record["G"], record["n"], record["k"]
    require((record["q"], k, record["d"]) == (4, n-10, 5), "quantum parameters")
    require(len(G) == 5 and all(len(v) == n for v in G), "quantum shape")
    require(all(type(a) is int and 0 <= a < 16 for v in G for a in v), "field")
    require(rank16(G) == 5, "quantum rank")
    for v in G:
        for w in G:
            h = 0
            for a, b in zip(v, w):
                h ^= M[a][BAR[b]]
            require(not h, "nonzero Hermitian Gram entry")
    cols = list(zip(*G))
    count = 0
    for sub in itertools.combinations(cols, 4):
        require(rank16(sub) == 4, "dependent four columns")
        count += 1
    require(count == comb(n, 4), "coverage of supports")
    for support in itertools.combinations(range(n), 5):
        if (rank16(cols[i] for i in support) == 4 and
                rank16(cols[i] for i in range(n) if i not in support) == 5):
            return [count, list(support)]
    raise ValueError("no logical of weight five")


if __name__ == "__main__":
    for line in (FOLDER / "quantum.jsonl").read_text().splitlines():
        u = data(line)
        print(u["n"], quantum(u))
