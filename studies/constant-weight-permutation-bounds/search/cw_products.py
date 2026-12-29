"""Three products with a reserved pair, from the root of the submission.

The digit strings in cw_inputs.json are the numerical colorings published
by Brouwer. Positions in each string follow increasing mask order.
"""

from collections import defaultdict
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
COLORS = json.loads((ROOT / "prior_art/cw_inputs.json").read_text())["colorings"]


def partition(key):
    n, w = map(int, key.split("-")[0].split("."))
    masks = [x for x in range(1 << n) if x.bit_count() == w]
    classes = defaultdict(list)
    for color, word in zip(COLORS[key], masks, strict=True):
        classes[color].append(word)
    return sorted(classes.values(), key=lambda row: -len(row))


def mask(points):
    return sum(1 << i for i in points)


def triples(extend):
    core = [
        (1, 2, 4),
        (3, 6, 7),
        (0, 4, 6),
        (0, 7, 8),
        (1, 5, 6),
        (1, 3, 8),
        (0, 2, 3),
        (4, 5, 8),
        (2, 5, 7),
    ]
    core += [pair + (9,) for pair in [(0, 1), (2, 6), (3, 5), (4, 7)]]
    if extend:
        core += [pair + (10,) for pair in [(0, 5), (1, 7), (3, 4), (6, 8)]]
    return [[mask((x + t) % 9 if x < 9 else x for x in row) for row in core] for t in range(9)]


def factors(n):
    return [
        [mask((i, n - 1))]
        + [mask(((i + j) % (n - 1), (i - j) % (n - 1))) for j in range(1, n // 2)]
        for i in range(n - 1)
    ]


def complement(rows, n):
    return [[((1 << n) - 1) ^ v for v in row] for row in rows]


def save(left, right, layers):
    words = [
        x | (y << left)
        for first, second in layers
        for a, b in zip(first, second)
        for x in a
        for y in b
    ]
    n = left + right
    obj = dict(family="cw", n=n, d=4, w=9, size=len(words), words=words)
    (ROOT / f"witnesses/cw_{n}_4_9.json").write_text(json.dumps(obj, separators=(",", ":")) + "\n")


def special_triples():
    # On points 0..9, the ten triples and two matchings use disjoint
    # pairs. In each matching the edge containing 9 and the four
    # different cyclic lengths guarantee disjoint shifts.
    base = [
        (3, 4, 5),
        (0, 2, 3),
        (2, 6, 8),
        (0, 4, 7),
        (1, 6, 7),
        (0, 5, 8),
        (1, 3, 8),
        (5, 6, 9),
        (2, 7, 9),
        (1, 4, 9),
    ]
    base += [p + (10,) for p in [(0, 9), (1, 2), (3, 6), (4, 8), (5, 7)]]
    base += [p + (11,) for p in [(0, 1), (2, 5), (3, 7), (4, 6), (8, 9)]]
    return [[mask((x + t) % 9 if x < 9 else x for x in row) for row in base] for t in range(9)]


if __name__ == "__main__":
    singles = [[1 << i] for i in range(9)]
    special = [[(1 << 9) + (1 << 10)]]
    a = partition("10.4-a")
    b = partition("11.4-t")
    c = partition("11.5-e")
    save(
        10,
        11,
        [
            ([[0]], complement(factors(10), 11)),
            (factors(10), complement(b, 11)),
            (a, c),
            (complement(a, 10), triples(True)),
            (complement(triples(False), 10), special),
            (complement(factors(10), 10), singles),
        ],
    )
    e = partition("12.4-ap")
    save(
        11,
        12,
        [
            (singles, complement(e, 12)),
            (special, complement(partition("12.5-nb"), 12)),
            (triples(True), partition("12.6-j")),
            (c, e),
            (complement(partition("11.4-o"), 11), factors(12)),
            (complement(factors(10), 11), [[0]]),
        ],
    )

    right_triples = special_triples()
    a = partition("12.4-bt")
    b = partition("12.5-nb")
    # Align the 80-word layer with unused words from the last color.
    # The permutation maps the original coordinates to the labels used
    # by the weight-five code. Apply its inverse before complementing.
    perm = (10, 1, 5, 6, 3, 4, 8, 2, 0, 11, 7, 9)
    moved = [mask(i for i in range(12) if x >> perm[i] & 1) for x in b[0]]
    spare = [x for x in a[10] if all(x & y != x for y in moved)]
    save(
        12,
        12,
        [
            ([[0]], complement(right_triples, 12)),
            (factors(12), complement(partition("12.5-ak"), 12)),
            (a, b),
            (partition("12.6-j"), right_triples),
            (complement([moved], 12), [[(1 << 10) + (1 << 11)]]),
            (complement([spare], 12), [[1 << 10]]),
            (complement(a, 12), [[1 << i] for i in range(10)]),
        ],
    )
