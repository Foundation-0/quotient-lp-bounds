"""Generate high-dimensional constructions. Run next to orbit.c."""

import ast
from fractions import Fraction
from itertools import combinations, product
from random import Random
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

src = Path("sources")


def save(name, items):
    rows = [json.dumps(x, separators=(",", ":")) for x in items]
    Path(name + ".json").write_text("[\n" + ",\n".join(rows) + "\n]\n")


def bits(mask, n):
    return [i for i in range(n) if mask >> i & 1]


def published(n, name):
    rows = (src / name).read_text().splitlines()
    if rows[0] == "$BASE=16":
        return [bits(int(s, 16), n) for s in rows[1:]]
    if n == 33:
        if rows.pop(0) != "$EXEC cycle 1 8 8 8 8":
            raise ValueError("cyclic header")
        return [
            list(b)
            for b in sorted(
                {
                    tuple(
                        sorted(
                            0 if i == 0 else i - (i - 1) % 8 + (i - 1 + j) % 8
                            for i in bits(int(s[::-1], 2), 33)
                        )
                    )
                    for s in rows
                    for j in range(8)
                }
            )
        ]
    return [bits(int(s[::-1], 2), n) for s in rows if not s.startswith("#")]


def develop(m, starts):
    return [sorted(x - x % m + (x + t) % m for x in row) for row in starts for t in range(m)]


def orbit(exe, m, types):
    data = subprocess.check_output([str(exe), str(m), *types.split()], text=True)
    return develop(m, [list(map(int, s.split())) for s in data.splitlines()])


def add3(x, y):
    return sum(((x // j + y // j) % 3) * j for j in (1, 3, 9))


def resolvable():
    rows = []
    for i in range(9):
        rows.append([i, i + 9, i + 18, 27, i + 28])
        for row in [[3, 4, 6, 17], [2, 16, 19, 23]]:
            for j in [0, 9, 18]:
                rows.append([add3(x, i + j) for x in row] + [i + 28])
    return rows + [[28, 29, 30, 31, 32], [28, 33, 34, 35, 36]]


def pack35():
    # Four cycles of length eight and three fixed points. The blocks
    # containing a fixed point partition the 32 moving points.
    prescribed = [(32, [[0, 4, 25, 29], [8, 12, 17, 21]]), (33, [[0, 8, 16, 24]])]
    initial = []
    for fixed, starts in prescribed:
        initial.extend([*t, fixed] for t in sorted(set(map(tuple, develop(8, starts)))))
    patterns = [(0, 1, 1, 3), (1, 0, 3, 1), (1, 3, 0, 1), (3, 1, 1, 0), (1, 1, 1, 1)]

    # Each slot is the unordered pair of tracks with the cyclic
    # difference between the entries. Antipodes require shorter orbits.
    def slot(x, y):
        i, j = x // 8, y // 8
        h = (y - x) % 8
        return i, j, min(h, 8 - h) if i == j else h

    taken = {slot(x, y) for B in initial for x, y in combinations(B[:-1], 2)}
    options = []
    for row in patterns:
        choices = {}
        for parts in product(*(combinations(range(8), k) for k in row)):
            u = tuple(i * 8 + j for i, t in enumerate(parts) for j in t)
            if u[0] % 8:
                continue
            slots = frozenset(slot(x, y) for x, y in combinations(u, 2))
            if (
                len(slots) == len(u) * (len(u) - 1) // 2
                and not slots & taken
                and all(i != j or h != 4 for i, j, h in slots)
            ):
                choices.setdefault(slots, u)
        options.append(choices)

    def find(todo, rows):
        if not todo:
            return rows
        i = min(todo, key=lambda j: len(todo[j]))
        for used, u in todo[i].items():
            new = {
                j: {s: w for s, w in v.items() if not s & used}
                for j, v in todo.items()
                if i != j
            }
            answer = find(new, {**rows, i: u})
            if answer:
                return answer

    rows = find(dict(enumerate(options)), {})
    return (
        initial
        + develop(8, [rows[j] for j in range(4)])
        + [[*B, 34] for B in develop(8, [rows[4]])]
    )


def packs(exe):
    b = {33: published(33, "i33.5"), 34: published(34, "a34.8.5.52")}
    b[35] = pack35()
    b[37] = resolvable()
    b[36] = [s for s in b[37] if 36 not in s]
    for n, count in [(38, 67), (39, 70), (46, 101), (47, 103), (48, 105)]:
        b[n] = published(n, f"a{n}.8.5.{count}H")
    b[41] = develop(41, [[0, 18, 30, 31, 34], [0, 19, 24, 33, 39]])
    b[40] = [s for s in b[41] if 40 not in s]
    b[42] = orbit(exe, 21, "14 41 23 32")
    b[43] = develop(43, [[0, 24, 36, 40, 42], [0, 11, 21, 26, 34]])
    b[44] = develop(44, [[0, 25, 37, 41, 42], [0, 11, 21, 29, 35]])
    data = re.findall(r"blocks := (\[.*?\] \])", (src / "steiner.des").read_text(), re.S)
    b[45] = [[x - 1 for x in row] for row in ast.literal_eval(data[1])]
    records = []
    for n in range(33, 49):
        rows = sorted(map(sorted, b[n]))
        incidence = {tuple(pair) for s in rows for pair in combinations(s, 2)}
        if (
            any(len(s) != 5 or len(set(s)) != 5 for s in rows)
            or set().union(*map(set, rows)) != set(range(n))
            or len(incidence) != 10 * len(rows)
        ):
            raise ValueError(("packing", n))
        print("blocks", n, len(rows), 16 * len(rows))
        records.append(dict(d=n, N=16 * len(rows), blocks=rows))
    save("packs", records)
    return b


def span(rows):
    words = [0]
    for r in rows:
        words.extend([x ^ r for x in words])
    return words


def nullspace(rows):
    pivots = {}
    for v in rows:
        while v:
            p = v & -v
            if p in pivots:
                v ^= pivots[p]
            else:
                pivots[p] = v
                break
    basis = []
    for i in range(45):
        v = 1 << i
        if v in pivots:
            continue
        for p, r in sorted(pivots.items(), reverse=True):
            if (v & r).bit_count() % 2:
                v ^= p
        basis.append(v)
    return basis


def dense_code(blocks):
    words = span(nullspace(blocks))
    rand = Random(9)
    for attempt in range(100):
        subspace = [0]
        for _ in range(5):
            choices = [x for x in words if all((x ^ y).bit_count() >= 20 for y in subspace)]
            if not choices:
                break
            a = rand.choice(choices)
            subspace += [a ^ y for y in subspace]
        if len(subspace) == 32:
            for x in words:
                if all((x ^ y).bit_count() >= 16 for y in subspace):
                    return subspace, x
    raise ValueError("no compatible coset")


def splice(b):
    blocks = [sum(1 << i for i in s) for s in b[45]]
    kernel, coset = dense_code(blocks)
    records = []
    for n in (45, 46):
        templates = [(x, [] if n == 45 else [2]) for x in kernel]
        if n == 46:
            templates.extend((x ^ coset, [-2]) for x in kernel)
        vectors = [(x ^ ((1 << 45) - 1), t) for x, t in templates]
        if any((x & m).bit_count() % 2 != 1 for x, t in vectors for m in blocks):
            raise ValueError("splice")
        R = 45 if n == 45 else 49
        if (
            max(
                45 - 2 * (x ^ y).bit_count() + sum(a * b for a, b in zip(t, u))
                for (x, t), (y, u) in combinations(vectors, 2)
            )
            * 5
            > R
        ):
            raise ValueError("dense shell")
        records.append(
            dict(
                d=n,
                N=16 * len(blocks) + len(vectors),
                words=[x for x, t in vectors],
                tail=[t for x, t in vectors],
            )
        )
        print("splice", n, len(vectors), records[-1]["N"])
    save("splice", records)


def mult(x, y):
    v = 0
    while y:
        if y & 1:
            v ^= x
        y >>= 1
        x = (x << 1) ^ (37 if x & 16 else 0)
    return v


def bch():
    rows = [(1 << 32) - 1]
    for j in range(5):
        rows.append(sum(((i >> j) & 1) << i for i in range(32)))
    for j in range(4):
        q = sum(((mult(mult(i, i), i) >> j) & 1) << i for i in range(32))
        r = sum((1 if j == 3 else (i >> j) & 1) << i for i in range(8))
        rows.append(q | (r << 32))
    return rows


def qc(m, exponents):
    return [
        sum(1 << (m * j + (i + k) % m) for j, p in enumerate(exponents) for i in p)
        for k in range(10)
    ]


def matrix(name):
    f = (src / name).read_text()
    return [
        int("".join(re.findall("[01]", row))[::-1], 2)
        for row in re.findall(r"^\[ [01](?:, [01])+ \]$", f, re.M)
    ]


def extend(rows, d):
    return [x | ((x.bit_count() % 2) << d) for x in rows]


def puncture(rows):
    return [x >> 1 for x in rows]


def shorten(rows):
    z = next(x for x in rows if x & 1)
    return puncture([x ^ z if x & 1 else x for x in rows if x != z])


def binary():
    cases = {}

    def put(rows, n):
        key = n, len(rows)
        if len(set(span(rows))) != 1 << len(rows):
            raise ValueError(("rank", key))
        if max(rows) >= 1 << n:
            raise ValueError(("width", key))
        if (
            len({sum(((x >> j) & 1) << i for i, x in enumerate(rows)) for j in range(n)} - {0})
            != n
        ):
            raise ValueError(("columns", key))
        cases[key] = rows

    g = matrix("g36-8.html")
    put(g, 36)
    put(puncture(g), 35)
    put(shorten(g), 35)
    g = extend(matrix("g37-8.html"), 37)
    put(g, 38)
    put(puncture(g), 37)
    put(shorten(g), 37)
    g = bch()
    put(g, 40)
    put(shorten(g), 39)
    put([x | ((i < 2) << 40) for i, x in enumerate(g)], 41)
    put(matrix("g42-8.html"), 42)
    g = matrix("g43-9.html")
    put(g, 43)
    put(puncture(g), 42)
    g = matrix("g46.html")
    put(g, 46)
    put(puncture(g), 45)
    put(puncture(puncture(g)), 44)
    put(shorten(g), 45)
    put(puncture(shorten(g)), 44)
    g = qc(15, [[14, 12, 10, 0], [14, 11, 9, 8, 6, 2], [14, 11, 9, 6, 5, 2, 1, 0]])
    put(g, 45)
    g = qc(
        12,
        [
            [8, 5, 4, 3, 2, 0],
            [11, 10, 9, 8, 6, 5, 3, 2],
            [5, 4, 3, 0],
            [11, 10, 9, 8, 7, 6, 5, 3, 2, 1],
        ],
    )
    put(g, 48)
    put(puncture(g), 47)
    put(puncture(puncture(g)), 46)
    records = []
    for (n, k), g in sorted(cases.items()):
        h = min(x.bit_count() for x in span(g)[1:])
        threshold = {
            128: 85745158769,
            256: 145269817711,
            512: 194418262169,
            1024: 225806451613,
        }[1 << k]
        if (n - 2 * h) * 10**12 <= (threshold - 1) * n:
            records.append(dict(d=n, N=1 << k, rows=g, distance=h))
            print("binary", n, 1 << k, h, Fraction(n - 2 * h, n))
    save("binary", records)


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "orbit"
        subprocess.run(
            ["cc", "-O3", "-std=c11", "-march=native", "-o", path, "orbit.c"], check=True
        )
        splice(packs(path))
    binary()
