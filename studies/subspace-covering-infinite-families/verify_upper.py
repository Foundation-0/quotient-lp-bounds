"""Self-contained checks for the covering comparators and constructive trials."""

from pathlib import Path
from itertools import combinations, product
from collections import Counter
from functools import lru_cache
from io import StringIO
import csv
import json
import runpy

ROOT = Path(__file__).resolve().parent
CERT = ROOT / "certificates/upper"
TABLE = ROOT / "results/covering_upper.csv"


def check(ok, detail):
    if not ok:
        raise ValueError(detail)


def blocked(fn, *args):
    try:
        fn(*args)
    except ValueError:
        return 1
    raise ValueError("accepted a false covering claim")


def add(q, x, y):
    if q == 2:
        return x ^ y
    s, p = 0, 1
    while x or y:
        s += ((x + y) % 3) * p
        x //= 3
        y //= 3
        p *= 3
    return s


def rank(q, cols, m):
    basis = {}
    for x in cols:
        row = [x // (q**i) % q for i in range(m)]
        for i in range(m):
            v = row[i]
            if v:
                if i not in basis:
                    basis[i] = [(y * pow(v, -1, q)) % q for y in row]
                    break
                row = [(a - v * b) % q for a, b in zip(row, basis[i])]
    return len(basis)


@lru_cache(maxsize=128)
def errors(q, H, r):
    # Select different coordinates, with all nonzero error symbols.
    out = {0}
    for weight in range(1, r + 1):
        for cols in combinations(H, weight):
            for symbols in product(range(1, q), repeat=weight):
                x = 0
                for z, u in zip(cols, symbols):
                    for _ in range(u):
                        x = add(q, x, z)
                out.add(x)
    return out


def verify_map(q, H, r, m, S, misses):
    check(q in (2, 3) and 1 <= r <= 4 and 0 < m <= len(H), "invalid dimension")
    check(all(type(x) is int and 0 <= x < q**m for x in H + S), "syndrome range")
    check(S and len(set(S)) == len(S), "repeated syndrome")
    check(rank(q, H, m) == m, "rank defect")
    E = errors(q, tuple(H), r)
    reached = {add(q, x, y) for x in S for y in E}
    size = q ** (len(H) - m)
    check(type(misses) is int and misses == (q**m - len(reached)) * size, "miss count")
    return len(S) * size


def tabu(t, params):
    q, n, r, d, c, seed, steps, repeats, *cols = params
    check((q, n, r, cols) == (t["q"], t["n"], t["R"], t["columns"]), "tabu parameters")
    check(d == len(cols) and c == len(t["centers"]) and min(seed, steps, repeats) > 0, "tabu sizes")
    H = [q**j for j in range(n - d)] + cols
    return verify_map(q, H, r, n - d, t["centers"], t["misses"])


def overlap(t):
    # Puncture each code at its last coordinate. Profile entries measure
    # distance in the remaining coordinates conditional on the erased bit.
    words, H = t["seed"], t["H"]
    check(len(set(words)) == len(words) == 704 and all(0 <= x < 8192 for x in words), "orbit")
    check(len(H) == 23 and all(0 <= x < 2048 for x in H) and rank(2, H, 11) == 11, "Golay")

    def bfs(starts, columns, N):
        dist = [-1] * N
        queue = list(starts)
        for x in queue:
            dist[x] = 0
        for x in queue:
            for c in columns:
                z = x ^ c
                if dist[z] == -1:
                    dist[z] = dist[x] + 1
                    queue.append(z)
        check(min(dist) >= 0, "incomplete puncturing")
        return dist

    L = set(
        zip(
            *(
                bfs([x % 4096 for x in words if x // 4096 == b], [1 << j for j in range(12)], 4096)
                for b in range(2)
            )
        )
    )
    dist = bfs([0], H[:-1], 2048)
    R = {(dist[x], dist[x ^ H[-1]]) for x in range(2048)}
    check(rank(2, H[:-1], 11) == 11, "unbalanced last bit")
    worst = max(
        min(x[b] + y[b] + int(a != b) for b in range(2)) for x, y, a in product(L, R, range(2))
    )
    check(worst == 4, "bad amalgamation")
    return len(words) * 2 ** (22 - 11)


def table_text(rows):
    f = StringIO()
    csv.writer(f, lineterminator="\n").writerows(rows)
    return f.getvalue()


def benchmarks():
    script = runpy.run_path(str(ROOT / "search/upper_benchmarks.py"))
    rows = list(script["rows"]())
    check(len(rows) == 153 and len({tuple(row[:3]) for row in rows}) == 153, "comparator coverage")
    check(
        (ROOT / "results/covering_comparators.csv").read_text()
        == table_text([script["FIELDS"], *rows]),
        "comparator mismatch",
    )
    return {tuple(x[:3]): (x[7], x[8]) for x in rows}


def derive():
    prior = benchmarks()
    trials = [json.loads(line) for line in (CERT / "tabu.jsonl").read_text().splitlines()]
    params = [
        [int(x) for x in line.split()]
        for line in (ROOT / "search/upper_trials.txt").read_text().splitlines()
    ]
    families = json.loads((CERT / "syndrome.json").read_text())
    joined = json.loads((CERT / "amalgam.json").read_text())
    variants = 0
    rows = []

    def record(key, size, misses, kind, witness):
        low, high = prior[key]
        check(0 < size <= key[0] ** key[1], "invalid size")
        if not misses:
            check(low <= size, "violates reference lower bound")
        state = (
            "MISS" if misses else ("N0" if size == high else "WEAKER" if size > high else "REVIEW")
        )
        rows.append([*key, kind, witness, size, misses, high, state])

    for i, (t, p) in enumerate(zip(trials, params, strict=True), 1):
        size = tabu(t, p)
        variants += blocked(tabu, {**t, "misses": t["misses"] + 1}, p)
        record(tuple(p[:3]), size, t["misses"], "tabu", i)
    for i, f in enumerate(families, 1):
        q, m, r, H, S = f["q"], f["rank"], f["R"], f["H"], f["S"]
        size = verify_map(q, H, r, m, S, 0)
        variants += blocked(verify_map, q, [0] * len(H), r, m, S, 0)
        check(len(H) <= f["nmax"], "empty family")
        for n in range(len(H), f["nmax"] + 1):
            record((q, n, r), size * q ** (n - len(H)), 0, f["method"], i)
    size = overlap(joined)
    variants += blocked(overlap, {**joined, "seed": joined["seed"][:-1]})
    for n in (35, 36):
        record((2, n, 4), size * 2 ** (n - 35), 0, "OW + Golay", 1)
    # The ternary Golay code and each smaller factor have already been checked.
    check(
        any(
            f["q"] == 3 and len(f["H"]) == 11 and f["R"] == 2 and f["rank"] == 5 and f["S"] == [0]
            for f in families
        ),
        "missing Golay factor",
    )
    for i, t in enumerate(trials, 1):
        if t["q"] == 3 and t["n"] in (6, 7) and t["R"] == 1 and t["misses"] == 0:
            record(
                (3, t["n"] + 11, 3),
                729 * len(t["centers"]) * 3 ** len(t["columns"]),
                0,
                "tabu times Golay",
                i,
            )
    covered = {tuple(row[:3]) for row in rows if not row[6]}
    check(covered == {k for k in prior if k[0] != 4}, "missing cover")
    tied = {tuple(row[:3]) for row in rows if row[-1] == "N0"}
    stats = Counter(row[-1] for row in rows)
    output = table_text(
        [["q", "n", "R", "method", "witness", "size", "misses", "comparator_U", "status"], *rows]
    )
    log = (
        f"comparators={len(prior)} upper cells={len(covered)} ties={len(tied)} "
        f"trials={len(trials)} unsuccessful={stats['MISS']} review={stats['REVIEW']} mutations={variants}"
    )
    return output, log


def main():
    output, log = derive()
    check(TABLE.read_text() == output, "incorrect upper CSV")
    print(log)


if __name__ == "__main__":
    main()
