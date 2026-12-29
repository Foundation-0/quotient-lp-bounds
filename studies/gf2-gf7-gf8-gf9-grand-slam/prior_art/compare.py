"""Rebuild the dimension comparisons from the archived supplemental tables."""

import csv, hashlib, json, pathlib, re, sys
from collections import Counter

root = pathlib.Path(__file__).resolve().parent
snapshots = root / "snapshots"


def load_archive():
    tables = {}
    receipts = {}
    for s in (snapshots / "receipts.jsonl").read_text().splitlines():
        info = json.loads(s)
        name = info["name"]
        if (
            name in receipts
            or not re.fullmatch(r"[a-f0-9]{64}", info["raw_sha256"])
            or not info["utc"].endswith("+00:00")
            or info["raw_bytes"] <= 0
        ):
            raise ValueError("invalid receipt " + name)
        receipts[name] = info
    for line in (snapshots / "tables.jsonl").read_text().splitlines():
        name, rows = json.loads(line)
        if name in tables or name not in receipts:
            raise ValueError("invalid table " + name)
        info = receipts[name]
        data = "".join(",".join(map(str, r)) + "\n" for r in rows).encode("ascii")
        if (
            hashlib.sha256(data).hexdigest() != info["parsed_sha256"]
            or len(rows) != info["rows"]
            or not all(type(x) is int for r in rows for x in r)
        ):
            raise ValueError("table mismatch " + name)
        tables[name] = rows
    if set(tables) != set(receipts) or len(tables) != 54:
        raise ValueError("missing table or receipt")
    return tables


ARCHIVE = load_archive()


def load(pattern):
    from fnmatch import fnmatchcase

    names = [t for t in ARCHIVE if fnmatchcase(t, pattern)]
    if not names:
        raise ValueError("missing snapshot " + pattern)
    for name in names:
        yield from ARCHIVE[name]


def invert(triples, N):
    limits = {(n, k): u for n, k, u in triples}
    if len(limits) != N * (N + 1) // 2:
        raise ValueError("distance table incomplete")
    return {
        (n, d): max(k for k in range(1, n + 1) if limits[n, k] >= d)
        for n in range(1, N + 1)
        for d in range(1, n + 1)
    }


def propagate(q, start):
    """Close on elementary operations using only the prior tables."""
    U = dict(start)
    causes = Counter()
    while True:
        changes = 0
        for n, d in sorted(U):
            k = U[n, d]
            candidates = [
                (U.get((n + 1, d), n), "pad"),
                (U.get((n - 1, d), 0) + 1, "shorten"),
                (U.get((n, d - 1), n), "distance"),
                (U.get((n - 1, d - 1), n), "puncture"),
                (U.get((n - d, (d + q - 1) // q), 0) + 1, "residual"),
            ]
            if q == 2 and d % 2:
                candidates.append((U.get((n + 1, d + 1), n), "parity"))
            if k < n:
                # Some dual word is supported within a set of j positions.
                j = max(t for t in range(1, n + 1) if U[n, t] >= n - k)
                if j <= k and U.get((n - j, d), 0) < k - j + 1:
                    candidates.append((k - 1, "Y1"))
            value, why = min(candidates)
            if value < k:
                U[n, d] = value
                causes[why] += 1
                changes += 1
        if not changes:
            break
    print(q, "Elementary operations", sorted(causes.items()))
    return {p: v for p, v in U.items() if v < start[p]}


def exclusion_table(q, N, grass, *patterns):
    limits = {}
    for pattern in patterns:
        for field, n, k, d in load(pattern):
            if field == q and d <= N:
                pt = min(N, n), d
                limits[pt] = min(limits.get(pt, N), k - 1)
    # Close each source under puncture, padding and shortening, including
    # restrictions with length beyond the target range.
    for d in range(1, N + 1):
        for n in range(d, N + 1):
            limits[n, d] = min(
                limits.get((n, d), N),
                limits.get((n - 1, d), N) + 1,
                limits.get((n - 1, d - 1), N),
            )
        for n in range(N - 1, d - 1, -1):
            limits[n, d] = min(limits[n, d], limits[n + 1, d])
    return {p: v for p, v in limits.items() if v < grass[p]}


def grids(q, N):
    with (root.parent / "data" / f"gf{q}.csv").open() as stream:
        rows = [tuple(map(int, r)) for r in list(csv.reader(stream))[1:]]
    return [invert([(n, k, row[i]) for n, k, *row in rows], N) for i in (0, 1)]


def levenshtein(q, n, d):
    """Equations (4)–(6) and (11) of arXiv:1510.03406v1.
    The interval endpoints interlace. Stop at degree n.
    A threshold not handled here just returns the trivial ceiling.
    """
    if n < 3 or d <= 2:
        return n

    def column(length, x):
        prev, cur = 0, 1
        yield cur
        for j in range(length):
            prev, cur = (
                cur,
                (
                    ((q - 1) * length - q * x - (q - 2) * j) * cur
                    - (q - 1) * (length - j + 1) * prev
                )
                // (j + 1),
            )
            yield cur

    adjacent = [column(n - 1 - b, d - 1) for b in (0, 1)]
    ordinary = [column(n - b, d) for b in (0, 1)]
    last = [next(c) for c in adjacent]
    for c in ordinary:
        next(c)
    mult = [1, 1]
    volume = [0, 0]
    for i in range(1, (n + 1) // 2 + 1):
        for b in (0, 1):
            if 2 * i - 1 + b > n or i > n - 1 - b:
                continue
            h = next(adjacent[b])
            t = next(ordinary[b])
            volume[b] += mult[b]
            mult[b] = mult[b] * (q - 1) * (n - b + 1 - i) // i
            if h <= 0:
                if t >= 0 or last[b] <= 0:
                    raise ValueError(("Levenshtein interval", q, n, d, i, b))
                # Multiplying through by -t makes the denominator positive.
                total = q**b * (volume[b] * (-t) + mult[b] * last[b]) // (-t)
                if q == 2:
                    return total.bit_length() - 1
                k = 0
                while q ** (k + 1) <= total:
                    k += 1
                return k
            last[b] = h
    return n


def check_levenshtein():
    """Cross-check eq. (11) with the polynomial of eq. (10) at small lengths."""
    from math import comb, lcm
    from fractions import Fraction

    count = 0
    for q in (2, 7, 8, 9):

        def K(m, i, x):
            return sum(
                (-1) ** j * (q - 1) ** (i - j) * comb(x, j) * comb(m - x, i - j)
                for j in range(i + 1)
            )

        for n in range(3, 13):
            for d in range(3, n + 1):
                p = next(
                    (
                        (k, b)
                        for k in range(1, n)
                        for b in (0, 1)
                        if 2 * k - 1 + b <= n
                        and k <= n - 1 - b
                        and K(n - 1 - b, k, d - 1) <= 0
                    ),
                    None,
                )
                if p is None:
                    continue
                k, b = p
                m = n - 1 - b
                co = [Fraction(K(m, i, d - 1), K(m, i, 0)) for i in range(k)]
                den = lcm(*(x.denominator for x in co))
                coeff = [int(den * x) for x in co]

                def potential(x):
                    if b and x == n:
                        return 0
                    # K_i(x-1;m)=sum_{j<=i}K_j(x;m+1)
                    total = 0
                    s = 0
                    for i, c in enumerate(coeff):
                        s += K(m + 1, i, x)
                        total += s * c
                    return (d - x) * (n - x) ** b * total**2

                f = [potential(x) for x in range(n + 1)]
                transform = [
                    sum(c * K(n, i, x) for i, c in enumerate(f)) for x in range(n + 1)
                ]
                if transform[0] <= 0 or min(transform) < 0 or max(f[d:]) > 0:
                    raise ValueError(("Levenshtein polynomial", q, n, d))
                bound = q**n * f[0] // transform[0]
                u = levenshtein(q, n, d)
                if not q**u <= bound < q ** (u + 1):
                    raise ValueError(("Levenshtein threshold", q, n, d, u, bound))
                count += 1
    print("Levenshtein polynomial checks", count)


def sources(q, N, grass):
    rows = list(load(f"mint{q}_*"))
    mint = {(n, d): v for n, d, v in rows}
    if not (set(mint) == set(grass) and len(rows) == len(grass)):
        raise ValueError(("MinT coverage", q, len(rows), len(mint), len(grass)))
    tables = {
        "MinT": mint,
        "Sambale": invert(load(f"sambale{q}"), 128 if q == 2 else 32),
    }
    patterns = {
        "SambaleExtra": ["extended", "sweep", "dual", "large"],
        "VerifyHash": ["verifyhash*"],
        "Feulner": ["feulner"],
    }
    if q == 2:
        patterns.update(
            Grauman=["grauman"],
            Thornburgh=["thornburgh"],
            Gokdemir=["gokdemir"],
            Door44=["door44"],
        )
    else:
        patterns.update(Maruta=["maruta3", f"maruta4_{q}"], Ball=["ball"], Cap=["edel"])
    for source, pats in patterns.items():
        tables[source] = exclusion_table(q, N, grass, *pats)
    lev = {(n, d): levenshtein(q, n, d) for n, d in grass}
    if q == 2:
        # The last odd-distance row can still use one external parity bit.
        for d in range(1, N + 1, 2):
            lev[N, d] = min(lev[N, d], levenshtein(q, N + 1, d + 1))
    tables["Levenshtein"] = lev
    best = dict(grass)
    for table in tables.values():
        for p, v in table.items():
            best[p] = min(best[p], v)
    tables["Derived"] = propagate(q, best)
    return tables


def comparisons(fields):
    yield "q,n,d,upper,source"
    for q in fields:
        N = {2: 256, 7: 100, 8: 130, 9: 130}[q]
        lo, grass = grids(q, N)
        tables = sources(q, N, grass)
        stats = Counter()
        for (n, d), u in grass.items():
            if q == 2 and n < 129:
                continue
            if u > lo[n, d]:
                stats["open"] += 1
            best = u
            for tag, table in tables.items():
                v = table.get((n, d))
                if v is None:
                    continue
                if not lo[n, d] <= v <= n:
                    raise ValueError((tag, q, n, d, lo[n, d], u, v))
                if u > lo[n, d] and (tag == "MinT" or v < u):
                    yield f"{q},{n},{d},{v},{tag}"
                if v < u:
                    stats[tag] += 1
                    best = min(best, v)
            if best < u:
                stats["combined"] += 1
        print(q, sorted(stats.items()), flush=True)


def check_claims(data):
    path = root.parent / "certificates" / "claims.csv"
    prior = {}
    for q, n, d, u, s in list(csv.reader(data.decode("ascii").splitlines()))[1:]:
        prior.setdefault((q, n, d), {})[s] = int(u)
    c = Counter()
    with path.open() as f:
        for row in csv.DictReader(f):
            key = tuple(row[t] for t in ("q", "n", "d"))
            bounds = prior[key]
            u = int(row["proved"])
            lim = min(int(row["upper"]), *bounds.values())
            tag = "N1" if u < lim else "N0"
            names = "|".join(sorted(s for s, v in bounds.items() if v <= u)) or "-"
            if lim != int(row["prior"]) or names != row["matches"] or tag != row["tag"]:
                raise ValueError(("claim tag", key))
            c[key[0], tag] += 1
    print("Claims compared", sorted(c.items()))


if __name__ == "__main__":
    check_levenshtein()
    data = ("\n".join(comparisons((2, 7, 8, 9))) + "\n").encode("ascii")
    table = root / "bounds.csv"
    if sys.argv[1:] == ["--build"]:
        table.write_bytes(data)
    elif sys.argv[1:] or table.read_bytes() != data:
        raise SystemExit("bad arguments or changed comparison")
    else:
        check_claims(data)
