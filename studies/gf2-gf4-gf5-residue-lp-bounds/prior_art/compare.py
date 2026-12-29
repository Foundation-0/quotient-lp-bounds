"""Rebuild the dimension comparisons from the archived supplemental tables."""

import csv, hashlib, json, pathlib, re, sys
from collections import Counter

root = pathlib.Path(__file__).resolve().parent
snapshots = root / "snapshots"


def load(pattern):
    for path in sorted(snapshots.glob(pattern + ".csv")):
        data = path.read_bytes()
        info = json.loads(path.with_suffix(".json").read_text())
        if (
            hashlib.sha256(data).hexdigest() != info["parsed_sha256"]
            or not re.fullmatch("[a-f0-9]{64}", info["raw_sha256"])
            or len(data.splitlines()) != info["rows"]
            or not info["utc"].endswith("+00:00")
        ):
            raise ValueError("snapshot metadata or checksum " + path.name)
        for row in csv.reader(data.decode("ascii").splitlines()):
            yield tuple(map(int, row))


def invert(triples, N):
    limits = {(n, k): u for n, k, u in triples}
    if len(limits) != N * (N + 1) // 2:
        raise ValueError("distance table incomplete")
    return {
        (n, d): max(k for k in range(1, n + 1) if limits[n, k] >= d)
        for n in range(1, N + 1)
        for d in range(1, n + 1)
    }


def grassl(q, N):
    data = (root.parent / "data" / f"gf{q}.csv").read_text()
    raw = [list(map(int, r)) for r in list(csv.reader(data.splitlines()))[1:]]
    return invert([(n, k, u) for n, k, l, u in raw if n <= N], N)


def maruta(N):
    # n_4(k,d) >= L and n<L imply k_4(n,d) <= k-1.
    out = {}
    for k in (4, 5):
        raw = list(load("maruta4" + str(k)))
        if len(raw) != {4: 30, 5: 112}[k]:
            raise ValueError("Maruta coverage")
        for d, g, L in raw:
            if g != sum(-(-d // 4**i) for i in range(k)) or g > L:
                raise ValueError((k, d, g, L))
            for n in range(d, min(L, N + 1)):
                out[n, d] = min(k - 1, out.get((n, d), N))
    return out


def exclusions(q, grass, *patterns):
    # Contributions from listed exclusions, including rows outside our rectangle.
    points = {
        (a, b, k - 1) for p in patterns for field, a, k, b in load(p) if field == q
    }
    out = {}
    for a, b, u in points:
        for (n, d), old in grass.items():
            if d >= b and u < old:
                value = u + max(0, n - a - (d - b))
                if value < old and value < out.get((n, d), old):
                    out[n, d] = value
    return out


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


def comparisons():
    yield "q,n,d,upper,source"
    for q, N in [(2, 128), (4, 130)]:
        grass = grassl(q, N)
        mint = {(n, d): u for n, d, u in load(f"mint{q}_*")}
        if set(mint) != set(grass):
            raise ValueError(("MinT missing cells", len(grass.keys() - mint.keys())))
        sambale = invert(load(f"sambale{q}"), 128 if q == 2 else 64)
        sources = {"MinT": mint, "Sambale": sambale}
        if q == 4:
            sources["Maruta"] = maruta(N)
        sources["SambaleExtra"] = exclusions(q, grass, "extended", "sweep", "dual")
        sources["VerifyHash"] = exclusions(q, grass, "verifyhash*")
        sources["Feulner"] = exclusions(q, grass, "feulner")
        if q == 2:
            sources["Grauman"] = exclusions(q, grass, "grauman")
        combined = dict(grass)
        for name, table in sources.items():
            print(
                q,
                name,
                len(table),
                "cells, differences on k",
                sorted(Counter(u - grass[p] for p, u in table.items()).items()),
            )
            for (n, d), u in sorted(table.items()):
                combined[n, d] = min(combined[n, d], u)
                yield f"{q},{n},{d},{u},{name}"
        seeds = [(a, b, u) for (a, b), u in combined.items() if u < grass[a, b]]
        implications = propagate(q, combined)
        for (n, d), new in sorted(implications.items()):
            yield f"{q},{n},{d},{new},Implication"
        print(q, "Improved", len(seeds), "in union and", len(implications), "indirect")
        extra = [
            (n, d, u)
            for n, d, u in seeds
            if u
            < min(
                [grass[n, d]]
                + [
                    tab.get((n, d), N)
                    for source, tab in sources.items()
                    if source not in ("SambaleExtra", "VerifyHash")
                ]
            )
        ]
        print(q, "new from supplemental files", extra)


def check_targets(data):
    rows = list(csv.DictReader((root / "targets.csv").read_text().splitlines()))
    targets = set(tuple(map(int, r.values())) for r in rows)
    if len(targets) != len(rows):
        raise ValueError("Duplicate target")
    checked = set()
    for path in (root / "queries").glob("targets?_*.json"):
        q = int(path.stem[7])
        info = json.loads(path.read_text())
        if info["total"] or info["rows"]:
            raise ValueError("Review search hits for " + path.name)
        for n, k, d in re.findall(r'"(\d+),(\d+),(\d+)"', info["echo"]):
            checked.add((q, int(n), int(k), int(d)))
    if targets != checked:
        raise ValueError("Target query coverage")
    tables = {}
    for q, n, d, u, source in list(csv.reader(data.decode("ascii").splitlines()))[1:]:
        tables.setdefault((int(q), int(n), int(d)), {})[source] = int(u)
    limits = {q: grassl(q, N) for q, N in [(2, 128), (4, 130)]}
    names = [
        "MinT",
        "Sambale",
        "Maruta",
        "SambaleExtra",
        "Feulner",
        "VerifyHash",
        "Grauman",
        "Implication",
    ]
    yield "q,n,k_excluded,d,Grassl," + ",".join(names) + ",prior,tag"
    for q, n, k, d in sorted(targets):
        result = tables[q, n, d]
        grass = limits[q][n, d]
        prior = min(grass, *result.values())
        fields = (
            [q, n, k, d, grass]
            + [result.get(name, "") for name in names]
            + [prior, "N0" if k > prior else "N1"]
        )
        yield ",".join(map(str, fields))


def audit_claims(data, checks):
    targets = {
        (r["q"], r["n"], r["k_excluded"], r["d"])
        for r in csv.DictReader(checks.decode("ascii").splitlines())
    }
    prior = {}
    for row in csv.DictReader(data.decode("ascii").splitlines()):
        key = row["q"], row["n"], row["d"]
        prior[key] = min(int(row["upper"]), prior.get(key, 1000))
    rows = csv.DictReader(
        (root.parent / "certificates" / "claims.csv").read_text().splitlines()
    )
    counts = Counter()
    for row in rows:
        q, n, d = row["q"], row["n"], row["d"]
        if q not in ("2", "4"):
            continue
        bound = min(prior[q, n, d], int(row["upper"]))
        tag = "N1" if int(row["proved"]) < bound else "N0"
        if bound != int(row["prior"]) or tag != row["tag"]:
            raise ValueError(("prior mismatch", q, n, d))
        if tag == "N1" and (q, n, str(int(row["proved"]) + 1), d) not in targets:
            raise ValueError(("missing target search", q, n, d))
        counts[q, tag] += 1
    print("Claims checked", sorted(counts.items()))


if __name__ == "__main__":
    data = ("\n".join(comparisons()) + "\n").encode("ascii")
    checks = ("\n".join(check_targets(data)) + "\n").encode("ascii")
    path = root / "bounds.csv"
    log = root / "target_audit.csv"
    if sys.argv[1:] == ["--build"]:
        path.write_bytes(data)
        log.write_bytes(checks)
    elif sys.argv[1:] or path.read_bytes() != data or log.read_bytes() != checks:
        raise SystemExit("Expected bounds.csv mismatch or unexpected argument.")
    else:
        audit_claims(data, checks)
        print("Supplemental dimension bounds verified.")
