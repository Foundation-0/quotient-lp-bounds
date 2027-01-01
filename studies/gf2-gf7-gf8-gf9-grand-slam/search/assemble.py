"""Select the strongest proved dimension per cell and keep the transitive dependencies."""

import sys, json, gzip, csv, math
from pathlib import Path
from collections import Counter


def emit(q):
    table = {
        (int(n), int(k)): (int(l), int(h))
        for n, k, l, h in list(csv.reader(open(f"data/gf{q}.csv")))[1:]
    }
    cmp = {}
    for f, n, d, u, s in list(csv.reader(open("prior_art/" + "bounds.csv")))[1:]:
        if int(f) == q:
            cmp.setdefault((int(n), int(d)), {})[s] = int(u)

    def read(file):
        if file.exists():
            for l in file.read_text().splitlines():
                n, k, d, v = json.loads(l)
                yield (n, k, d), v

    S = {}
    roots = {}
    cells = {}

    def put(t, z):
        if t not in roots or (z[0] == "lp" and not z[1]):
            roots[t] = z

    more = {
        (n, d): z
        for name in ("advance", "precise", "tableau")
        for (n, k, d), z in read(P / f"{name}{q}.jsonl")
    }
    optima = 0
    for (n, k, d), z in read(P / f"base{q}.jsonl"):
        lo = max(i for i in range(1, n + 1) if table[n, i][0] >= d)
        cells[n, d] = lo, k
        if q == 2 and d % 2:
            n, d = n + 1, d + 1
        z = z or more.get((n, d))
        optima += bool(z)
        if not z:
            raise ValueError(("missing LP", q, n, k, d))
        i = k
        while z[0] < z[1] * q**i:
            i -= 1
        while z[0] >= z[1] * q ** (i + 1):
            i += 1
        orig_n, orig_d = next(reversed(cells))
        cover.append((q, orig_n, orig_d, lo, k, i))

        if z and z[0] < q**k * z[1]:
            while z[0] < q ** (k - 1) * z[1]:
                k -= 1
            for j in (2, 4):
                z[j] = {s: v for s, v in z[j].items() if v}
            put((n, k, d), ["lp", [], z])
    for family in ["aux", "linedb"]:
        for t, z in read(P / f"{family}{q}.jsonl"):
            S.setdefault(t, z)
    for family in ["extra", "line", "dualsplit", "residues"]:
        for t, z in read(P / f"{family}{q}.jsonl"):
            put(t, z)
            if family == "residues":
                alternatives.append([q, *t, z])
    if q == 7:
        put((51, 47, 4), ["cap"])
    if q == 9:
        put((20, 3, 17), ["baer"])
        for n, r in [(29, 4), (57, 7), (67, 8)]:
            put((n, 3, n - r), ["plane"])
    print("Base LP optima", q, optima, len(cells))

    def mech(z):
        ty = z[0]
        if ty == "lp":
            return "Residual" if z[1] else "LP"
        if ty == "rank":
            if any(s[4] for s in z[2]):
                return "Shift"
            return "Residue"
        return {
            "baer": "Baer",
            "cap": "Cap",
            "plane": "Plane",
            "split": "Split",
            "dualsplit": "Dual split",
            "residues": "Line residues",
        }[ty]

    def leaf(n, k, d):
        return (
            n < sum((d + q**i - 1) // q**i for i in range(k))
            or q**k * sum(math.comb(n, i) * (q - 1) ** i for i in range((d + 1) // 2))
            > q**n
        )

    def child(n, k, d, w):
        return n - w, k - 1, d - w * (q - 1) // q

    def need(t):
        n, k, d = t
        if t in db or (t not in roots and leaf(*t)):
            return
        if t in active:
            raise RuntimeError((active, t))
        active.add(t)
        z = roots.get(t) or S[t]
        ty = z[0]
        if ty == "parity":
            need((n + 1, k, d + 1))
        if ty == "raise":
            need(child(n, k, d, d))
            need((n, k, d + (2 if q == 2 else 1)))
        if ty in ("lp", "rank", "split"):
            for i in z[1]:
                need(child(n, k, d, i))
        if ty == "split":
            for i in z[2]:
                need(child(*child(n, k, d, d), i))
        active.remove(t)
        db[t] = z

    db = {}
    active = set()
    hist = Counter()
    # Tabulate the minimum after puncturing the available distance slack.
    frontier = {}
    for x, y, z in roots:
        frontier.setdefault(z, []).append((x, y, z))
    lookup = {}
    for z, triples in frontier.items():
        for l in range(1, max(a for a, b in cells) + 2):
            lookup[l, z] = min((t[1] - 1 + max(0, l - t[0]), t) for t in triples)
    for (n, d), (lo, old) in cells.items():
        a, b = (n + 1, d + 1) if q == 2 and d % 2 else (n, d)
        best = (old, 2, None)
        for dist in frontier:
            if dist > b:
                continue
            u, t = lookup[a - b + dist, dist]
            if u >= old:
                continue
            if (a, u + 1, b) in roots:
                t = (a, u + 1, b)
            best = min(best, (u, int((t[0], t[2]) != (a, b)), t))
        u, _, t = best
        if u == old:
            continue
        if u < lo:
            raise ValueError((n, d, lo, old, u, t))
        need(t)
        prior = min([old, *cmp[n, d].values()])
        tags = "|".join(sorted(s for s, v in cmp[n, d].items() if v <= u)) or "-"
        novelty = "N1" if u < prior else "N0"
        mode = mech(roots[t])
        action = (
            ("extend" if n != a else "direct")
            if (t[0], t[2]) == (a, b)
            else "propagate"
        )
        row = (q, n, d, lo, old, u, prior, novelty, tags, mode, action, *t)
        if lo == u:
            print("equality", row)
        if novelty == "N1":
            print("candidate", row)
        hist[mode, novelty] += 1
        rows.append(row)
    print("TOTAL", q, len(cells), len(db), sum(hist.values()), hist)
    lines = "".join(
        json.dumps([*t, z], separators=(",", ":")) + "\n" for t, z in db.items()
    )
    (out / f"gf{q}.jsonl.gz").write_bytes(
        gzip.compress(lines.encode(), compresslevel=6, mtime=0)
    )


P = Path(sys.argv[1])
out = Path(sys.argv[2])
out.mkdir(exist_ok=True)
rows = [
    (
        "q",
        "n",
        "d",
        "lower",
        "upper",
        "proved",
        "prior",
        "tag",
        "matches",
        "method",
        "action",
        "root_n",
        "root_k",
        "root_d",
    )
]
cover = [("q", "n", "d", "lower", "upper", "lp_floor")]
alternatives = []
for q in (2, 7, 8, 9):
    emit(q)
with (out / "claims.csv").open("w") as f:
    csv.writer(f, lineterminator="\n").writerows(rows)

with (out / "coverage.csv").open("w") as f:
    csv.writer(f, lineterminator="\n").writerows(cover)
(out / "residues.jsonl").write_text(
    "".join(json.dumps(t, separators=(",", ":")) + "\n" for t in alternatives)
)
