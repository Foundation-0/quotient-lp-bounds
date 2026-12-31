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
    for f, n, d, u, s in list(
        csv.reader(open("prior_art/" + ("five/" if q == 5 else "") + "bounds.csv"))
    )[1:]:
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

    for (n, k, d), z in read(P / f"base{q}.jsonl"):
        lo = max(i for i in range(1, n + 1) if table[n, i][0] >= d)
        cells[n, d] = lo, k
        if z and z[0] < q**k * z[1]:
            while z[0] < q ** (k - 1) * z[1]:
                k -= 1
            for j in (2, 4):
                z[j] = {s: v for s, v in z[j].items() if v}
            put((n, k, d), ["lp", [], z])
    for family in ["aux", "linedb", "moredb", "newdb"]:
        for t, z in read(P / f"{family}{q}.jsonl"):
            S.setdefault(t, z)
    for family in ["extra", "line", "more", "new"]:
        for t, z in read(P / f"{family}{q}.jsonl"):
            put(t, z)
    if q == 5:
        for t, z in read(
            P / "qr.jsonl"
            if (P / "qr.jsonl").exists()
            else Path("prior_art/five/qr.jsonl")
        ):
            put(t, z)

    def mech(z):
        ty = z[0]
        if ty in ["lp", "ray"]:
            return "Residual" if z[1] else "LP"
        if ty == "rank":
            if z[3]:
                return "Extension"
            if any(s[4] for s in z[2]):
                return "Shift"
            return "Residue"
        return {
            "mix": "Split+rank" if q != 5 else "Split",
            "line5": "Line residues",
            "pencil": "Split",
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
        if t in db or leaf(*t):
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
        if ty in ("lp", "rank", "ray", "mix", "pencil"):
            for i in z[1]:
                need(child(n, k, d, i))
        if ty == "rank" and z[3]:
            need((n + 1, k, d + 1))
        if ty == "pencil":
            for w, off, co in z[2]:
                for i in off:
                    need(child(*child(n, k, d, w), i))
            need((n, k, z[3]))
        if ty == "mix":
            for i in z[2]:
                need(child(*child(n, k, d, d), i))
            need((n, k, d + (2 if q == 2 else 1)))
        active.remove(t)
        db[t] = z

    db = {}
    active = set()
    hist = Counter()
    for (n, d), (lo, old) in cells.items():
        a, b = (n + 1, d + 1) if q == 2 and d % 2 else (n, d)
        best = (old, 2, None)
        for t in roots:
            x, y, z = t
            if z > b:
                continue
            upper = y - 1 + max(0, a - x - b + z)
            if upper >= old:
                continue
            best = min(best, (upper, int((x, z) != (a, b)), t))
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
for q in (2, 4, 5):
    emit(q)
with (out / "claims.csv").open("w") as f:
    csv.writer(f, lineterminator="\n").writerows(rows)
