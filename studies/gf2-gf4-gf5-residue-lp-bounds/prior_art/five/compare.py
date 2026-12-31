"""Reproduce the GF(5) comparison offline. Use --fetch NEW_DIR to refresh separately."""

import argparse
from collections import Counter
import csv
import datetime as dt
import hashlib
import json
from pathlib import Path
import re
import subprocess

BASE = Path(__file__).resolve().parent
L = 130
CELLS = [(n, d) for n in range(1, L + 1) for d in range(1, n + 1)]
SAMB = "7f423dc37a6f4aed8e827b40a57a55e330a087c5"


def require(t, message):
    if not t:
        raise ValueError(message)


def capture(source, url, parse, out):
    data = subprocess.check_output(
        ["curl", "-fsSL", "--max-time", "65", "--retry", "2", url]
    )
    utc = dt.datetime.now(dt.timezone.utc).isoformat()
    rows = sorted(parse(data))
    print(source, len(rows), flush=True)
    rec = dict(
        source=source,
        url=url,
        utc=utc,
        bytes=len(data),
        sha256=hashlib.sha256(data).hexdigest(),
        count=len(rows),
    )
    with (out / "receipts.jsonl").open("a") as f:
        f.write(json.dumps(rec) + "\n")
    with (out / "tables.jsonl").open("a") as f:
        f.write(json.dumps([source, rows], separators=(",", ":")) + "\n")


def parse_mint(data):
    s = data.decode()
    require("F_5" in s and "Upper bound on <i>n</i>" in s, "MinT title")
    for n, d, u in re.findall(
        r'b=5&amp;s=(\d+)&amp;d=(\d+)&amp;p=sdn&amp;de=1">(\d+)</a>', s
    ):
        if int(d) <= int(n):
            yield list(map(int, [n, d, u]))


def parse_sambale(data):
    for triple in re.findall(
        r'data-t="\\\(\[(\d+),(\d+)\]_5.*?Upper bound (\d+):', data.decode()
    ):
        yield list(map(int, triple))


def parse_changes(data):
    for row in csv.DictReader(data.decode().splitlines()):
        if int(row["q"]) == 5:
            yield [int(row[key]) for key in ("n", "k", "new_ub")]


def fetch_mint(out):
    out.mkdir(parents=True, exist_ok=False)
    for lo in range(1, L + 1, 17):
        count = min(17, L + 1 - lo)
        url = (
            "http://mint.sbg.ac.at/table.php?i=c&b=5&col=2&mode=bd&opt=&de=1"
            f"&p=sdn&minx=1&miny={lo}&dx={L}&dy={count}"
        )
        capture("MinT" + str(lo), url, parse_mint, out)
    capture("Sambale", "https://sambale.be/codebounds/q5.html", parse_sambale, out)
    for sub in ("", "lp_sweep/", "lp_dual/", "lp_large/"):
        url = f"https://raw.githubusercontent.com/BenjaminSambale/codebounds/{SAMB}/paper/{sub}changes.csv"
        capture("Sambale-" + (sub.strip("/") or "base"), url, parse_changes, out)


def griesmer(k, d):
    return sum((d + 5**j - 1) // 5**j for j in range(k))


def parse_maruta4(data):
    s = re.sub("<[^>]+>", "", data.decode("utf-8", "replace").replace("<---", ""))
    extra = Counter()
    for t in (1, 2):
        match = re.search(
            r"n5\(4,d\) = g5\(4,d\) \+ " + str(t) + r" for d = ([\d, -]+)\.", s
        )
        for entry in match[1].split(","):
            numbers = list(map(int, entry.split("-")))
            for d in range(numbers[0], numbers[-1] + 1):
                extra[d] = t
    require("for d = 82, 162" in s, "Maruta addendum")
    extra[82] = 1
    for d in range(1, L + 1):
        yield [d, griesmer(4, d) + extra[d]]


def parse_maruta5(data):
    for row in re.findall(r"<TR>(.*?)</TR>", data.decode("shift_jis"), re.S)[1:]:
        vals = re.sub("<[^>]+>", "", row).split()
        require(len(vals) == 60, "Maruta format")
        for start in range(0, 60, 15):
            for i in range(start, start + 5):
                d, g, lower = (
                    int(vals[i]),
                    int(vals[i + 5]),
                    int(vals[i + 10].split("-")[0]),
                )
                require(g == griesmer(5, d), ("Maruta alignment", d, g))
                if d <= L:
                    yield [d, lower]


def parse_verifyhash(data):
    for record in json.loads(data)["roots"]:
        if record["q"] == 5:
            yield [record["n"], record["k"], record["d_ruled_out"]]


def parse_feulner(data):
    # Stream through pdftotext. Retain only the three rows of numerical data.
    result = subprocess.run(
        ["pdftotext", "-layout", "-", "-"],
        input=data,
        check=True,
        stdout=subprocess.PIPE,
    )
    text = result.stdout.decode().split("Table 2 Improvements")[0].rsplit("q=5", 1)[1]
    vals = [
        list(map(int, re.search(r"^\s*" + x + r"\s+([\d ]+)$", text, re.M)[1].split()))
        for x in "nkd"
    ]
    require(all(len(r) == 15 for r in vals), "Feulner table 2")
    yield from zip(*vals)


def feulner(out):
    capture(
        "Feulner",
        "https://www.algorithm.uni-bayreuth.de/en/team/Feulner_Thomas/icmcta_preprint.pdf",
        parse_feulner,
        out,
    )


def parse_daskalov(data):
    result = subprocess.run(
        ["pdftotext", "-layout", "-", "-"],
        input=data,
        check=True,
        stdout=subprocess.PIPE,
    )
    text = result.stdout.decode()
    lines = text.split("Theorem 6.")[1].split("Proof.")[0]
    rows = [
        list(map(int, r)) for r in re.findall(r"\[(\d+),\s*(\d+),\s*(\d+)\]", lines)
    ]
    require(
        len(rows) == 48 and "d5 (102, 5)" in text and "d5 (106, 5)" in text,
        "Daskalov list",
    )
    yield [102, 5, 80]
    yield [106, 5, 83]
    yield from rows


def daskalov(out):
    capture(
        "Daskalov",
        "https://www.math.bas.bg/smb/2001_2003_PK/2003/pdf/156-161.pdf",
        parse_daskalov,
        out,
    )


def fetch_other(out):
    capture("Maruta4", "https://mars39.lomo.jp/opu/griesmer.htm", parse_maruta4, out)
    capture("Maruta5", "https://mars39.lomo.jp/opu/bound5_5.htm", parse_maruta5, out)
    url = "https://raw.githubusercontent.com/verifyhash/coding-theory-records/v1.33.0/releases/"
    for v, z in [
        (29, "447-codetables-bklc-delsarte-lp-upper-bounds-20261220-r130"),
        (32, "453-mint-linear-codes-delsarte-lp-gf5-gf8-gf9-gf16-20261220-r53"),
    ]:
        capture("VerifyHash" + str(v), url + z + "/roots.json", parse_verifyhash, out)


def close(seeds):
    # Upper bounds on maximum dimension by padding, shortening and puncturing.
    # Seeds are (n,d,upper). Duplicate (n,d) pairs are allowed here.
    bound = {}
    for n, d, u in seeds:
        if d <= L:
            p = min(n, L), d
            bound[p] = min(bound.get(p, L + 1), u)
    for d in range(1, L + 1):
        for n in range(d, L + 1):
            bound[n, d] = min(
                bound.get((n, d), L + 1),
                bound.get((n - 1, d), L + 1) + 1,
                bound.get((n - 1, d - 1), L + 1),
            )
        for n in range(L - 1, d - 1, -1):
            bound[n, d] = min(bound[n, d], bound[n + 1, d])
    return {key: u for key, u in bound.items() if u < key[0]}


def sources_from(tables):
    rows = [row for key in tables if key.startswith("MinT") for row in tables[key]]
    mint = {(n, d): u for n, d, u in rows}
    require(
        len(mint) == len(rows) == len(CELLS) and set(mint) == set(CELLS),
        "MinT coverage",
    )
    s = {(n, k): v for n, k, v in tables["Sambale"]}
    require(len(s) == len(tables["Sambale"]) == 528, "Sambale coverage")
    sambale = {
        (n, d): max(k for k in range(1, n + 1) if s[n, k] >= d)
        for n, d in CELLS
        if n <= 32
    }
    mar = []
    for k in (4, 5):
        lines = tables["Maruta" + str(k)]
        require([a for a, b in lines] == list(range(1, L + 1)), "Maruta coverage")
        mar += [(min(L, lo - 1), d, k - 1) for d, lo in lines]
    sources = dict(MinT=mint, Sambale=sambale, Maruta=close(mar))
    for v, count in [(29, 45), (32, 17)]:
        name = "VerifyHash" + str(v)
        roots = tables[name]
        require(len(roots) == count, name)
        sources[name] = close((n, d, k - 1) for n, k, d in roots)
    sources["Daskalov"] = close((n, d, k - 1) for n, k, d in tables["Daskalov"])
    for label, rows in tables.items():
        if label.startswith("Sambale-") or label == "Feulner":
            sources[label] = close((n, u + 1, k - 1) for n, k, u in rows)
    for label in ("MinT", "Sambale"):
        direct = sources[label]
        propagated = close((n, d, u) for (n, d), u in direct.items())
        sources[label + "-derived"] = {
            p: u for p, u in propagated.items() if u < direct.get(p, p[0] + 1)
        }
    return sources


def propagate(sources, g):
    # Include simple consequences of earlier claims, even if not tabulated.
    upper = {
        (n, d): min(
            max(k for k in range(1, n + 1) if g[n, k][1] >= d),
            *(t.get((n, d), n) for t in sources.values()),
        )
        for n, d in CELLS
    }
    orig = upper.copy()
    while True:
        # A minimum word of true weight t>=d yields distance ceil(t/5) on n-t coordinates.
        residual = {
            (n, d): min(u, 1 + upper.get((n - d, (d + 4) // 5), 0))
            for (n, d), u in upper.items()
        }
        dist = {
            (n, k): max(d for d in range(1, n + 1) if residual[n, d] >= k)
            for n, k in CELLS
        }
        extra = []
        for (n, k), h in dist.items():
            if k < n and dist[n, n - k] <= k:
                # Y1: shorten at all positions of a minimum dual word.
                lim = max(dist[n - w, k - w + 1] for w in range(1, dist[n, n - k] + 1))
                if lim < h:
                    extra.append((n, lim + 1, k - 1))
        after = close(extra + [(n, d, u) for (n, d), u in residual.items()])
        step = {p: min(u, after.get(p, u)) for p, u in residual.items()}
        if upper == step:
            break
        upper = step
    return {p: u for p, u in upper.items() if u < orig[p]}


def report(tables):
    sources = sources_from(tables)
    out = ["q,n,d,upper,source"]
    with (BASE.parent.parent / "data/gf5.csv").open() as f:
        g = {
            (int(n), int(k)): (int(lo), int(hi))
            for n, k, lo, hi in list(csv.reader(f))[1:]
        }
    sources["Derived"] = propagate(sources, g)
    stats = Counter()
    for n, d in CELLS:
        lo, hi = [
            max(k for k in range(1, n + 1) if g[n, k][side] >= d) for side in (0, 1)
        ]
        best = hi
        for label, table in sources.items():
            u = table.get((n, d))
            if u is None:
                continue
            require(lo <= u <= n, ("bounds conflict", label, n, d, lo, u))
            if label in ("MinT", "Sambale") or u < hi:
                out.append(f"5,{n},{d},{u},{label}")
            if u < hi:
                stats[label] += 1
                best = min(best, u)
        if best < hi:
            stats["combined"] += 1
    print("Stronger GF(5) limits by source", dict(stats))
    return "\n".join(out) + "\n"


def build(base):
    tables = dict(map(json.loads, (base / "tables.jsonl").read_text().splitlines()))
    names = set()
    for rec in map(json.loads, (base / "receipts.jsonl").read_text().splitlines()):
        require(
            rec["source"] not in names and rec["count"] == len(tables[rec["source"]]),
            "Receipt mismatch",
        )
        require(
            re.fullmatch(r"[0-9a-f]{64}", rec["sha256"])
            and rec["bytes"] > 0
            and rec["utc"].endswith("+00:00"),
            "Missing provenance",
        )
        names.add(rec["source"])
    require(names == set(tables), "Missing receipt")
    return report(tables)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--fetch", type=Path)
    args = cli.parse_args()
    if args.fetch:
        fetch_mint(args.fetch)
        fetch_other(args.fetch)
        feulner(args.fetch)
        daskalov(args.fetch)
        (args.fetch / "bounds.csv").write_text(build(args.fetch))
    else:
        require(
            build(BASE) == (BASE / "bounds.csv").read_text(), "GF(5) comparison changed"
        )
        print("GF(5) offline comparison passed")
