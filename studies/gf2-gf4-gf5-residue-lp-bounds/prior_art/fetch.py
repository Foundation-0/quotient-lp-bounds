"""Retrieve supplemental bounds as small integer tables into a new directory."""

import csv, datetime, hashlib, json, pathlib, re, subprocess, sys


def fetch(folder, tag, url, extract):
    receipt = folder / (tag + ".json")
    if receipt.exists():
        print("retained", tag)
        return
    raw = subprocess.check_output(
        ["curl", "--retry", "2", "--max-time", "100", "-fsSL", url]
    )
    utc = datetime.datetime.now(datetime.timezone.utc).isoformat()
    if url.endswith(".pdf"):
        body = subprocess.check_output(
            ["pdftotext", "-layout", "-", "-"], input=raw
        ).decode("utf8")
    else:
        body = raw.decode("utf-8-sig", errors="replace")
    data = list(extract(body))
    if not data:
        raise ValueError("No matches for " + url)
    stream = "\n".join(",".join(map(str, r)) for r in data) + "\n"
    print(tag, len(data), flush=True)
    info = dict(
        url=url,
        utc=utc,
        raw_bytes=len(raw),
        raw_sha256=hashlib.sha256(raw).hexdigest(),
        parsed_sha256=hashlib.sha256(stream.encode("ascii")).hexdigest(),
        rows=len(data),
    )
    (folder / (tag + ".csv")).write_text(stream, encoding="ascii")
    receipt.write_text(json.dumps(info, sort_keys=True) + "\n")


def mint(s):
    if "Upper bound on <i>n</i>" not in s:
        raise ValueError("Not a dimension table")
    for n, d, u in re.findall(
        r"b=" + str(q) + r'&amp;s=(\d+)&amp;d=(\d+)&amp;p=sdn&amp;de=1">(\d+)</a>', s
    ):
        if int(n) >= int(d):
            yield int(n), int(d), int(u)


def sambale(s):
    return sorted(
        tuple(map(int, f))
        for f in re.findall(
            r'data-t="\\\(\[(\d+),(\d+)\]_' + str(q) + r".*?Upper bound (\d+):", s
        )
    )


def maruta(s):
    for row in re.findall(r"<TR>(.*?)</TR>", s, re.S):
        cells = re.findall(r"<TD>(.*?)</TD>", row, re.S)
        if len(cells) != 7:
            continue
        for group in (cells[:3], cells[4:]):
            d, g, L = [re.sub("<.*?>", "", piece).strip() for piece in group]
            if d.isdecimal():
                yield int(d), int(g), int(L.split("-")[0])


def maruta4(s):
    groups = re.findall(
        r"n<SUB>4</SUB>\(4,d\) = g<SUB>4</SUB>\(4,d\) \+ 1 for d = ([0-9, \-]+)\.", s
    )
    if len(groups) != 1:
        raise ValueError(groups)
    for part in groups[0].split(","):
        fields = [int(i) for i in part.split("-")]
        a, b = fields[0], fields[-1]
        for d in range(a, b + 1):
            g = sum(-(-d // 4**i) for i in range(4))
            yield d, g, g + 1


def sambale_changes(body):
    for row in csv.DictReader(body.splitlines()):
        if row["q"] in ("2", "4"):
            yield int(row["q"]), int(row["n"]), int(row["k"]), int(row["new_ub"]) + 1


def verifyhash(body):
    doc = json.loads(body)
    if doc["count"] != len(doc["roots"]):
        raise ValueError("Incomplete roots")
    for r in doc["roots"]:
        if r["q"] in (2, 4):
            yield r["q"], r["n"], r["k"], r["d_ruled_out"]


def feulner(text):
    table = text.split("Table 1 Parameters of nonexistent codes", 1)[1].split("q=5", 1)[
        0
    ]
    block = []
    for key in "nkd":
        values = re.search(r"^\s*" + key + r"\s+([0-9 ]+)$", table, re.M)
        if values is None or len(values.group(1).split()) != 17:
            raise ValueError("Feulner Table 2")
        block.append(list(map(int, values.group(1).split())))
    for q, (n, k, u) in zip([2] * 3 + [3] * 3 + [4] * 11, zip(*block)):
        if q in (2, 4):
            yield q, n, k, u + 1


def grauman(text):
    # Table 1 of arXiv:2612.35052v1. A Sidon bound of s in r dimensions
    # rules out the binary [s,s-r,5] code.
    row = re.search(
        r"Updated bounds\s+12\s+18\s+24\s+34\s+(\d+)\s+\[66, (\d+)\]\s+\[86, (\d+)\]",
        text,
    )
    if row is None:
        raise ValueError("Grauman Table 1")
    for r, n in enumerate(map(int, row.groups()), 11):
        yield 2, n, n - r, 5


if __name__ == "__main__":
    folder = pathlib.Path(sys.argv[1])
    folder.mkdir(parents=True, exist_ok=True)
    for q, N in [(4, 130), (2, 128)]:
        fetch(
            folder, f"sambale{q}", f"https://sambale.be/codebounds/q{q}.html", sambale
        )
        low = 1
        while low <= N:
            dx = N - low + 1
            dy = min(dx, 2500 // dx)
            url = f"http://mint.sbg.ac.at/table.php?i=c&b={q}&col=2&mode=bd&opt=&de=1&p=sdn&minx={low}&miny={low}&dx={dx}&dy={dy}"
            fetch(folder, f"mint{q}_{low:03d}", url, mint)
            low += dy
    fetch(folder, "maruta44", "https://mars39.lomo.jp/opu/griesmer.htm", maruta4)
    fetch(folder, "maruta45", "https://mars39.lomo.jp/opu/bound4_5.htm", maruta)

    base = "https://raw.githubusercontent.com/"
    for tag, path in [("extended", ""), ("sweep", "lp_sweep/"), ("dual", "lp_dual/")]:
        fetch(
            folder,
            tag,
            base + "BenjaminSambale/codebounds/master/paper/" + path + "changes.csv",
            sambale_changes,
        )
    for path in (
        "449-codetables-bklc-delsarte-lp-gf2-gf3-gf4-20261220-r367",
        "452-codetables-bklc-delsarte-lp-gf2-gf3-20261220-r50",
        "454-mint-linear-codes-delsarte-lp-gf2-gf3-gf4-gf8-20261220-r215",
    ):
        fetch(
            folder,
            "verifyhash" + path[:3],
            base
            + "verifyhash/coding-theory-records/v1.33.0/releases/"
            + path
            + "/roots.json",
            verifyhash,
        )

    fetch(
        folder,
        "feulner",
        "https://www.algorithm.uni-bayreuth.de/en/team/Feulner_Thomas/icmcta_preprint.pdf",
        feulner,
    )
    fetch(folder, "grauman", "https://arxiv.org/pdf/2612.35052v1.pdf", grauman)
