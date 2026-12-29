"""Retrieve supplemental bounds as small integer tables into a new directory."""

import csv, datetime, hashlib, json, pathlib, re, subprocess, sys


def fetch(folder, tag, url, extract):
    receipt = folder / (tag + ".json")
    if receipt.exists():
        print("retained", tag)
        return
    if url == "Door44/certificates/claims.csv":
        raw = pathlib.Path(sys.argv[2]).read_bytes()
    else:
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
    stream = "".join(",".join(map(str, r)) + "\n" for r in data)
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


def sambale_changes(body):
    for row in csv.DictReader(body.splitlines()):
        if row["q"] in ("2", "7", "8", "9"):
            yield int(row["q"]), int(row["n"]), int(row["k"]), int(row["new_ub"]) + 1


def verifyhash(body):
    # Compare with the actual printed rational bound, even when a release
    # labels it by exclusion of a larger dimension. Also check whether
    # the polynomial has smaller last positive column than advertised.
    from math import comb, lcm
    from fractions import Fraction

    doc = json.loads(body)
    if doc["count"] != len(doc["roots"]):
        raise ValueError("Incomplete roots")
    for r in doc["roots"]:
        q, n, k, d = (r[t] for t in ("q", "n", "k", "d_ruled_out"))
        if q not in (2, 7, 8, 9):
            continue
        co = {int(i): Fraction(v) for i, v in r["nonzero_beta"]}
        if min(co.values()) <= 0 or max(co) > n or min(co) != 0:
            raise ValueError("VerifyHash multiplier")
        scale = lcm(*(v.denominator for v in co.values()))
        v = {i: int(x * scale) for i, x in co.items()}
        val = sum(t * comb(n, i) * (q - 1) ** i for i, t in v.items())
        bound = Fraction(val, v[0])
        if bound != Fraction(r["exact_bound"]) or bound >= q**k:
            raise ValueError("VerifyHash bound")
        while bound < q ** (k - 1):
            k -= 1
        largest = 0
        even = 0
        for j in range(n, 0, -1):
            x = (q - 1) * n - q * j
            h, t = 0, 1
            u = v[0]
            for i in range(max(v)):
                h, t = t, ((x - (q - 2) * i) * t - (q - 1) * (n - i + 1) * h) // (i + 1)
                u += v.get(i + 1, 0) * t
            if u > 0:
                if j >= d:
                    raise ValueError("VerifyHash sign")
                largest = max(largest, j)
                if q != 2 or j % 2 == 0:
                    even = j
                    break
        d = min(largest + 1, even + 2)
        yield q, n, k, d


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
        if q in (2, 7, 8, 9):
            yield q, n, k, u + 1

    block = []
    part = text.split("Table 2 Improvements", 1)[0].rsplit("q=8", 1)[1]
    for key in "nkd":
        values = re.search(r"^\s*" + key + r"\s+([0-9 ]+)$", part, re.M)
        if values is None or len(values.group(1).split()) != 12:
            raise ValueError("Feulner GF(7), GF(8)")
        block.append(list(map(int, values.group(1).split())))
    for q, (n, k, u) in zip([7] * 8 + [8] * 4, zip(*block)):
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


def maruta3(text):
    for q in (7, 8, 9):
        entry = re.search(r"<P>q=" + str(q) + r"; d=([0-9, -]+)", text)
        for item in entry[1].split(","):
            group = list(map(int, item.split("-")))
            for d in range(group[0], group[-1] + 1):
                n = sum(-(-d // q**i) for i in range(3))
                yield q, n, 3, d


def maruta4(text):
    width = q if q != 8 else 1
    for row in re.findall(r"<TR>(.*?)</TR>", text, re.S)[1:]:
        values = re.sub(r"\(\d\)", "", re.sub("<[^>]+>", " ", row)).split()
        if len(values) % (3 * width):
            raise ValueError(row)
        for j in range(0, len(values), 3 * width):
            for l in range(j, j + width):
                d, g, v = (
                    int(values[l]),
                    int(values[l + width]),
                    int(values[l + 2 * width].split("-")[0]),
                )
                if sum(-(-d // q**i) for i in range(4)) != g or g > v:
                    raise ValueError((q, d, g, v))
                yield q, v - 1, 4, d


def ball(text):
    table = text.split("<TABLE BORDER ALIGN=CENTER>", 1)[1]
    for row in re.findall(r"<TR>(.*?)</TR>", table, re.S)[:7]:
        cells = [
            re.sub("<[^>]*>", "", x).strip()
            for x in re.findall(r"<TD[^>]*>(.*?)</TD>", row, re.S)
        ]
        r = int(cells[0])
        for q, v in zip((7, 8, 9), cells[4:7]):
            if r < q:
                n = int(v) + 1
                if n + 2 * q <= r * (q + 1):
                    raise ValueError("non-simple multiset case")
                yield q, n, 3, n - r


def edel(text):
    if "m<SUB>2</SUB>(3,q)=q<SUP>2</SUP>+1" not in text:
        raise ValueError("cap bound")
    for q in (7, 8, 9):
        n = q * q + 2
        yield q, n, n - 4, 4


def thornburgh(text):
    if "Theorem 3.6." not in text or "mod 6" not in text or "Sidon set" not in text:
        raise ValueError("Thornburgh theorem")
    # First r = 2 mod 6 with (r+2)^2 > 2^(m+1)-8
    for m in range(6, 16):
        r = 2
        while (r + 2) ** 2 <= 2 ** (m + 1) - 8:
            r += 6
        yield 2, r - 1, r - 1 - m, 5


def gokdemir(text):
    data = json.loads(text)["data"]["attributes"]["descriptions"]
    for n, k, d in re.findall(
        r"binary \[(\d+),(\d+)\] at most (\d+)", data[0]["description"]
    ):
        yield 2, int(n), int(k), int(d) + 1


def door44(text):
    for row in csv.DictReader(text.splitlines()):
        if row["q"] == "2":
            yield 2, int(row["n"]), int(row["proved"]) + 1, int(row["d"])


def collect(folder):
    rows = []
    receipts = []
    for path in sorted(folder.glob("*.csv")):
        info = json.loads(path.with_suffix(".json").read_text())
        if hashlib.sha256(path.read_bytes()).hexdigest() != info["parsed_sha256"]:
            raise ValueError("corrupt " + path.name)
        data = [list(map(int, l.split(","))) for l in path.read_text().splitlines()]
        rows.append(json.dumps([path.stem, data], separators=(",", ":")) + "\n")
        receipts.append(json.dumps(dict(name=path.stem, **info), sort_keys=True) + "\n")
    (folder / "tables.jsonl").write_text("".join(rows))
    (folder / "receipts.jsonl").write_text("".join(receipts))


if __name__ == "__main__":
    folder = pathlib.Path(sys.argv[1])
    folder.mkdir(parents=True, exist_ok=True)
    for q, N in [(7, 100), (8, 130), (9, 130), (2, 256)]:
        fetch(
            folder, f"sambale{q}", f"https://sambale.be/codebounds/q{q}.html", sambale
        )
        if q == 2:
            for low in range(1, 129, 19):
                dy = min(19, 129 - low)
                url = f"http://mint.sbg.ac.at/table.php?i=c&b={q}&col=2&mode=bd&opt=&de=1&p=sdn&minx=129&miny={low}&dx=128&dy={dy}"
                fetch(folder, f"mint2_right{low:03d}", url, mint)
        low = 1
        if q == 2:
            N = 128
        while low <= N:
            dx = N - low + 1
            dy = min(dx, 2500 // dx)
            url = f"http://mint.sbg.ac.at/table.php?i=c&b={q}&col=2&mode=bd&opt=&de=1&p=sdn&minx={low}&miny={low}&dx={dx}&dy={dy}"
            fetch(folder, f"mint{q}_{low:03d}", url, mint)
            low += dy
    q = 2
    low = 129
    while low <= 256:
        dx = 257 - low
        dy = min(dx, 2500 // dx)
        url = f"http://mint.sbg.ac.at/table.php?i=c&b={q}&col=2&mode=bd&opt=&de=1&p=sdn&minx={low}&miny={low}&dx={dx}&dy={dy}"
        fetch(folder, f"mint2_{low:03d}", url, mint)
        low += dy
    base = "https://raw.githubusercontent.com/"
    for tag, path in [
        ("extended", ""),
        ("sweep", "lp_sweep/"),
        ("dual", "lp_dual/"),
        ("large", "lp_large/"),
    ]:
        fetch(
            folder,
            tag,
            base
            + "BenjaminSambale/codebounds/7f423dc37a6f4aed8e827b40a57a55e330a087c5/paper/"
            + path
            + "changes.csv",
            sambale_changes,
        )
    for path in (
        "447-codetables-bklc-delsarte-lp-upper-bounds-20261220-r130",
        "453-mint-linear-codes-delsarte-lp-gf5-gf8-gf9-gf16-20261220-r53",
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

    fetch(folder, "maruta3", "https://mars39.lomo.jp/opu/griesmer.htm", maruta3)
    for q in (7, 8, 9):
        suffix = "" if q == 8 else "-1"
        fetch(
            folder,
            f"maruta4_{q}",
            f"https://mars39.lomo.jp/opu/bound{q}_4{suffix}.htm",
            maruta4,
        )
    fetch(
        folder,
        "ball",
        "https://web.mat.upc.edu/simeon.michael.ball/codebounds.html",
        ball,
    )
    fetch(
        folder, "edel", "https://www.yvesedel.de/Matritzen/CAPs/CAPMatIndex.html", edel
    )
    fetch(folder, "thornburgh", "https://arxiv.org/pdf/2609.27731.pdf", thornburgh)
    fetch(
        folder,
        "gokdemir",
        "https://api.datacite.org/dois/10.5281/zenodo.25091871",
        gokdemir,
    )
    fetch(folder, "door44", "Door44/certificates/claims.csv", door44)
    collect(folder)
