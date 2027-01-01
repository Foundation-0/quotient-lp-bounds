"""Capture or verify the bibliographic screen. This script never supplies proof leaves."""

import csv
import time
import datetime as dt
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
from urllib.parse import urlencode, parse_qs, urlparse
from collections import Counter

BASE = Path(__file__).resolve().parent
OA = "https://api.openalex.org/works?"
DC = "https://api.datacite.org/dois?"
AUTH = '("Kurz" OR "Landjev" OR "Rousseva" OR "Maruta" OR "Bouyukliev" OR "Wassermann" OR "Kiermaier" OR "Brouwer" OR "Edel" OR "Grassl")'
CODES = '("binary linear" OR "linear code" OR "linear codes" OR "Griesmer" OR "divisible codes" OR "arcs") AND ("upper bound" OR "nonexistence" OR "non-existence" OR "minimum length" OR "optimal linear codes")'
DC_TERMS = '(titles.title:("linear codes" OR "linear code" OR codetables.de OR "Delsarte LP" OR "Sidon set" OR "Sidon sets") OR descriptions.description:("linear codes" OR "linear code" OR codetables.de OR "Sidon set" OR "Sidon sets")) AND (titles.title:(nonexistence OR "non-existence" OR "upper bound" OR "minimum length") OR descriptions.description:(nonexistence OR "non-existence" OR "upper bound")) AND publicationYear:'
TAGS = {
    2: '("binary" OR "GF(2)")',
    7: '("septenary" OR "GF(7)" OR "F7" OR "7-ary" OR "order 7")',
    8: '("octary" OR "GF(8)" OR "F8" OR "8-ary" OR "order 8")',
    9: '("nonary" OR "GF(9)" OR "F9" OR "9-ary" OR "order 9")',
}


def openalex(expr, extra=""):
    return OA + urlencode(
        dict(
            filter=extra + "title_and_abstract.search:" + expr,
            select="id,title,doi,publication_year",
            per_page=100,
        )
    )


def subjects():
    yield "authors", openalex(CODES, "raw_author_name.search:" + AUTH + ",")
    yield (
        "control",
        openalex(
            '("binary" OR "GF(2)") AND ("code" OR "codes") AND ("65,9,29" OR "93,9,44" OR "35,10,13" OR "48,37,5")'
        ),
    )
    yield (
        "sidon",
        openalex(
            '("Sidon sets" OR "Sidon set") AND ("binary" OR "elementary abelian" OR "characteristic two" OR "binary vector spaces" OR "binary linear" OR "APN")'
        ),
    )
    yield (
        "geometry",
        openalex(
            '("general sets" OR "arcs" OR "caps" OR "strong arcs") AND ("linear code" OR "linear codes" OR "Griesmer") AND ("nonexistence" OR "non-existence" OR "upper bound" OR "minimum length" OR "extendability")'
        ),
    )
    yield (
        "binary",
        openalex(
            '"binary linear codes" AND ("nonexistence" OR "non-existence" OR "linear programming" OR "weight restrictions" OR "nonexistence results")'
        ),
    )
    yield (
        "method",
        openalex(
            '("linear codes" OR "Griesmer") AND ("weights modulo" OR "weight restrictions" OR "weight distribution modulo" OR "MacWilliams") AND ("nonexistence" OR "non-existence" OR "extendability")'
        ),
    )
    for q in (7, 8, 9):
        yield (
            "field" + str(q),
            openalex(
                TAGS[q]
                + ' AND ("linear code" OR "linear codes" OR "Griesmer") AND ("nonexistence" OR "non-existence" OR "upper bound" OR "minimum length" OR "optimal linear codes")'
            ),
        )
    for name, expr in [
        (
            "vectors",
            '(titles.title:("Sidon set" OR "Sidon sets" OR "affine cap" OR "affine caps" OR "quad-free") AND descriptions.description:("binary" OR "elementary abelian" OR "characteristic two" OR "affine" OR "APN" OR "vector space" OR "vector spaces")) AND publicationYear:[2020 TO 2026]',
        ),
        (
            "sidon14",
            'descriptions.description:("178,164,5" OR "179,164,6" OR "178, 164, 5" OR "179, 164, 6") AND descriptions.description:("binary" OR "Sidon" OR "linear code" OR "linear codes")',
        ),
        (
            "geom9",
            'descriptions.description:("128,122,5" OR "129,122,6" OR "128, 122, 5" OR "129, 122, 6") AND descriptions.description:("9-ary" OR "GF(9)" OR "linear code" OR "linear codes")',
        ),
    ]:
        yield (
            name,
            DC
            + urlencode(
                dict(
                    query=expr,
                    **{"page[size]": 500, "fields[dois]": "doi,titles,publicationYear"},
                )
            ),
        )
    for y in reversed(range(2020, 2027)):
        yield (
            "doi" + str(y),
            DC
            + urlencode(
                dict(
                    query=DC_TERMS + str(y),
                    **{"page[size]": 500, "fields[dois]": "doi,titles,publicationYear"},
                )
            ),
        )


def capture(dest, label, url):
    path = dest / (label + ".json")
    if path.exists():
        info = json.loads(path.read_text())
        if info["url"] != url:
            raise ValueError("Changed query " + label)
        return info
    if url.startswith(OA):
        time.sleep(1)
    raw = subprocess.check_output(
        ["curl", "-fsSL", "--max-time", "65", "--retry", "1", url]
    )
    when = dt.datetime.now(dt.timezone.utc).isoformat()
    v = json.loads(raw)
    if url.startswith(OA):
        total = v["meta"]["count"]
        rows = [
            [r["publication_year"], r["title"], r["doi"] or r["id"]]
            for r in v["results"]
        ]
        echo = v["meta"].get("x_query", {}).get("oql", "")
    else:
        total = v["meta"]["total"]
        rows = [
            [r["publicationYear"], r["titles"][0]["title"], r["doi"]]
            for r in (t["attributes"] for t in v["data"])
        ]
        echo = ""
    info = dict(
        label=label,
        url=url,
        utc=when,
        raw_bytes=len(raw),
        raw_sha256=hashlib.sha256(raw).hexdigest(),
        total=total,
        rows=rows,
        echo=echo,
    )
    print(label, len(rows), "of", total, flush=True)
    path.write_text(json.dumps(info, ensure_ascii=False) + "\n")
    return info


def survey(dest):
    dest.mkdir(exist_ok=True, parents=True)
    for k, url in subjects():
        capture(dest, k, url)


def triples():
    out = {}
    with (BASE.parent / "certificates" / "claims.csv").open() as f:
        for r in csv.DictReader(f):
            key = (int(r["q"]), int(r["n"]), int(r["proved"]) + 1, int(r["d"]))
            if key in out:
                raise ValueError("duplicate target")
            out[key] = r["tag"]
    return out


def query(q, items):
    return openalex(
        TAGS[q]
        + ' AND ("code" OR "codes") AND ('
        + " OR ".join(f'"{a},{b},{c}"' for a, b, c in items)
        + ")"
    )


def inspect(info):
    match = re.fullmatch("targets([2789])_([0-9]+)", info["label"])
    if not match:
        raise ValueError(info["label"])
    q = int(match[1])
    text = parse_qs(urlparse(info["url"]).query)["filter"][0]

    def find(body):
        return [tuple(map(int, r)) for r in re.findall(r'"(\d+),(\d+),(\d+)"', body)]

    ordered = find(text)
    if (
        not ordered
        or query(q, ordered) != info["url"]
        or sorted(ordered) != sorted(find(info["echo"]))
    ):
        raise ValueError("missing or changed target terms " + info["label"])
    return [(q, *pt) for pt in ordered]


def gather(dest):
    dest.mkdir(exist_ok=True, parents=True)
    points = triples()
    for q in TAGS:
        existing = set()
        i = 0
        for path in sorted(dest.glob(f"targets{q}_*.json")):
            x = json.loads(path.read_text())
            existing.update(inspect(x))
            i = max(i, int(path.stem.split("_")[-1]))
        items = sorted(
            (key[1:] for key in points if key[0] == q and key not in existing),
            key=lambda pt: (points[q, *pt] != "N1", pt),
        )
        for j in range(0, len(items), 300):
            i += 1
            label = f"targets{q}_{i:03}"
            inspect(capture(dest, label, query(q, items[j : j + 300])))
    out = dest / "queries.jsonl"
    out.write_text("".join(p.read_text() for p in sorted(dest.glob("*.json"))))


def audit(path):
    refs = dict(subjects())
    coverage = {}
    labels = set()
    points = triples()
    seen = Counter()
    for ln in path.read_text().splitlines():
        x = json.loads(ln)
        name = x["label"]
        if (
            name in labels
            or not re.fullmatch("[a-f0-9]{64}", x["raw_sha256"])
            or x["raw_bytes"] <= 0
            or not x["utc"].endswith("+00:00")
            or x["total"] != len(x["rows"])
        ):
            raise ValueError("invalid query receipt")
        labels.add(name)
        if name in refs:
            if refs.pop(name) != x["url"]:
                raise ValueError("changed subject search " + name)
            if name == "control" and not any(
                doi.lower().endswith(("arxiv.2611.24997", "arxiv.2612.35052"))
                for _, _, doi in x["rows"]
            ):
                raise ValueError("absent positive control")
            seen["subject queries"] += 1
            seen["subject records"] += len(x["rows"])
        else:
            for key in inspect(x):
                if key in coverage:
                    raise ValueError("duplicate search target")
                coverage[key] = name
            seen["exact queries"] += 1
            seen["exact records"] += len(x["rows"])
    if refs or set(points) - coverage.keys():
        raise ValueError(("missing searches", refs, len(set(points) - coverage.keys())))
    print(
        "Exact-triple coverage",
        sorted(Counter((pt[0], tag) for pt, tag in points.items()).items()),
    )
    print(
        "Bibliographic searches",
        sorted(seen.items()),
        "extra targets",
        len(coverage) - len(points),
    )


if __name__ == "__main__":
    if len(sys.argv) == 3 and sys.argv[1] in ("--survey", "--targets", "--fetch"):
        dest = Path(sys.argv[2])
        if sys.argv[1] != "--targets":
            survey(dest)
        if sys.argv[1] != "--survey":
            gather(dest)
            audit(dest / "queries.jsonl")
    elif len(sys.argv) == 1:
        audit(BASE / "queries.jsonl")
    else:
        raise SystemExit("usage: literature.py [--fetch NEW_DIRECTORY]")
