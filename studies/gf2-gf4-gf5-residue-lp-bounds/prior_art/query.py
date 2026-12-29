"""Refresh supplemental bibliographic searches. All numerical comparisons use compare.py instead."""

import csv
import datetime
import hashlib
import json
import re
import subprocess
import sys
from pathlib import Path
from urllib.parse import urlencode


def query(folder, tag, url):
    out = folder / (tag + ".json")
    if out.exists():
        return
    raw = subprocess.check_output(
        ["curl", "-fsSL", "--max-time", "45", "--retry", "1", url]
    )
    utc = datetime.datetime.now(datetime.timezone.utc).isoformat()
    found = json.loads(raw)
    if "openalex.org/" in url:
        total = found["meta"]["count"]
        rows = [
            [r["publication_year"], r["title"], r["doi"] or r["id"]]
            for r in found["results"]
        ]
        echo = found["meta"].get("x_query", {}).get("oql", "")
    else:
        total = found["meta"]["total"]
        rows = [
            [v["publicationYear"], v["titles"][0]["title"], v["doi"]]
            for v in (r["attributes"] for r in found["data"])
        ]
        echo = ""
    meta = dict(
        url=url,
        utc=utc,
        bytes=len(raw),
        raw_sha256=hashlib.sha256(raw).hexdigest(),
        total=total,
        echo=echo,
        rows=rows,
    )
    out.write_text(
        json.dumps(meta, ensure_ascii=False, indent=1) + "\n", encoding="utf8"
    )
    print(tag, len(rows), "of", total, flush=True)


def openalex(folder, tag, terms):
    args = dict(
        filter="title_and_abstract.search:" + terms,
        select="id,title,doi,publication_year",
        per_page=100,
    )
    query(folder, tag, "https://api.openalex.org/works?" + urlencode(args))


def subjects(folder):
    for q, name in [(2, "binary"), (4, "quaternary")]:
        openalex(
            folder,
            f"oa{q}",
            '"'
            + name
            + ' linear codes" AND ("nonexistence" OR "non-existence" OR "linear programming" OR "weight restrictions" OR "nonexistence results")',
        )
    openalex(
        folder,
        "control",
        '("binary" OR "GF(2)") AND ("code" OR "codes") AND ("65,9,29" OR "93,9,44" OR "35,10,13")',
    )
    openalex(
        folder,
        "geometry",
        '("4-general" OR "four-general") AND ("PG" OR "projective") AND ("finite" OR "codes")',
    )
    openalex(
        folder,
        "sidon",
        '("Sidon set" OR "Sidon sets") AND ("binary" OR "characteristic two" OR "elementary abelian" OR "binary linear" OR "APN" OR "binary vector spaces")',
    )
    sidon = '(titles.title:("Sidon" OR "two-error-correcting" OR "two error correcting") OR descriptions.description:("Sidon sets" AND "binary")) AND publicationYear:[2025 TO 2026]'
    for page in (1, 2):
        args = {
            "query": sidon,
            "page[size]": 500,
            "fields[dois]": "doi,titles,publicationYear",
        }
        if page == 2:
            args["page[number]"] = 2
        query(
            folder,
            f"sidon_datacite_{page}",
            "https://api.datacite.org/dois?" + urlencode(args),
        )
    terms = '(titles.title:("quaternary linear" OR "binary linear" OR "Delsarte LP" OR "nonexistence of a binary" OR codetables.de) OR descriptions.description:("quaternary linear codes" OR "binary linear codes" OR codetables.de)) AND (titles.title:(upper OR nonexistence OR "non-existence" OR bound) OR descriptions.description:("upper bound" OR nonexistence OR "non-existence")) AND publicationYear:[2024 TO 2026]'
    args = {
        "query": terms,
        "page[size]": 300,
        "fields[dois]": "doi,titles,publicationYear",
    }
    for year in (2024, 2025, 2026):
        args["query"] = terms.replace("[2024 TO 2026]", str(year))
        query(
            folder,
            "datacite_" + str(year),
            "https://api.datacite.org/dois?" + urlencode(args),
        )


def targets(folder, path):
    rows = list(csv.DictReader(path.read_text().splitlines()))
    for q, name in [(2, "binary"), (4, "quaternary")]:
        points = list(
            dict.fromkeys(
                (int(r["n"]), int(r["k"]), int(r["d"]))
                for r in rows
                if int(r["q"]) == q
            )
        )
        for i in range(0, len(points), 32):
            group = points[i : i + 32]
            terms = (
                f'("{name}" OR "GF({q})") AND ("code" OR "codes") AND ('
                + " OR ".join(f'"{n},{k},{d}"' for n, k, d in group)
                + ")"
            )
            tag = f"targets{q}_{i // 32 + 1:02d}"
            openalex(folder, tag, terms)
            data = json.loads((folder / (tag + ".json")).read_text())
            if sorted(
                tuple(map(int, m))
                for m in re.findall(r'"(\d+),(\d+),(\d+)"', data["echo"])
            ) != sorted(group):
                raise ValueError("Search terms changed " + tag)


if __name__ == "__main__":
    folder = Path(sys.argv[1])
    folder.mkdir(parents=True, exist_ok=True)
    if len(sys.argv) > 2:
        targets(folder, Path(sys.argv[2]))
    else:
        subjects(folder)
