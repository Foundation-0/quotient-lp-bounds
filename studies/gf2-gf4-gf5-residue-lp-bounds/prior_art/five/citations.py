"""Check GF(5) target coverage offline. Specify a new directory for fresh searches."""

import csv
import json
from pathlib import Path
import re
import runpy
import sys
from urllib.parse import urlencode

BASE = Path(__file__).resolve().parent
api = runpy.run_path(BASE.parent / "query.py")
FIELD = '("quinary" OR "GF(5)" OR "F5" OR "5-ary") AND ("code" OR "codes") AND ('
WIDE = '("linear code" OR "linear codes" OR "Griesmer" OR "arc") AND ('


def scan(folder):
    retrieve = api["openalex"]
    retrieve(
        folder,
        "survey",
        '("quinary" OR "GF(5)" OR "over F5" OR "over the field of five elements") AND ("linear code" OR "linear codes" OR "Griesmer") AND ("nonexistence" OR "non-existence" OR "upper bound" OR "minimum length")',
    )
    retrieve(
        folder,
        "lines",
        '("linear codes" OR "Griesmer") AND ("weights modulo" OR "weight restrictions" OR "weight distribution modulo" OR "MacWilliams") AND ("nonexistence" OR "non-existence" OR "extendability")',
    )
    terms = '(titles.title:("quinary" OR "GF(5)" OR "linear code" OR codetables.de OR "Delsarte LP") OR descriptions.description:("quinary linear code" OR "GF(5)" OR codetables.de)) AND (titles.title:(nonexistence OR "non-existence" OR "upper bound" OR "minimum length") OR descriptions.description:(nonexistence OR "non-existence" OR "upper bound")) AND publicationYear:[2024 TO 2026]'
    args = {
        "query": terms,
        "page[size]": 500,
        "fields[dois]": "doi,titles,publicationYear",
    }
    api["query"](folder, "datacite", "https://api.datacite.org/dois?" + urlencode(args))
    retrieve(folder, "control", FIELD + '"207,4,165" OR "104,4,82" OR "204,4,162")')


def audit(folder, refresh):
    with (BASE / "bounds.csv").open() as f:
        known = {}
        for r in csv.DictReader(f):
            p = int(r["n"]), int(r["d"])
            known.setdefault(p, {})[r["source"]] = int(r["upper"])
    targets = [
        tuple(map(int, line.split(",")))
        for line in (BASE / "targets.csv").read_text().splitlines()[1:]
    ]
    candidates = set()
    count = 0
    with (BASE.parent.parent / "certificates/claims.csv").open() as f:
        for r in csv.DictReader(f):
            if r["q"] != "5":
                continue
            n, d, k = int(r["n"]), int(r["d"]), int(r["proved"]) + 1
            limits = known[n, d]
            best = min(int(r["upper"]), *limits.values())
            sources = "|".join(sorted(src for src, u in limits.items() if u < k)) or "-"
            tag = "N1" if best >= k else "N0"
            if int(r["prior"]) != best or r["tag"] != tag or sources != r["matches"]:
                raise ValueError(("Prior mismatch", n, k, d))
            count += 1
            if tag == "N1":
                candidates.add((n, k, d))
    if candidates != set(targets) or len(candidates) != len(targets):
        raise ValueError(("Search coverage mismatch", candidates ^ set(targets)))
    for prefix, batch_size, pattern, sep in [
        ("targets", 22, FIELD, ","),
        ("spaced", 12, WIDE, ", "),
    ]:
        for i in range(0, len(targets), batch_size):
            batch = targets[i : i + batch_size]
            tag = f"{prefix}{1+i//batch_size}"
            terms = (
                pattern
                + " OR ".join('"' + sep.join(map(str, row)) + '"' for row in batch)
                + ")"
            )
            if refresh:
                api["openalex"](folder, tag, terms)
            info = json.loads((folder / (tag + ".json")).read_text())
            found = [
                tuple(map(int, r))
                for r in re.findall(r'"(\d+), *(\d+), *(\d+)"', info["echo"])
            ]
            if sorted(batch) != sorted(found):
                raise ValueError("Search terms changed")
            if info["total"] or info["rows"]:
                raise ValueError(("Review results", tag))
    control = json.loads((folder / "control.json").read_text())
    if not any("207,4,165" in item[1] for item in control["rows"]):
        raise ValueError("Control record missing")
    print(
        "GF(5) prior comparisons",
        count,
        "targeted searches",
        len(targets),
        "in both formats",
    )


if __name__ == "__main__":
    refresh = len(sys.argv) > 1
    folder = Path(sys.argv[1]) if refresh else BASE / "queries"
    if refresh:
        folder.mkdir(exist_ok=False)
        scan(folder)
    audit(folder, refresh)
