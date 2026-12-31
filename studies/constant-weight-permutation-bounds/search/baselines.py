"""Extract Brouwer's grids from saved responses into numerical records."""

import csv
import re
import sys
from pathlib import Path
from bs4 import BeautifulSoup

src = Path(sys.argv[1])


def read(page):
    doc = BeautifulSoup((src / page).read_text(), "lxml")
    for sup in doc.find_all("sup"):
        sup.replace_with("^" + sup.text if page.startswith("binary") else "")
    return doc.find_all("table")


def grid(table):
    return [
        [re.sub(r"\s+", "", c.text) for c in row.find_all(["td", "th"])]
        for row in table.find_all("tr")
    ]


def parse(s, lower=False):
    def number(x):
        return 2 ** int(x[2:]) if x.startswith("2^") else int(x)

    parts = s.strip(".").split("-")
    return number(parts[0]), ("" if not parts[-1] or lower and "." not in s else number(parts[-1]))


rows = {}
for row in grid(read("binary-1.html")[0]):
    if row[0].isdigit() and int(row[0]) <= 28:
        for d, s in zip(range(4, 13, 2), row[2:]):
            rows["bin", int(row[0]), d, 0] = parse(s)
tables = read("Andw.html")


def put(n, d, w, s, lo=False):
    if n <= 36 and s:
        key = ("cw", n, d, w)
        value = parse(s, lo)
        if key in rows and rows[key] != value:
            print("repeated cell", key, rows[key], value)
            value = (max(rows[key][0], value[0]), rows[key][1] or value[1])
        rows[key] = value


for d, ix in zip(range(4, 13, 2), (0, 3, 7, 14, 18)):
    g = grid(tables[ix])
    for row in g[1:]:
        if row[0].isdigit():
            for w, s in zip(g[0][1:], row[1:]):
                put(int(row[0]), d, int(w), s, d == 4)
for ix, d, w in [
    (1, 4, 3),
    (1, 4, 4),
    (2, 4, 5),
    (4, 6, 4),
    (5, 6, 5),
    (6, 6, 6),
    (8, 8, 5),
    (9, 8, 6),
    (10, 8, 7),
    (11, 8, 8),
    (15, 10, 6),
    (16, 10, 7),
    (17, 10, 8),
    (19, 12, 7),
    (20, 12, 8),
    (21, 12, 12),
]:
    g = grid(tables[ix])
    for n, s in zip(g[0], g[w - 2 if ix == 1 else 1]):
        if n.isdigit():
            put(int(n), d, w, s, ix in (2, 11, 21))
with open("prior_art/brouwer.csv", "w", newline="") as out:
    writer = csv.writer(out, lineterminator="\n")
    writer.writerow(["family", "n", "d", "w", "lower", "upper"])
    for key in sorted(rows):
        writer.writerow([*key, *rows[key]])
