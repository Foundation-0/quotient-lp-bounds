#!/usr/bin/env python3
"""Recount the original verified claims against monotone-closed distance ceilings."""
import csv
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def check(condition, reason):
    if not condition:
        raise ValueError(reason)


def read(path):
    with (ROOT / path).open(newline="") as file:
        return list(csv.DictReader(file))


closed, raw = {}, {}
for q in (2, 4, 5):
    for row in read(f"data/gf{q}.csv"):
        n, k, hi = (int(row[key]) for key in ("n", "k", "hi"))
        raw[q, n, k] = hi
    for Q, n, k in sorted(raw):
        if Q == q:
            closed[q, n, k] = min(raw[q, n, k], closed.get((q, n, k-1), n))

hist, counts, removed = Counter(), Counter(), []
rows = read("certificates/claims.csv")
for row in rows:
    q, n, d, up, proved = (int(row[key]) for key in ("q", "n", "d", "upper", "proved"))
    check(up == max(k for k in range(1, n+1) if raw[q, n, k] >= d), "raw inversion")
    upper = max(k for k in range(1, n+1) if closed[q, n, k] >= d)
    improvement = upper - proved
    if improvement <= 0:
        check(row["tag"] == "N0" and proved != int(row["lower"]), "scope of removed row")
        removed.append((q, n, d))
    else:
        hist[improvement] += 1
        counts[q, row["tag"]] += 1

check(len(rows) == 3103, "archive count")
check(removed == [(5,87,32),(5,87,33),(5,87,34),(5,88,34),(5,88,35),
                  (5,90,34),(5,90,35),(5,90,36)], "excluded comparisons")
check(counts == {(2,"N0"):6,(2,"N1"):84,(4,"N0"):502,(4,"N1"):49,
                 (5,"N0"):2430,(5,"N1"):24}, "corrected counts")
check(hist == {1:2213,2:813,3:69}, "corrected steps")
print("PASS 3095 strict reductions, 2938 N0, 157 N1, 4046 dimension steps")
