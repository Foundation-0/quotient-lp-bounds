"""List the cells in the two discovery passes, including unsuccessful targets."""

import csv
import json
from pathlib import Path
from hunt import targets, D

first = {(n, r, d) for n, r, d, hard in targets()}
second = set()
for d in range(5, 23):
    for r in range(9, 85):
        eligible = [
            n for n in range(r + 1, 257) if D[n, n - r][0] < d == D[n, n - r][1]
        ]
        if eligible and eligible[-1] < 256 and (d > 10 or r <= 4 * d + 2):
            second.update((n, r, d) for n in eligible[-3:])
won = {tuple(a[:3]) for a in json.loads(Path("certificates/frontier.json").read_text())}
if won - (first | second):
    raise ValueError("unaccounted proof")
with Path("search/targets.csv").open("w") as stream:
    writer = csv.writer(stream, lineterminator="\n")
    writer.writerow(
        [
            "n",
            "k",
            "excluded_if_successful",
            "first_pass",
            "second_pass_set",
            "in_frontier",
        ]
    )
    for key in sorted(first | second):
        n, r, d = key
        writer.writerow(
            [n, n - r, d, int(key in first), int(key in second), int(key in won)]
        )
