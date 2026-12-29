"""Cross-check the exact-value index and the matrices printed in the report."""

import csv
import io
import json
from pathlib import Path
import re
import sys

root = Path(__file__).resolve().parents[1]
report = root / "REPORT.md"
eq = root / "certificates/equalities.csv"
generators = {
    (q, n, k, d): g
    for q, n, k, d, g in json.loads((root / "witnesses/core.json").read_text())
}


def require(ok):
    if not ok:
        raise ValueError("headline mismatch")


def index():
    counts = {}
    for line in (root / "verification/audit.txt").read_text().splitlines():
        if re.fullmatch(r"[2789]( [0-9]+){4}", line):
            q, n, k, d, w = map(int, line.split())
            counts[q, n, k, d] = w
    require(len(counts) == 97 and counts.keys() == generators.keys())
    buf = io.StringIO()
    writer = csv.writer(buf, lineterminator="\n")
    writer.writerow(("q", "n", "d", "lower", "upper", "proved", "tag", "method", "A_d"))
    chosen = []
    with (root / "certificates/claims.csv").open() as f:
        for r in csv.DictReader(f):
            if r["proved"] != r["lower"]:
                continue
            key = tuple(int(r[u]) for u in ("q", "n", "proved", "d"))
            writer.writerow(
                [
                    r[i]
                    for i in (
                        "q",
                        "n",
                        "d",
                        "lower",
                        "upper",
                        "proved",
                        "tag",
                        "method",
                    )
                ]
                + [counts.pop(key)]
            )
            if r["tag"] == "N1":
                chosen.append(key)
    require(not counts and len(chosen) == 10)
    return buf.getvalue(), sorted(chosen)


def appendix(chosen):
    G = generators[2, 178, 163, 5]
    require(all(int(row[:163], 2) == 1 << (162 - i) for i, row in enumerate(G)))
    require(generators[2, 179, 163, 6] == [s + str(s.count("1") % 2) for s in G])
    T = [int(s[163:], 2) for s in G]
    H = T + [1 << j for j in reversed(range(15))]
    require(len({0, *H, *(x ^ y for i, x in enumerate(H) for y in H[:i])}) == 15932)
    require(H[0] ^ H[1] ^ H[2] ^ H[149] ^ H[163] == 0)
    vals = [f"{x:04x}" for x in T]
    lines = (
        ["", "```text"]
        + [" ".join(vals[i : i + 16]) for i in range(0, 163, 16)]
        + ["```", ""]
    )
    lines += [
        r"The remaining matrices use one digit per field symbol. Use arithmetic modulo seven at GF(7). For GF(8) take the three bits in increasing order as coefficients of $1,X,X^2$ modulo $X^3+X+1$. For GF(9) read $a+3b$ as $a+bu$ with $u^2=-1$ and $0\le a,b<3$."
    ]
    for q, n, k, d in chosen:
        if q == 2:
            continue
        lines += [
            "",
            f"**GF({q}), length {n}, minimum {d}**",
            "",
            "```text",
            *generators[q, n, k, d],
            "```",
        ]
    return "\n".join(lines) + "\n"


text, keys = index()
tail = appendix(keys)
if sys.argv[1:] == ["--emit"]:
    with eq.open("x") as f:
        f.write(text)
    with report.open("a") as f:
        f.write(tail)
else:
    require(eq.read_text() == text and report.read_text().endswith(tail))
    small = (
        (root / "audit/SPLIT.md")
        .read_text()
        .split("## Eight short proofs")[1]
        .split("## A four-general")[0]
    )
    require(small[small.index("| $q$ |") :].strip() in report.read_text())
    for row in csv.DictReader(io.StringIO(text)):
        if row["tag"] == "N1":
            q, n, k, d, u, w = [
                int(row[t]) for t in ("q", "n", "proved", "d", "upper", "A_d")
            ]
            require(
                f"| {q} | {n} | {d} | {k}–{u} | **{k}** | {w:,} |" in report.read_text()
            )
    print("PASS 97 exact rows, 10 headline witnesses, 8 split proofs in report")
