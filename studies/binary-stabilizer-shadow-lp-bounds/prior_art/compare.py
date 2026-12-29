"""Regenerate the per-case source comparisons from the compact factual extracts."""
import csv
import json
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
grid = runpy.run_path(str(HERE / "grid_comparison.py"))["grid"]


def read(path):
    with path.open(encoding="utf-8") as stream:
        yield from csv.DictReader(stream)


def write(name, columns, records):
    with (HERE / name).open("w", encoding="utf-8") as stream:
        output = csv.writer(stream, lineterminator="\n")
        output.writerow(columns.split())
        output.writerows(records)


def key(row):
    return int(row["n"]), int(row["k"])


def main():
    table = {key(row): (int(row["lo"]), int(row["hi"]))
             for row in read(ROOT / "data/grassl.csv")}
    hi = {p: h for p, (_, h) in table.items()}
    lower = {}
    for stem in ["certbounds", "sanchez", "girard", "kocupyr", "kim", "additional_lower"]:
        for row in read(HERE / (stem + ".csv")):
            p = key(row)
            if stem in ["certbounds", "sanchez", "kocupyr", "kim"]:
                hi[p] = min(hi[p], int(row.get("hi", row.get("d"))))
            if stem in ["certbounds", "sanchez", "girard", "additional_lower"]:
                d = int(row.get("lo", row.get("d")))
                lower.setdefault(p, set()).add((d, row.get("source", stem)))
    accepted = []
    for row in read(ROOT / "construction/provenance.csv"):
        p = key(row)
        d = int(row["d"])
        if table[p][0] >= d:
            continue
        hits = sorted(source for j, source in lower.get(p, set()) if j >= d)
        if not hits:
            # Select the nearest already public parent, allowing decrease
            # of the logical dimension and appending frozen qubits.
            n, k = p
            parents = sorted(
                (n - a + b - k, a, b, source)
                for (a, b), entries in lower.items()
                if a <= n and b >= k and k > 0
                for j, source in entries if j >= d
            )
            if parents:
                _, a, b, source = parents[0]
                hits.append(f"{source}({a}/{b})")
        accepted.append((*p, d, "|".join(hits)))
    write("lower_matches.csv", "n k d located", sorted(accepted))
    # A hypothetical pure code may be punctured j times, dimension reduced
    # and then padded. Include j=0, which also applies to degenerate codes.
    cap = dict(hi)
    for n in range(256, 0, -1):
        for k in range(1, n + 1):
            cap[n, k] = min(cap[n, k], cap.get((n + 1, k), 257),
                            cap[n, k - 1] if k > 1 else 257)
    rows = []
    for n, r, d, *_ in json.loads((ROOT / "certificates/frontier.json").read_text()):
        k = n - r
        via_pure = min(cap[n-j, k+j] + j
                       for j in range(d-2) if 2*j <= r)
        sign, ratio = grid(n, r, d)
        rows.append((n, k, d, hi[n, k], cap[n, k], via_pure, sign, ratio))
    write("upper_matches.csv", "n k excluded_d direct_hi padded_hi pure_hi grid_sign grid_ratio", sorted(rows))


if __name__ == "__main__":
    main()
