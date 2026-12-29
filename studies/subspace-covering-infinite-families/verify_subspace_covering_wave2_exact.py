#!/usr/bin/env python3
"""Standalone exact audit. R4 runs this entry point without site project imports."""

import ast
import csv
import hashlib
import io
import os
import re
import sys
from collections import Counter
from pathlib import Path

os.environ["CUDA_VISIBLE_DEVICES"] = ""
ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
from search.lean_data import finite, covering
import verify_cover
import verify_upper
import verify_subspace


def require(p, reason):
    if not p:
        raise ValueError(reason)


def ledger(write=False):
    def read(name):
        with (ROOT / "results" / name).open(newline="") as stream:
            return list(csv.DictReader(stream))

    grid = verify_cover.GRID
    successes = []
    all_rows = []
    for key, dual, prior in zip(
        grid, read("covering_lower.csv"), read("covering_comparators.csv"), strict=True
    ):
        for row in (dual, prior):
            require(tuple(int(row[k]) for k in ("q", "n", "R")) == key, "missing covering comparator")
        L = max(int(prior["L"]), int(prior["alt_L"] or 0))
        value = int(dual["bound"])
        U = min(int(prior["U"]), int(prior["alt_U"] or prior["U"]))
        require(value <= U and L <= U, "interval")
        if value > L:
            grade = "N1" if prior["Keri_L"] else "UNRATED"
        else:
            grade = "N0" if value == L else "WEAKER"
        rec = [*key, prior["L"], L, value, U, dual["T_max"], value - L, grade]
        all_rows.append(rec)
        if grade == "N1":
            successes.append(rec)
    require([tuple(r[:3]) for r in successes] == [(2, 27, 2), (4, 8, 1), (4, 10, 1)], "N1 review")
    for name, rows in [("all", all_rows), ("n1", successes)]:
        buf = io.StringIO()
        out = csv.writer(buf, lineterminator="\n")
        out.writerow("q n R published_L prior_combined L prior_U T_max difference grade".split())
        out.writerows(rows)
        path = ROOT / "results" / ("covering_" + name + "_table.csv")
        if write:
            path.write_text(buf.getvalue())
        require(path.read_text() == buf.getvalue(), "covering table")
    print("Covering lower verdicts:", dict(Counter(r[-1] for r in all_rows)))


def source_audit():
    lean = (ROOT / "lean" / "SubspaceCoveringBounds.lean").read_text()
    require(re.findall(r"^import\s+(\S+)", lean, re.M) == ["Init"], "unexpected Lean import")
    require(
        "compiled_verified" in lean
        and not re.search(r"\b(sorry|axiom|admit|native_decide|unsafe|Mathlib)\b", lean),
        "Lean status",
    )
    for chunk in (finite(), covering(), *(f.read_text() for f in sorted((ROOT/"search").glob("*.leanpart")))):
        require(lean.count(chunk) == 1, "Lean data differs from the checked certificates")
    files = sorted(ROOT.glob("*.py")) + sorted((ROOT / "search").glob("*.py"))
    for p in files:
        for node in ast.walk(ast.parse(p.read_text(), filename=str(p))):
            require(not isinstance(node, ast.Assert), "bare assertion in " + p.name)
            if p.name != "cover_lower.py":
                if isinstance(node, ast.Constant):
                    require(type(node.value) is not float, "float in " + p.name)
                if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
                    require(node.func.id != "float", "float conversion in " + p.name)
    print(
        f"Source audit: {len(files)} Python files, 0 bare assertions. Lean compiled_verified, data matched."
    )


def main():
    source_audit()
    verify_subspace.main()
    verify_cover.main()
    # Detect coordinated substitution of a different valid dual as well.
    digest = hashlib.sha256((ROOT / "certificates/covering/dual.json").read_bytes()).hexdigest()
    require(
        digest == "a7ae6921d765cebe52a2e14ab172f0ba0b6ee40b54e20693a7bb00f689b446c1",
        "changed dual ledger",
    )
    verify_upper.main()
    ledger()
    print("PASS subspace covering exact audit")


if __name__ == "__main__":
    main()
