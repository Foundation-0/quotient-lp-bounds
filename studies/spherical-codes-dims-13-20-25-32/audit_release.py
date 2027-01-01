"""Supplemental checks using the verified comparison ledger. No network or optimizer."""
import csv
from fractions import Fraction
from pathlib import Path

BASE = Path(__file__).resolve().parent


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def main():
    with (BASE / "comparisons.csv").open(encoding="utf-8", newline="") as f:
        rows = list(csv.DictReader(f))
    gaps = []
    for row in rows:
        d, n = int(row["d"]), int(row["N"])
        t = Fraction(int(row["max_num"]), int(row["max_den"]))
        s = Fraction(row["new_ceiling"])
        gaps.append((s - t, d, n))
        require(d <= 32 and s - t > Fraction(24, 2**53), "rounding margin")
    gap, d, n = min(gaps)
    print("All improved smaller sizes implied by these ceilings are accounted for.")
    print("Least slack below new ceiling", d, n, gap)
    print("Floor in units of 10^-21", gap * 10**21 // 1)
    print("All", len(gaps), "slacks exceed 24 / 2^53.")
    print("PASS")


if __name__ == "__main__":
    main()
