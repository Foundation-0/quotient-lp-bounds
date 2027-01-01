"""Recheck ALL first-layer optimal pairs in a discovery work directory.
Additional moment screens are diagnostics, never nonexistence tests by themselves."""

from math import comb
from pathlib import Path
from collections import Counter
import csv, runpy, sys

root = Path(__file__).resolve().parents[1]
ver = runpy.run_path(str(root / "verify_grand_slam_duals.py"))
check = ver["check"]
work = Path(sys.argv[1])


def read(q, prefix):
    path = work / f"{prefix}{q}.jsonl"
    if path.exists():
        with path.open() as f:
            for l in f:
                yield ver["parse"](l)


def screen(q, n, k, d, z):
    # At the greatest dimension still allowed by both caps, move the
    # ordinary LP optimum towards the unit mass at 0 to attain size q^k.
    K = ver["polynomials"](q, n)
    M = q**k
    den = sum(z[2].values())
    A = {int(i): v * (M - 1) for i, v in z[2].items() if v}
    A[0] = den
    B = [sum(row[j] * a for j, a in A.items()) for row in K]
    scale = M * den
    check(
        B[0] == scale and min(B) >= 0 and sum(B) == scale * q ** (n - k),
        "model scaling",
    )
    # Necessary linear and integrality tests for this particular spectrum.
    result = []

    def mark(ok, name):
        if not ok:
            result.append(name)

    for w in A:
        if (
            0 < w
            and w * (q - 1) < q * d
            and ver["leaf"](q, n - w, k - 1, d - w * (q - 1) // q)
        ):
            result.append("elementary residual")
            break
    if q == 2:
        bias = sum(v * (-1) ** (j // 2) for j, v in A.items())
        rank = list(ver["ranks"](q, n, k))
        mark(
            any(bias == den * u * 2 ** (k - (k - h) // 2) for h, u in rank),
            "binary bias",
        )
        # For each parity axis take orders just below and at the fiber boundary.
        h = n - k
        found = False
        for i in {max(1, d // 2 - 1), d // 2}:
            moment = sum(
                v * ver["phase"](q, n, "B", j, i) * K[i][j] for j, v in enumerate(B)
            )
            eps = 1 if moment >= 0 else -1
            if not any(
                abs(moment) <= scale * ver["shift_cost"](q, n, d, h, h - ell, u, i, eps)
                for ell, u in rank
            ):
                found = True
        mark(not found, "binary signed shifts")
    else:
        # A full-residue linear price test with price j mod q on D.
        b = q ** (n - k)
        R = [sum(B[i::q]) for i in range(q)]
        R[0] -= scale
        mark(
            sum(i * r for i, r in enumerate(R))
            >= scale
            * max((q - 1) * i + (b // q - 1) * (-i % q) for i, r in enumerate(R) if r),
            "line price",
        )
        if q in (8, 9):
            p = 2 if q == 8 else 3
            counts = [sum(B[i::p]) for i in range(p)]
            mark(
                min(x for x in counts if x) >= scale * q ** max(0, n - k - p + 1),
                "subfield support",
            )
        i = (d + 1) // 2
        ell = d - i
        mark(
            sum(v * x * y for v, x, y in zip(B, K[i], K[ell]))
            <= scale * b * K[ell][0] * ((q - 1) * n // i),
            "shifted product",
        )
    return result


def field(q):
    opt = {}
    for prefix in ("advance", "precise", "tableau"):
        for n, k, d, z in read(q, prefix):
            opt[n, d] = z
    with (root / "certificates/coverage.csv").open() as f:
        grid = {
            (int(r["n"]), int(r["d"])): tuple(
                int(r[i]) for i in ("lower", "upper", "lp_floor")
            )
            for r in csv.DictReader(f)
            if int(r["q"]) == q
        }
    counts = Counter()
    for n, k, d, z in read(q, "base"):
        low, high, m = grid.pop((n, d))
        check(k == high, "target")
        if q == 2 and d % 2:
            n, d = n + 1, d + 1
        z = z or opt[n, d]
        check(q**m * z[1] <= z[0], "LP floor")
        ver["optimal"](q, n, m + 1, d, [], z)
        counts["exact LP"] += 1
        if m > low:
            counts["models"] += 1
            counts.update(screen(q, n, min(m, k), d, z))
    check(not grid, "unfinished sweep")
    print("PASS", q, sorted(counts.items()), flush=True)


for q in (2, 7, 8, 9):
    field(q)
