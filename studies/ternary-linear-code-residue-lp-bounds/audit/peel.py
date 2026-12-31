"""Attach diagnostics to the verified rows. Only the separate kernel proves bounds."""

import csv
import gzip
import json
from functools import lru_cache
from pathlib import Path
from math import comb
import sys

root = Path(__file__).resolve().parents[1]
cert = root / "certificates"


def get(name):
    return json.loads((cert / (name + ".json")).read_text())


def series(v):
    return " ".join(str(i) for i in v)


def row_label(n, k, d):
    return f"[{n},{k},{d}]"


@lru_cache(4)
def K(n):
    rows = [[1] * (n + 1), [2 * n - 3 * i for i in range(n + 1)]]
    for j in range(1, n):
        rows.append(
            [
                ((rows[1][i] - j) * rows[j][i] - 2 * (n + 1 - j) * rows[j - 1][i])
                // (j + 1)
                for i in range(n + 1)
            ]
        )
    return rows


def depend(n, k, d, ex):
    result = []
    for i in ex:
        m, h, f = n - i, k - 1, d - 2 * i // 3
        if sum((f + 3**j - 1) // 3**j for j in range(h)) > m:
            kind = "Griesmer"
        elif 3**h * sum(2**t * comb(m, t) for t in range((f + 1) // 2)) > 3**m:
            kind = "Hamming"
        elif m >= 21 and m - h <= 5 and f >= 4:
            kind = "cap"
        else:
            kind = aux[m, h, f][0]
        result.append(f"{i} -> {row_label(m, h, f)} {kind}")
    return " | ".join(result)


def peel():
    out = csv.writer(sys.stdout, lineterminator="\n")
    out.writerow(
        [
            "n",
            "d",
            "excluded_k",
            "method",
            "ordinary_optimum",
            "residual_derivations",
            "bad_columns_without_exclusions",
            "active_orders",
            "tight_weights_or_ray_count",
            "extra_step",
        ]
    )
    for row in csv.DictReader((cert / "claims.csv").read_text().splitlines()):
        n, k, d = int(row["n"]), int(row["old_k_upper"]), int(row["d"])
        u = int(row["proved_k_upper"]) + 1
        F = K(n)
        method = row["method"]
        ex = (
            []
            if row["residual_zeros"] == "-"
            else list(map(int, row["residual_zeros"].split()))
        )
        bad = orders = description = extra = ""
        if method in ["LP", "Res"]:
            z = ordinary[n, k, d] if method == "LP" else boost[n, k, d]
            t, den, a, alpha, v = z
            orders = series(j for j, c in v.items() if c)
            description = series(i for i, c in a.items() if c)
            bad = series(
                i for i in ex if den + sum(c * F[int(j)][i] for j, c in v.items()) > 0
            )
            extra = "positive primal support listed"
        elif method in ["Primal", "Extend"]:
            rays = primal[n, k, d]
            bad = series(
                i
                for i in ex
                if any(
                    p[i % 3] + sum(c * F[int(j)][i] for j, c in w.items()) < 0
                    for p, w, z in rays
                )
            )
            orders = series(
                sorted({int(j) for p, w, z in rays for j, c in w.items() if c})
            )
            description = len(rays)
            if method == "Extend":
                typ, exc, z = aux[n + 1, k, d + 1]
                extra = (
                    "rank one -> "
                    + row_label(n + 1, k, d + 1)
                    + " "
                    + typ
                    + " "
                    + depend(n + 1, k, d + 1, exc)
                )
        elif method == "Puncture":
            extra = "puncture to " + row_label(n - 1, k, d - 1)
        elif method == "Lines":
            extra = (
                "See line proof. Weights 64 to 66 also require puncturing to [13,5,7]."
            )
        else:
            rays = dual[n, k, d]
            description = len(rays)
            orders = series(
                sorted({i for ray in rays for i, c in enumerate(ray[1], 1) if c})
            )
            if method != "Gauss":
                extra = "twisted orders " + series(
                    sorted({i for _, _, L, _ in rays for i, a, s, c in L})
                )
        out.writerow(
            [
                n,
                d,
                u,
                method,
                front[n, d],
                depend(n, k, d, ex) if method != "Lines" else "",
                bad,
                orders,
                description,
                extra,
            ]
        )


if __name__ == "__main__":
    aux = {(n, k, d): (ty, ex, z) for n, k, d, ty, ex, z in get("dependencies")}
    boost = {(n, k, d): z for n, k, d, ex, z in get("residual")}
    primal = {(n, k, d): z for n, k, d, ex, b, mode, z in get("primal")}
    dual = {
        (a["n"], a["k"], a["d"]): a["rays"]
        for f in ["gauss", "fourier", "johnson"]
        for a in get(f)
    }
    front = {
        (int(r["n"]), int(r["d"])): r["ordinary_max"]
        for r in csv.DictReader((cert / "frontier.csv").read_text().splitlines())
    }
    with gzip.open(cert / "frontier.jsonl.gz", "rt") as inp:
        ordinary = {(n, k, d): z for n, k, d, z in map(json.loads, inp)}
    peel()
