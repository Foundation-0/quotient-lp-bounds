"""Independent audit by zero-set counting and diagonalization over F3.

For D=C^perp, projection to any t<d coordinates is onto. Otherwise a
nonzero linear relation there would give a word of C of weight <=t.
Thus summing binom(n-j,t) over weights j of all words of D counts
binom(n,t)*3^(dim(D)-t) pairs (word, chosen t zeros).  The coefficient
of z^i in (1-z)^n * (1+3z/(1-z))^(n-j) is the i-th Krawtchouk value.
This gives a way of checking rays from zero-set moments alone.

Weight mod 3 on D is the restriction of sum x_i^2. Diagonalize over F3
by splitting off a line of nonzero norm until the form vanishes (if
all norms vanish, polarization gives zero). Each diagonal entry s adds
0 once and s twice to the previous distribution of norms. Test even
the forms excluded by potential additional geometric restrictions.
"""
import hashlib
import json
import re
from fractions import Fraction
from math import comb
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PIN = "1e7bdb0dff6e02516a19c7800ce9001aa1425b48e91ee9b29af8661089568dd5"


def check(condition, reason):
    if not condition:
        raise ValueError(reason)


def counts(m):
    histograms = {(1, 0, 0)}
    for _ in range(m):
        histograms = {
            tuple(h[i] + 2*h[(i-s) % 3] for i in range(3))
            for h in histograms for s in range(3)
        }
    check(all(sum(h) == 3**m for h in histograms), "mass mismatch")
    return histograms


def grassl():
    raw = (ROOT / "prior_art/grassl/gf3.html").read_bytes()
    check(hashlib.sha256(raw).hexdigest() == PIN, "table hash mismatch")
    cells = {}
    for n, k, v in re.findall(rb'title="n=(\d+), k=(\d+)"[^>]*>([\d-]+)</A>', raw):
        endpoints = list(map(int, v.split(b"-")))
        cells[int(n), int(k)] = (endpoints[0], endpoints[-1])
    check(len(cells) == 243*244//2, "incomplete table")
    return cells


def audit(row, table):
    n, k, d = row["n"], row["k"], row["d"]
    m = n-k
    check(1 <= d-1 <= m < n, "invalid OA parameters")
    lo, hi = (max(t for t in range(1, n+1) if table[n, t][i] >= d) for i in (0, 1))
    check(lo < k <= hi, "no improvement over pinned table")
    histograms = counts(m)
    best = {h: Fraction(0) for h in histograms}
    for p, w, val in row["rays"]:
        check(len(p) == 3 and len(w) == d-1 and val > 0, "ray shape")
        check(all(type(z) is int for z in [*p, *w, val]), "non-integer data")
        # Expand the ray using the zero-set basis binom(n-j,t).
        coeff = [
            3**t * sum((-1)**(i-t)*comb(n-t, i-t)*w[i-1]
                       for i in range(max(t, 1), d))
            for t in range(d)
        ]
        check(sum(c*comb(n, t)*3**(m-t) for t, c in enumerate(coeff)) == 0,
              "nonzero aggregate of polynomial part")
        values = [
            p[j % 3] + sum(c*comb(n-j, t) for t, c in enumerate(coeff))
            for j in range(n+1)
        ]
        check(values[0] == val and min(values[1:]) >= 0, "column or zero-word error")
        # The aggregate over all dual words would be p.h, and >=val.
        for h in histograms:
            margin = val - sum(a*b for a, b in zip(p, h))
            best[h] = max(best[h], Fraction(margin, val))
    check(min(best.values()) > 0, f"uncovered norm distribution at {(n,k,d)}")
    print(n, k, d, lo, hi, k-1, len(histograms), len(row["rays"]), min(best.values()))
    return len(histograms)


def main():
    table = grassl()
    rows = json.loads((ROOT / "certificates/gauss.json").read_bytes())
    check(rows and len(set((r["n"], r["d"]) for r in rows)) == len(rows), "case list")
    print("n k d Grassl_lo Grassl_hi proved_hi norm_histograms rays min_best_normalized_margin")
    total = sum(audit(r, table) for r in rows)
    print(f"PASS {len(rows)} cases, {total} norm histograms, {sum(len(r['rays']) for r in rows)} rays")


if __name__ == "__main__":
    main()
