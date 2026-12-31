"""Construct exact duals and integer certificates for the Grassmann grid."""

import json
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import comb
from pathlib import Path


@cache
def g(q, n, r):
    if r < 0 or r > n:
        return 0
    if not r:
        return 1
    return g(q, n - 1, r - 1) + q**r * g(q, n - 1, r)


def delsarte(q, n, k, delta):
    # Gram-Schmidt against the distance distribution in the whole Grassmannian.
    I = range(k + 1)
    weights = [q ** (i * i) * g(q, k, i) * g(q, n - k, i) for i in I]

    def inner(x, y):
        return sum(w * a * b for w, a, b in zip(weights, x, y))

    orth = []
    for r in I:
        f = [F(g(q, k - i, r)) for i in I]
        for u in orth:
            coef = inner(f, u) / inner(u, u)
            f = [a - coef * b for a, b in zip(f, u)]
        orth.append([a / f[0] for a in f])
    target = [F(g(q, k - i, max(k + 1 - delta, 0))) for i in I]
    raw = [inner(target, u) / inner(u, u) for u in orth]
    return [str(a / raw[0]) for a in raw]


def restricted(q, n, k, delta):
    # With an entire lifted MRD subcode on the first k columns.
    if n < 2 * k or k < 3:
        return None
    m = n - k
    lifted = q ** (m * (k + 1 - delta))
    if delta == k:
        extra = g(q, m, 1) // g(q, k, 1)
    elif delta == k - 1:
        if k == 3:
            extra = g(q, m, 2)
        elif m == 4:
            extra = 1
        else:
            extra = upper(q, m, 4, min(m - 3, 3))["upper"]
    elif k == 4 and delta == 2:
        extra = g(q, m, 2) * (g(q, n - 2, 1) - g(q, m - 2, 1)) // (q + 1) + g(q, m, 3) // g(q, 4, 3)
    else:
        raise ValueError
    return lifted + extra


def adic(q, k, mass):
    # Canonical S_q(k-1) expansion of a divisible length.
    digits = []
    for i in range(k, 1, -1):
        digit = mass % q
        digits.append(digit)
        mass = (mass - digit * g(q, i, 1)) // q
    return digits + [mass]


def line_obstruction(q, h, D, m):
    T = q**h
    t = ((q - 1) * D + m) % T
    gap = t * (T - t) - (q - 1) * m * (D - m * g(q, h, 1))
    if gap > 0:
        return ["variance", gap]
    # Reduce the cubic on a line to its corners by multi-affinity.
    a = (q - 1) * D % T
    C = (q - 1) * D - (T - 2 * a) - (q - 2)
    values = []
    for i in range(q + 2):
        triple = 6 * sum(comb(i, j) * comb(q + 1 - i, 3 - j) * m**j for j in range(4))
        values.append(g(q, h - 1, 1) * triple - C * (q + 1 + i * (m - 1)) + (q + 1) * a * (T - a))
    return ["cubic", min(values)] if min(values) > 0 else None


@cache
def upper(q, n, d, k):
    h = min(k, n - k)
    delta = d // 2
    dual = delsarte(q, n, h, delta)
    if delta > h:
        a = None
        U = 1
        proof = ["diameter"]
    else:
        a = 1 if h == delta else upper(q, n - 1, d, h - 1)["upper"]
        P, V = g(q, n, 1), g(q, h, 1)
        U = P * a // V
        proof = ["incidence"]
        while U:
            D = P * a - V * U
            coeff = adic(q, h, D)
            if D == 0:
                break
            if coeff[-1] < 0:
                proof = ["length", D, coeff]
            elif delta == h:
                T = q**h
                t = ((q - 1) * D + 1) % T
                gap = t * (T - t) - (q - 1) * (D - 1)
                if gap <= 0:
                    break
                proof = ["holes", D, gap]
            elif delta == h - 1 and (P - 1) == (V - 1) * a:
                tests = [line_obstruction(q, h, D, m) for m in range(1, D // V + 1)]
                if not all(tests):
                    break
                proof = ["lines", D, tests]
            else:
                break
            U -= 1
    return {
        "q": q,
        "n": n,
        "k": k,
        "d": d,
        "dual": dual,
        "section": a,
        "upper": U,
        "exclusion": proof,
        "lmrd": restricted(q, n, k, delta),
    }


def main():
    results = [upper(q, n, d, k) for q, n, d, k in product(range(2, 6), range(6, 14), (4, 6), (3, 4))]
    results += [upper(q, n, 4, 2) for q in range(2, 6) for n in range(4, 13)]
    for r in results:
        print(*(r[c] for c in ("q", "n", "d", "k", "upper", "exclusion")))
    Path("certificates/subspace_upper.json").write_text(json.dumps(results, indent=1) + "\n")


if __name__ == "__main__":
    main()
