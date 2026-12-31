"""Refine the codimension two lattice test by incidences of uncovered lines."""

from math import isqrt
import sys
from pathlib import Path

if __name__ == "__main__":
    sys.path.insert(0, str(Path(__file__).resolve().parent))
from published import points, upper


def comb2q(q, n):
    return points(q, n) * points(q, n - 1) // (q + 1) if n >= 2 else 0


def pair_test(q, n, k, M):
    N, V, L = points(q, n), points(q, k), points(q, k - 1)
    A, rem = divmod(points(q, n - 1), L)
    if rem:
        raise ValueError("requires an integral spread section")
    D = N * A - M * V
    if D <= 0:
        return None
    Z, z = comb2q(q, n), comb2q(q, n - k)
    b = M * z // Z
    w0, w1 = comb2q(q, n - 2 * k), comb2q(q, n - 2 * k + 1)
    weight = w1 - w0
    # Constant in sum (B-b)(B-b-1), treating y=Q-D as the variable.
    base = (
        M * (M - 1) * w0
        + (N * A * (A - 1) - 2 * (A - 1) * D) * weight
        - 2 * b * M * z
        + b * (b + 1) * Z
    )
    if base >= 0 or weight <= 0:
        return None
    y = 2 * ((-base + 2 * weight - 1) // (2 * weight))  # sum r(r-1) is even
    cert = dict(M=M, D=D, A=A, b=b, base=base, weight=weight, y=y)
    discr = (D - 1) ** 2 - 4 * (V - 1) * y
    if discr < 0:
        return dict(cert, test="degree", gap=-discr)
    root = isqrt(discr)
    lo = max(1, (D - 1 - root + 2 * (V - 1) - 1) // (2 * (V - 1)))
    hi = min(D // V, (D - 1 + root) // (2 * (V - 1)))
    if hi < lo:
        return dict(cert, test="integer degree", gap=lo - hi)
    # Pairs of excesses have total weight at most E(E+1)-Y.
    # On the line side use X=(q+1)Y/D and Cauchy.
    if (q + 1) * y < D * (hi - 1):
        return None
    split = (lo + hi) // 2
    gaps = []
    for m in (lo, split):
        E = D - 1 - (V - 1) * m
        gaps.append(L * y * ((q + 1) * y - D * (m - 1)) - D * (E * (E + 1) - y))
    for m in (split, hi):
        E = D - 1 - (V - 1) * m
        gaps.append(2 * (m - 1) * L * ((q + 1) * y - D * (m - 1)) - (q + 1) * (E * (E + 1) - y))
    if min(gaps) > 0:
        return dict(cert, test="pair split", interval=[lo, split, hi], gaps=gaps)
    return None


def certificate(q, n, k):
    start = upper(q, n, 2 * k - 2, k)
    if (n - 1) % (k - 1) or not pair_test(q, n, k, start):
        return None
    a, b = 0, 1
    while b < start and pair_test(q, n, k, start - b):
        a, b = b, b * 2
    while b - a > 1:
        c = (a + b) // 2
        if pair_test(q, n, k, start - c):
            a = c
        else:
            b = c
    return pair_test(q, n, k, start - a)
