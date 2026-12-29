"""Moment tests involving actual projective planes in both orientations."""

import sys
from pathlib import Path

if __name__ == "__main__":
    sys.path.insert(0, str(Path(__file__).resolve().parent))
from published import points


def tests(row):
    q, n, k, M, D, Y = (row[key] for key in ("q", "n", "k", "M", "D", "Y"))
    N, V, L = points(q, n), points(q, k), points(q, k - 1)
    A, rem = divmod(D + M * V, N)
    if rem:
        raise ValueError("degree")
    delta = points(q, n - 1) - L * A
    Q = D + Y

    def g3(i):
        if i < 3:
            return 0
        return points(q, i) * points(q, i - 1) * points(q, i - 2) // ((q + 1) * points(q, 3))

    size = g3(n)
    P = N * A * (A - 1) - (2 * A - 1) * D + Q

    def gap(total, pairs):
        b = total // size
        return [total, pairs, b, pairs - 2 * b * total + b * (b + 1) * size]

    # Dual planes, counting containing dual codewords.
    dual = gap(M * g3(n - k), P * g3(n - 2 * k + 1) + (M * (M - 1) - P) * g3(n - 2 * k))
    # Primal planes, counting uncovered lines inside each plane.
    holes, r = divmod(N * delta + L * D, q + 1)
    if r or delta < 0 or holes < 0:
        raise ValueError("line count")
    meeting = N * delta * (delta - 1) + L * (2 * delta - 1) * D + L * L * Q
    primal = gap(holes * points(q, n - 2), meeting)
    return dict(q=q, n=n, k=k, M=M, planes=size, primal=primal, dual=dual)
