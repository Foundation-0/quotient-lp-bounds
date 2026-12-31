"""Search for both sides of the two-point LP. Run the independent verifier after generation."""
from fractions import Fraction as Q
from math import gcd, lcm
from pathlib import Path
import json

BITS = 320
ONE = 1 << BITS
TOL = ONE >> 180
HALF = Q(1, 2)
OUT = Path(__file__).resolve().parents[1] / "certificates"


def primitive(a):
    denom = lcm(*(x.denominator for x in a))
    scaled = [int(x * denom) for x in a]
    common = gcd(*scaled)
    return [v // common for v in scaled]


def exceptional(d):
    # Sharp polynomial (x+1)(x-1/2) times the squares at interior contacts.
    points = [-1, -HALF, 0, HALF]
    weights = [1, 56, 126, 56]
    if d == 24:
        points = [-1, -HALF, -Q(1, 4), 0, Q(1, 4), HALF]
        weights = [1, 4600, 47104, 93150, 47104, 4600]
    a = [Q(1)]
    for root in points + points[1:-1]:
        b = [Q(0)] * (len(a) + 1)
        for k, value in enumerate(a):
            b[k + 1] += value * (k + d - 2) / (2*k + d - 2)
            b[k] -= value * root
            if k:
                b[k - 1] += value * k / (2*k + d - 2)
        a = b
    return primitive(a), list(zip(points, weights))


def column(d, degree, t):
    """Approximate -P_1(t),...,-P_degree(t) on an integer fixed-point grid."""
    x = int(t * ONE)
    a, b = ONE, x
    result = [-x]
    for k in range(1, degree):
        a, b = b, (((2*k + d - 2)*x*b >> BITS) - k*a) // (k + d - 2)
        result.append(-b)
    return tuple(result)


def dot(a, b):
    return sum(map(int.__mul__, a, b)) >> BITS


def exchange(d, degree=26, c=HALF, levels=60):
    """Maximize total mass subject to -sum_t w_t P_k(t) <= 1 on a moving mesh.

    Column indices below degree denote slack variables. The current basis
    inverse supplies both masses (row sums) and dual prices (column sums
    over rows with objective coefficient one).
    """
    slack = list(range(degree))
    inverse = [[ONE * (i == j) for j in slack] for i in slack]
    basic = slack[:]
    columns = inverse[:]
    points = [None] * degree
    lookup = {}

    def point(t):
        if t not in lookup:
            lookup[t] = len(columns)
            columns.append(column(d, degree, t))
            points.append(t)
        return lookup[t]

    def neighbors(step):
        for j in basic:
            if j >= degree:
                for t in (points[j] - step, points[j] + step):
                    if -1 <= t <= c:
                        yield point(t)

    base = slack + [point(Q(i, 32)) for i in range(-32, int(c*32) + 1)]
    base.append(point(c))
    for level in range(levels):
        step = Q(1, 1 << (5 + level))
        pool = set(base + basic)
        if level:
            pool.update(neighbors(step))
        for _ in range(1000):
            priced = [row for j, row in zip(basic, inverse) if j >= degree]
            dual = list(map(sum, zip(*priced))) if priced else [0]*degree
            gain, entering = max(
                (ONE - dot(dual, columns[j]) if j >= degree else -dual[j], j)
                for j in pool if j not in basic
            )
            if gain < TOL:
                more = set(neighbors(step)) - pool
                if not more:
                    break
                pool.update(more)
                continue

            slope = [dot(row, columns[entering]) for row in inverse]
            mass = [sum(row) for row in inverse]
            if min(mass) < -TOL:
                raise ArithmeticError("lost primal feasibility in search")
            _, i = min((max(0, w)*ONE // s, j)
                       for j, (w, s) in enumerate(zip(mass, slope)) if s > TOL)
            pivot = [x*ONE // slope[i] for x in inverse[i]]
            inverse = [[a - (s*b >> BITS) for a, b in zip(row, pivot)] if s else row
                       for s, row in zip(slope, inverse)]
            inverse[i] = pivot
            basic[i] = entering
        else:
            raise ArithmeticError("pivot cap")

    # Create room for rounding. Feasibility follows only from independent
    # full-interval and all-degree tests on the exported rationals.
    scale = 10**40
    a = [scale - 10**13] + [max(0, (v*scale + ONE//2) // ONE) for v in dual]
    while not a[-1]:
        a.pop()
    atoms = []
    for j, row in zip(basic, inverse):
        if j >= degree:
            w = sum(row) * (scale - 10**11) // ONE
            if w > 0:
                atoms.append((points[j], Q(w, scale)))
    return primitive(a), sorted(atoms)


def main():
    polys, measures = [], []
    for d in range(5, 49):
        a, atoms = exceptional(d) if d in (8, 24) else exchange(d)
        upper = Q(sum(a), a[0])
        lower = 1 + sum(w for _, w in atoms)
        bound = sum(a) // a[0]
        if not (bound <= lower <= upper and upper - lower < Q(1, 10**18)):
            raise ArithmeticError(f"gap at dimension {d}")
        polys.append(dict(d=d, c=str(HALF), gegenbauer=a, bound=bound))
        measures.append(dict(d=d, atoms=[[str(t), str(w)] for t, w in atoms]))
        print(d, len(a)-1, len(atoms), bound, flush=True)
    OUT.mkdir(exist_ok=True)
    for name, data in [("kissing", polys), ("moments", measures)]:
        (OUT / f"{name}.json").write_text(json.dumps(data, indent=2) + "\n", encoding="ascii")


if __name__ == "__main__":
    main()
