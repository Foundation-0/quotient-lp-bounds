#!/usr/bin/env python3
"""Check rational cube certificates and the shortfall on a quotient graph."""

from fractions import Fraction as Q
import sys


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def verify_cube(center, radius, summary_row, target_row, left, right, multiplier, diameter):
    """Match two feasible points to dual multipliers for both cube copies."""
    n = len(center)
    offsets = tuple(radius + sign * v for sign in (1, -1) for v in center)
    faces = tuple(tuple(sign * int(i == j) for j in range(n))
                  for sign in (1, -1) for i in range(n))
    columns = tuple(zip(*faces, strict=True))
    residual = tuple(c - multiplier * a for c, a in zip(target_row, summary_row, strict=True))
    u = tuple(max(sign * r, 0) for sign in (1, -1) for r in residual)
    v = tuple(max(-sign * r, 0) for sign in (1, -1) for r in residual)

    if not all(dot(p, x) <= bound for x in (left, right)
               for p, bound in zip(faces, offsets, strict=True)):
        raise ValueError("primal points outside the cube")
    if dot(summary_row, left) != dot(summary_row, right):
        raise ValueError("primal points have different summaries")
    if min(u + v) < 0:
        raise ValueError("negative face multiplier")
    for p, a, c in zip(columns, summary_row, target_row, strict=True):
        if dot(p, u) + multiplier * a != c or dot(p, v) - multiplier * a != -c:
            raise ValueError("dual stationarity")
    primal = 2 + dot(target_row, left) - (2 + dot(target_row, right))
    dual = dot(offsets, u) + dot(offsets, v)
    if primal != diameter or dual != diameter:
        raise ValueError("expected matching primal and dual objectives")
    return diameter


def verify_shortfall(low, high, expected, edge_cost, cap, edge_price, cap_price):
    """A feasible potential and a unit dual price certify the extra shortfall."""
    potential = min(edge_cost, cap)
    if not 0 <= potential <= min(low, edge_cost, cap):
        raise ValueError("unsound potential")
    if min(edge_price, cap_price) < 0 or edge_price + cap_price != 1:
        raise ValueError("infeasible dual prices")
    if potential != edge_cost * edge_price + cap * cap_price:
        raise ValueError("unmatched graph certificate")
    diameter = high - low
    midpoint = (high + low) / 2
    if max(high - midpoint, midpoint - low) != diameter / 2 or midpoint <= low:
        raise ValueError("midpoint must attain half the diameter and be unsound")
    if high - potential != diameter + (low - potential) or high - potential != expected:
        raise ValueError("wrong shortfall")


def main():
    if sys.argv[1:]:
        raise SystemExit("usage: verify_fiber_dual.py")

    row = (1, 1, 1)
    target = (3, 1, -2)
    upper, lower = (1, 0, -1), (-1, 0, 1)
    diameter = verify_cube((0, 0, 0), Q(1), row, target, upper, lower, Q(1), 10)
    print(f"PASS affine cube primal={diameter} dual={diameter} gap=0")

    center, radius = (Q(1, 3), Q(-1, 4), Q(1, 7)), Q(3, 4)
    left = tuple(c + radius * h for c, h in zip(center, upper, strict=True))
    right = tuple(c + radius * h for c, h in zip(center, lower, strict=True))
    diameter = verify_cube(center, radius, row, target, left, right, Q(1), Q(15, 2))
    print(f"PASS translated rational cube primal={diameter} dual={diameter} gap=0")

    verify_cube((0, 0, 0), Q(1), row, row, upper, lower, Q(1), 0)
    # In the slice sum(x)=3, sum(1-x_i)=0 and all summands are nonnegative.
    # Each coordinate's lower bound from the other two is already its upper bound.
    coordinate_bounds = [(3 - 1 - 1, 1) for _ in row]
    if any(lo != hi for lo, hi in coordinate_bounds):
        raise ValueError("the corner slice must be a singleton")
    print("PASS constant target and corner slice diameter=0")

    # On the unrestricted domain the ray t*(1,0,-1) stays in one fiber.
    if dot(row, upper) != 0 or dot(target, upper) <= 0:
        raise ValueError("invalid ray of target growth")
    print("PASS unbounded-domain control")

    low, high = Q(3), Q(7)
    verify_shortfall(low, high, 4, 3, 8, 1, 0)
    verify_shortfall(low, high, 5, 2, 8, 1, 0)
    verify_shortfall(low, high, 6, 3, 1, 0, 1)
    print("PASS graph diameter=4 midpoint_error=2 shortfalls=4,5,6 midpoint_unsound")
    print("PASS all exact rational certificates CPU-only")


if __name__ == "__main__":
    main()
