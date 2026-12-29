"""Small exact two-phase simplex for benchmark LPs with general sparse rows.

The quotient repository's graph solver remains the native network path.
Every optimum here is checked against the input matrix and its dual.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction as Q

from complementary_cap_presolve import LP, rational


@dataclass(frozen=True)
class Optimum:
    x: tuple[Q, ...]
    y: tuple[Q, ...]
    value: Q


def check_optimum(lp: LP, opt: Optimum) -> None:
    if lp.value(opt.x) != rational(opt.value) or len(opt.y) != len(lp.rows):
        raise ValueError("invalid primal or dual dimension")
    dual, gap = lp.offset, [-c for c in lp.cost]
    for row, y in zip(lp.rows, opt.y):
        if rational(y) < 0:
            raise ValueError("negative multiplier")
        dual += y*row.b
        for j, a in row.a.items():
            gap[j] += y*a
    if any(c < 0 for c in gap) or dual != opt.value:
        raise ValueError("dual infeasible or nonzero gap")


def _subtract(row, source, scale):
    if scale:
        for j, c in source.items():
            value = row.get(j, 0) - c*scale
            if value:
                row[j] = value
            else:
                row.pop(j, None)


def solve(lp: LP) -> Optimum:
    """Maximize. Slack columns recover dual prices even after sign changes."""
    n, m = len(lp.cost), len(lp.rows)
    end = n+m
    zero, one = Q(0), Q(1)
    rows, basis, phase = [], [], {}
    for i, r in enumerate(lp.rows):
        a = {**r.a, n+i: one, -1: r.b}
        basic = n+i
        if r.b < 0:
            basic = end+i
            a = {j: -c for j, c in a.items()}
            a[basic] = one
            phase[basic] = one
            _subtract(phase, a, one)
        basis.append(basic)
        rows.append(a)

    def pivot(i, j, obj):
        factor = rows[i][j]
        line = {k: v/factor for k, v in rows[i].items() if v}
        for k, a in enumerate(rows):
            if i != k and j in a:
                _subtract(a, line, a[j])
        _subtract(obj, line, obj.get(j))
        basis[i], rows[i] = j, line

    def optimize(obj):
        steps = 0
        while True:
            candidates = [j for j, c in obj.items() if j >= 0 and c < 0]
            if not candidates:
                return
            # Switch permanently to Bland's rule on long runs.
            j = (min(candidates) if steps >= 2*end else
                 min(candidates, key=lambda k: (obj[k], k)))
            ratios = ((a.get(-1, zero)/a[j], basis[i], i)
                      for i, a in enumerate(rows) if a.get(j, 0) > 0)
            out = min(ratios, default=None)
            if out is None:
                raise ValueError("unbounded LP")
            pivot(out[2], j, obj)
            steps += 1

    if phase:
        optimize(phase)
        if phase.get(-1, 0):
            raise ValueError("infeasible LP")
        for i, b in enumerate(basis):
            if b >= end:
                # Zero artificial basic. Original slack columns give full rank.
                pivot(i, min(j for j in rows[i] if 0 <= j < end), phase)
        rows = [{j: v for j, v in a.items() if j < end} for a in rows]
    obj = {j: -v for j, v in enumerate(lp.cost) if v}
    for i, b in enumerate(basis):
        _subtract(obj, rows[i], obj.get(b))
    optimize(obj)
    x = [zero]*n
    for i, b in enumerate(basis):
        if b < n:
            x[b] = rows[i].get(-1, zero)
    result = Optimum(tuple(x), tuple(obj.get(n+i, zero) for i in range(m)),
                     lp.offset + obj.get(-1, zero))
    check_optimum(lp, result)
    return result

