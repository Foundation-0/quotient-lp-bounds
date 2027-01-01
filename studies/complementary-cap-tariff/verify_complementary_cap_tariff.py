#!/usr/bin/env python3
"""Replay the complementary-cap presolver and projected tariff certificates. Use --write-certificates only to refresh the bundle."""
from __future__ import annotations

import argparse
import ast
import csv
import hashlib
import json
import math
import sys
from dataclasses import replace
from fractions import Fraction as Q
from itertools import combinations, product
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import cut6_tariff_cert as tariff
import benchmarks as bench
from complementary_cap_presolve import Block, LP, Row, add_consequences, check_blocks, presolve
from exact_lp import check_optimum, solve


def check(condition, message):
    if not condition:
        raise ValueError(message)


def reject(function, *args):
    try:
        function(*args)
    except ValueError:
        return
    raise ValueError(f"corruption accepted by {function.__name__}")


def hygiene():
    for path in sorted(HERE.glob("*.py")):
        tree = ast.parse(path.read_text(encoding="utf-8"))
        for node in ast.walk(tree):
            if (isinstance(node, ast.Assert) or
                    isinstance(node, ast.Constant) and type(node.value) in (float, complex) or
                    isinstance(node, ast.Call) and isinstance(node.func, ast.Name)
                    and node.func.id in {"float", "complex", "eval", "exec"}):
                raise ValueError(f"unsafe arithmetic or guard in {path.name} line {node.lineno}")
    check(not list(HERE.rglob("__pycache__")) and not list(HERE.rglob("*.pyc")), "bytecode")
    print("AST no bare assertions or floating literals/conversions, bytecode absent")


def negative_guards():
    # Rank 1 on two elements. The active singleton normals have determinant 1.
    u = (0, 1, 1, 1)
    for i, j in product(range(4), repeat=2):
        check(u[i ^ j] <= u[i]+u[j] and u[i | j]+u[i & j] <= u[i]+u[j]
              and u[i] <= u[i | j], "rank axioms")
    check(u[1]+u[2] > u[3] and max(u) == u[1] == u[2] == 1, "extreme U12")
    functions = (
        lambda x: min(x.bit_count(), 4-x.bit_count()),
        lambda x: (x & 3).bit_count()+(x >> 2).bit_count() % 2,
        lambda x: min(x.bit_count(), 2),
    )
    for f, total in zip(functions, (0, 2, 2)):
        check(f(0) == 0 and all(f(1 << k) == 1 for k in range(4)), "singletons")
        for i, j in product(range(16), repeat=2):
            check(0 <= f(i) <= i.bit_count() and f(i ^ j) <= f(i)+f(j), "four-bit caps")
        check(f(15) == total < 4, "missing total")
        for i in range(1, 15):
            lp = LP((1, 1, 0), (Row({0: 1}, i.bit_count()), Row({1: 1}, 4-i.bit_count()),
                                  Row({2: -1}, -total), Row({2: 1, 0: -1, 1: -1}, 0)))
            lp.value((f(i), f(i ^ 15), total))
            check(not presolve(lp).fixed, "false parity elimination")
    # Lower marginals plus an upper aggregate and subadditivity leave slack.
    a, b, z = Row({0: 1}, 1), Row({1: 1}, 1), Row({2: -1}, -2)
    tri = Row({2: 1, 0: -1, 1: -1}, 0)
    half = Q(1, 2)
    false_rule = LP((1, 0, 0), (Row({0: -1}, -1), Row({1: -1}, -1),
                                Row({2: 1}, 2), tri, Row({0: 1}, 3*half)))
    false_rule.value((3*half, 1, 2))
    check(not presolve(false_rule).fixed and solve(false_rule).value == 3*half, "wrong polarity")
    for k, witness in enumerate(((3*half, half, 2), (half, 3*half, 2),
                                 (half, half, 1), (half, half, 2))):
        rows = tuple(v for j, v in enumerate((a, b, z, tri)) if j != k)
        lp = LP((1, 1, 1), rows)
        lp.value(witness)
        check(not presolve(lp).fixed, f"missing premise {k}")
    print("U12 extreme nonmodular, 3 x 256 XOR checks, wrong polarity and 4 deleted premises PASS")


def adversarial():
    # Reversed squeeze with a superadditive aggregate, rational rescaling and offset.
    rows = (Row({0: -3}, -1), Row({1: -6}, -4), Row({2: 2}, 2),
            Row({0: 5, 1: 5, 2: -5}, 0), Row({1: 1, 3: 1}, 3))
    lp = LP((-2, 1, 3, 4), rows, Q(-1, 7))
    red, full, small = bench.compare(bench.Case("scaled", lp, Q(12)+Q(1, 3)-Q(1, 7), 3))
    check(red.fixed == {0: Q(1, 3), 1: Q(2, 3), 2: Q(1)}, "scaled values")
    block, = red.blocks
    k, w = block.bounds[0]
    for replacement in ((), ((k, -w),), ((k, w+1),), ((k, True),), ((999, w),)):
        reject(check_blocks, lp, (Block(block.row, replacement+block.bounds[1:]),))
    reject(check_blocks, lp, (block, block))
    reject(check_blocks, replace(lp, rows=rows[:3]+(Row(rows[3].a, 1),)), red.blocks)
    reject(add_consequences, lp, ((1, 5),))
    reject(check_optimum, lp, replace(full, y=(Q(0),)*len(lp.rows)))
    reject(check_optimum, red.lp, replace(small, value=small.value+1))
    reject(solve, LP((1,), (Row({0: 1}, 0), Row({0: -1}, -1))))
    reject(solve, LP((1,), ()))
    reject(Row, {0: False}, 1)
    reject(LP, ("3/4",), ())
    reject(tariff.Poly, True)
    # Coincident bounds, signed objectives, implicit orthant and empty residual LP.
    zero = LP((1, -1), (Row({0: 2, 1: 3}, 0),))
    bench.compare(bench.Case("zero", zero, Q(0), 2))
    print("scaled superadditive block, zero block, corrupt proofs, infeasible/unbounded LP PASS")


def vertex_controls():
    """Check phase I and II against direct intersection of pairs of lines."""
    def vertices(rows):
        for (a, b, c), (d, e, f) in combinations(rows, 2):
            det = a*e-b*d
            if det:
                x, y = Q(c*e-b*f, det), Q(a*f-c*d, det)
                if all(j*x+k*y <= v for j, k, v in rows):
                    yield x, y

    count = 0
    for u, v, w in product(range(-2, 3), repeat=3):
        rows = [(-1, 0, 0), (0, -1, 0), (1, 0, 3), (0, 1, 4), (u, v, w), (1, -2, -1)]
        constraints = tuple(Row({0: a, 1: b}, z) for a, b, z in rows[2:])
        for c, d in ((-2, 1), (1, 2), (-3, -2)):
            optimum = max((c*x+d*y for x, y in vertices(rows)), default=None)
            lp = LP((c, d), constraints)
            if optimum is None:
                reject(solve, lp)
            else:
                full = solve(lp)
                red, reduced = bench.after(bench.Case("vertex", lp, optimum, 0))
                check(full.value == reduced.value == optimum == lp.value(red.lift(reduced.x)),
                      "vertex comparison")
            count += 1
    print(f"simplex vs direct vertex enumeration {count}/375 PASS")


def pack_opt(opt):
    return dict(value=str(opt.value), primal=list(map(str, opt.x)),
                dual=[[i, str(v)] for i, v in enumerate(opt.y) if v])


def pack_reduction(red):
    return dict(fixed=[[j, str(x)] for j, x in sorted(red.fixed.items())],
                blocks=[[b.row, [[i, str(w)] for i, w in b.bounds]] for b in red.blocks])


def exercise_lp():
    with (HERE/"BENCHMARK.tsv").open(encoding="utf-8") as handle:
        saved = list(csv.DictReader(handle, delimiter="\t"))
    out, reduced = {}, 0
    for case, row in zip(bench.cases(), saved, strict=True):
        lp = case.lp
        red, full, small = bench.compare(case)
        augmented, additions = bench.augment(case)
        check(check_blocks(augmented, red.blocks) == red.fixed, "block replay")
        dims = f"{len(lp.cost)}->{len(red.live)}"
        rows = f"{len(lp.rows)}->{len(red.lp.rows)}"
        check(row["instance"] == case.name and row["variables"] == dims and row["rows"] == rows
              and row["blocks"] == str(len(red.blocks)) and row["optimum"] == str(full.value)
              and row["delta"] == "0", "recorded benchmark differs")
        if case.name == "legs-r2-m2":
            check(case.graph == (6, 6) and full.value == 5
                  and all(y in (0, 1) for y in full.y) and sum(full.y[1:]) == 4, "balanced-path flow")
            prices = list(full.x)
            prices[1] += Q(1, 7)
            reject(lp.value, prices)
        out[case.name] = dict(original=pack_opt(full), reduced=pack_opt(small),
                              additions=additions, **pack_reduction(red))
        reduced += bool(red.fixed)
        print(f"{case.name} vars={dims} rows={rows} blocks={len(red.blocks)} "
              f"opt={full.value} delta={small.value-full.value}")
    check(len(out) == 27 and reduced == 10, "missing comparisons")
    print(f"simplex {len(out)}/{len(out)} exact matches, reductions={reduced}")
    with (HERE/"NATIVE.tsv").open(encoding="utf-8") as handle:
        saved = list(csv.DictReader(handle, delimiter="\t"))
    native = {}
    for run, row in zip(bench.native_runs(), saved, strict=True):
        name, red, value, _, _ = run
        check(row["instance"] == name and row["remaining"] == str(len(red.live))
              and row["blocks"] == str(len(red.blocks)) and row["optimum"] == str(value)
              and row["delta"] == "0", "native benchmark differs")
        if name in out:
            check(not red.fixed and str(value) == out[name]["original"]["value"], "native optimum")
        else:
            check(len(red.live) == 1998 and value == 0, "degenerate zero-chain case")
        native[name] = dict(value=str(value), **pack_reduction(red))
    check(len(native) == 4, "native coverage")
    print("native 4/4 exact matches, three bundled LPs unchanged, zero chain fixed 2/2000")
    return out, native


def coeff(poly):
    return list(map(str, poly.c))


def exercise_tariff():
    out = []
    for n, gamma in product((2, 3, 4), tariff.GAMMAS):
        root, den, cuts, dual, constant, top, rational_cuts = tariff.certify(n, gamma)
        gap = root.lo*tariff.mass_formula(n)*n*n-gamma
        check(gap == 0 if n == 2 else gap > 0, "joint vs mass")
        rho = Q(6)/(gamma*n)
        check(gamma**3*rho**2/36 == gamma/(n*n) and
              gamma**3*rho**2/72 == gamma/(2*n*n) and root.lo*n*n > 8*gamma/7,
              "tariff normalization")
        scale = 10**7*n*n/gamma
        normalized = (scale*root.lo)//1
        check(normalized == (scale*root.hi)//1, "display enclosure")
        record = dict(n=n, gamma=str(gamma), polynomial=root.f.primitive(),
                      interval=[str(root.lo), str(root.hi)], denominator=coeff(den),
                      cut_numerators=[[s, coeff(p)] for s, p in cuts.items()],
                      dual=[[key, coeff(v)] for key, v in sorted(dual.items())],
                      dual_sum=coeff(constant), lower_sum=str(constant(root.lo)),
                      upper=str(top), upper_cuts=[[s, str(v(0))] for s, v in rational_cuts.items()])
        out.append(record)
        if gamma == 1:
            # Independent all-cut packing LP on a rational upper witness.
            grid = tariff.cut_metric(n, rational_cuts, lambda p: p(0))
            packed, sep = tariff.separate_cut_cone([[v(0) for v in row] for row in grid])
            check(packed and sep is None, "CUT LP failed")
            if n == 2:
                check(len(packed) == 5, "five-cut recovery")
            forged = {**dual, ("h1",): dual["h1",]+1}
            reject(tariff.check_dual, n, gamma, root, forged)
            forged = {**cuts, tuple(range(n+1, 2*n+2)): tariff.Poly(-1)}
            reject(tariff.cut_metric, n, forged, root.sign)
        print(f"n={n} gamma={gamma} polynomial={root.f.primitive()} floor(10^7 R)={normalized} "
              f"CUT={len(cuts)} dual={len(dual)} pentagonal=0/{10*math.comb(2*n+2, 5)}")
    k23 = [[0 if i == j else 2 if (i < 2) == (j < 2) else 1
            for j in range(5)] for i in range(5)]
    bad = tariff.pentagons(k23, lambda p: p(0))
    check(len(bad) == 1 and bad[0][1] == (0, 1) and bad[0][2](0) == 2, "K23")
    packed, sep = tariff.separate_cut_cone(k23)
    check(packed is None and sep, "expected separating hyperplane")
    print("K2,3 pentagonal excess 2 and independently separated from all 15 cuts")
    return out, [[p, str(v)] for p, v in sep.items()]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-certificates", action="store_true")
    args = parser.parse_args()
    hygiene()
    negative_guards()
    adversarial()
    vertex_controls()
    lp, native = exercise_lp()
    cases, separator = exercise_tariff()
    mass = {n: str(tariff.check_mass(n)) for n in (*range(2, 33), 64, 128)}
    print("mass n=2..32,64,128", {n: mass[n] for n in (2, 3, 4, 8, 16, 32, 64, 128)},
          "limit", tariff.continuum_mass())
    obj = dict(schema=1, lp=lp, native=native, tariffs=cases, K23=separator, mass=mass)
    raw = (json.dumps(obj, sort_keys=True, indent=2, allow_nan=False)+"\n").encode("ascii")
    path = HERE/"CERTIFICATES.json"
    if args.write_certificates:
        path.write_bytes(raw)
    check(path.read_bytes() == raw, "certificate bundle differs from reconstruction")
    print("CERTIFICATES.json sha256", hashlib.sha256(raw).hexdigest())
    print("PASS exact zero shift, tariff primal/dual and CUT membership")


if __name__ == "__main__":
    main()
