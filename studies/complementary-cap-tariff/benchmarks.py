"""Exact input builders, repository adapter, zero-shift tests and optional timings."""
from __future__ import annotations

import importlib.util
import os
import sys
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path
from statistics import median
from time import perf_counter_ns

HERE = Path(__file__).resolve().parent
if __name__ == "__main__":
    sys.path.insert(0, str(HERE))

from complementary_cap_presolve import LP, Row, add_consequences, path_cap_proof, presolve
from exact_lp import solve


@dataclass(frozen=True)
class Case:
    name: str
    lp: LP
    optimum: Q
    expected_fixed: int
    graph: tuple[int, int] | None = None
    path_size: int = 0


def repo_path():
    if "QUOTIENT_LP_REPO" in os.environ:
        return Path(os.environ["QUOTIENT_LP_REPO"]).resolve()
    for parent in HERE.parents:
        for root in (parent, parent/"repos"/"quotient-lp-bounds"):
            if (root/"certificate.json").is_file() and (root/"verify_independent.py").is_file():
                return root
    raise ValueError("set QUOTIENT_LP_REPO to the read-only quotient-lp-bounds checkout")


def upstream(name):
    spec = importlib.util.spec_from_file_location(name, repo_path()/(name+".py"))
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def network(mu, goals, edges, caps=None):
    # Keep all supplied rows, including the zero rows arising from self-loops.
    rows = [Row({g: 1}, 0) for g in goals]
    if caps is not None:
        rows.extend(Row({i: 1}, c) for i, c in enumerate(caps))
    rows.extend(Row({u: 1, v: -1} if u != v else {}, c) for u, v, c in edges)
    return LP(tuple(mu), tuple(rows))


def repo_cases():
    independent = upstream("verify_independent")
    synth = upstream("verify")
    parse = independent.parse_q
    data = independent.loads_exact_json((repo_path()/"certificate.json").read_text(encoding="utf-8"))
    if data != synth.build_all_certificates():
        raise ValueError("repository bundle differs from regeneration")
    for inst in data["instances"]:
        result = independent.verify_quotient_lp_certificate(inst)
        if not result["valid"]:
            raise ValueError(result["reason"])
        edges = [(u, v, parse(c)) for u, v, c in inst["edges"]]
        caps = tuple(map(parse, inst["upper_caps"])) if "upper_caps" in inst else None
        lp = network(map(parse, inst["weights_mu"]), inst["goals"], edges, caps)
        yield Case(inst["name"], lp, parse(result["primal_objective"]), 0,
                   (len(lp.cost), len(edges)))


def moduli(rank, m, face=None):
    """m unit additions followed by m removals on sorted nonnegative profiles."""
    root = (0,)*rank
    ids, layer, edges = {(0, root): 0}, {root}, []
    balanced, costs = [0], []
    for step in range(1, 2*m+1):
        change = 1 if step <= m else -1
        new = set()
        for x in sorted(layer):
            targets = set()
            for k in range(rank):
                y = list(x)
                y[k] += change
                if min(y) >= 0:
                    targets.add(tuple(sorted(y)))
            for y in sorted(targets):
                new.add(y)
                v = ids.setdefault((step, y), len(ids))
                edges.append((ids[step-1, x], v, 1+Q(y[-1]-y[0], 2)))
        layer = new
        # Among profiles of this weight a balanced one minimizes the range.
        z = min(layer, key=lambda y: (y[-1]-y[0], y))
        balanced.append(ids[step, z])
        costs.append(1+Q(z[-1]-z[0], 2))
    n, optimum = len(ids), sum(costs)
    if layer != {root} or any(e not in edges for e in zip(balanced, balanced[1:], costs)):
        raise ValueError("missing shortest-path witness")
    lp = network([1]+[0]*(n-1), [balanced[-1]], edges)
    name = f"legs-r{rank}-m{m}"
    fixed = 0
    if face is not None:
        # Augmented model. Prefix budgets p_i on one balanced path,
        # h_source <= p_i + h_i. The source floor selects a face or slab.
        rows = list(lp.rows) + [Row({0: -1}, face-optimum)]
        prefix = Q(0)
        for k, v in enumerate(balanced[1:-1]):
            prefix += costs[k]
            rows.extend([Row({n+k: 1}, prefix), Row({v: 1}, optimum-prefix),
                         Row({0: 1, n+k: -1, v: -1}, 0)])
        lp = LP(lp.cost+(Q(0),)*(2*m-1), tuple(rows))
        fixed = 4*m-1 if not face else 0
        name += "-slab" if face else "-face"
    return Case(name, lp, optimum, fixed, (n, len(edges)))


def quota(k, slack):
    """Capped state prices with a total, plus k coupled predecessor prices."""
    caps = [Q(j%7+1, 3) for j in range(k)]
    total = sum(caps)
    rows = [Row({j: 1}, b) for j, b in enumerate(caps)]
    rows.extend([Row({k: -1}, slack-total),
                 Row({**{j: -1 for j in range(k)}, k: 1}, 0)])
    rows.extend(Row({k+1+j: 1, j: -1}, 1) for j in range(k))
    lp = LP((Q(1),)*(2*k+1), tuple(rows))
    return Case(f"quota-{k}-"+("loose" if slack else "tight"), lp, 3*total+k,
                0 if slack else k+1)


def metric_line(k, slack, *, propagate=False):
    """All metric triangles. The long edge has a floor, path edges have caps."""
    pairs = list(combinations(range(k), 2))
    col = {p: j for j, p in enumerate(pairs)}
    rows = [Row({col[i, i+1]: 1}, Q(1, k-1)) for i in range(k-1)]
    rows.append(Row({col[0, k-1]: -1}, slack-1))
    for u, v, w in combinations(range(k), 3):
        triple = (col[u, v], col[u, w], col[v, w])
        for j in triple:
            rows.append(Row({i: 1 if i == j else -1 for i in triple}, 0))
    # Redundant path inequality, supplied explicitly to the one-pass rule.
    a = {col[i, i+1]: -1 for i in range(k-1)}
    rows.append(Row({**a, col[0, k-1]: 1}, 0))
    lp = LP((Q(1),)*len(pairs), tuple(rows))
    name = f"metric-{k}-"+("loose" if slack else "tight")
    return Case(name+("-path" if propagate else ""), lp,
                sum(Q(v-u, k-1) for u, v in pairs),
                0 if slack else len(pairs) if propagate else k,
                path_size=k if propagate else 0)


def cut_packing(slack):
    """Pack the five K6 cuts under all 15 pair budgets, with a premium floor."""
    cuts = [{3, 4, 5}, {2, 5}, {1, 2, 5}, {2, 4, 5}, {1, 2, 4, 5}]
    weights = tuple(Q(v, 20) for v in (10, 2, 3, 3, 2))
    rows = [Row({i: 1}, w) for i, w in enumerate(weights)]
    cost = [0]*len(cuts)
    for u, v in combinations(range(6), 2):
        cross = {i: 1 for i, s in enumerate(cuts) if (u in s) != (v in s)}
        for j in cross:
            cost[j] += 1
        rows.append(Row(cross, sum(weights[j] for j in cross)))
    # Every cut separates A0 from B2.
    rows.append(Row({i: -1 for i in range(5)}, slack-1))
    return Case("CUT6-pack-"+("loose" if slack else "tight"), LP(tuple(cost), tuple(rows)),
                sum(x*y for x, y in zip(cost, weights)), 0 if slack else 5)


def cases():
    yield from repo_cases()
    for r, m in ((2, 2), (2, 12), (3, 8), (4, 8)):
        yield moduli(r, m)
    for slack in (Q(0), Q(1, 7)):
        for r, m in ((2, 2), (3, 8)):
            yield moduli(r, m, slack)
        for k in (8, 64, 128):
            yield quota(k, slack)
        for k in (6, 12):
            yield metric_line(k, slack)
            yield metric_line(k, slack, propagate=True)
        yield cut_packing(slack)


def augment(case):
    n = case.path_size
    if not n:
        return case.lp, ()
    cols = {p: j for j, p in enumerate(combinations(range(n), 2))}
    proof = path_cap_proof(case.lp, cols, n)
    return add_consequences(case.lp, proof), proof


def after(case):
    lp = case.lp
    augmented, _ = augment(case)
    red = presolve(augmented)
    opt = solve(red.lp)
    if lp.value(red.lift(opt.x)) != opt.value:
        raise ValueError("lifted point failed")
    return red, opt


def compare(case):
    lp = case.lp
    full = solve(lp)
    red, small = after(case)
    if (full.value != small.value or small.value != case.optimum or
            len(red.fixed) != case.expected_fixed):
        raise ValueError(f"{case.name} gate failed {full.value}, {small.value}, {len(red.fixed)}")
    if red.lp.value(tuple(full.x[j] for j in red.live)) != full.value:
        raise ValueError("projection failed")
    return red, full, small


def timing():
    """Median of five paired wall times. No timing data enter the proof."""
    print("instance\tvariables\trows\tblocks\toptimum\tdelta\tfull_ns\tpresolve_solve_lift_ns\tspeedup")
    for case in cases():
        lp = case.lp
        red, full, small = compare(case)
        samples = ([], [])
        for repeat in range(5):
            for mode in ((0, 1) if repeat % 2 == 0 else (1, 0)):
                start = perf_counter_ns()
                result = after(case)[1] if mode else solve(lp)
                elapsed = perf_counter_ns() - start
                if result.value != full.value:
                    raise ValueError("timed optimum changed")
                samples[mode].append(elapsed)
        raw, reduced = (median(seq) for seq in samples)
        ratio = (200*raw+reduced)//(2*reduced)
        print(case.name, f"{len(lp.cost)}->{len(red.lp.cost)}",
              f"{len(lp.rows)}->{len(red.lp.rows)}", len(red.blocks), full.value,
              small.value-full.value, raw, reduced, f"{ratio//100}.{ratio%100:02d}x",
              sep="\t", flush=True)


def native_inputs():
    independent = upstream("verify_independent")
    parse = independent.parse_q
    data = independent.loads_exact_json((repo_path()/"certificate.json").read_text(encoding="utf-8"))
    for inst in data["instances"]:
        kwargs = dict(name=inst["name"], num_vertices=inst["num_vertices"], goals=inst["goals"],
                      weights_mu=list(map(parse, inst["weights_mu"])),
                      edges=[(i, j, parse(b)) for i, j, b in inst["edges"]])
        if "upper_caps" in inst:
            kwargs["upper_caps"] = list(map(parse, inst["upper_caps"]))
        yield kwargs
    # Exact upstream regression fixture tests/test_verify.py::test_05.
    n = 2000
    yield dict(name="deep_zero_weight_chain_2000", num_vertices=n, goals=[0],
               weights_mu=[Q(1)]*n, edges=[(i, i-1, Q(0)) for i in range(1, n)])


def native_runs(timed=False):
    """Time native synthesis and independent checking with/without the pass."""
    synth = upstream("verify").synthesize_1lipschitz_quotient_lp
    checker = upstream("verify_independent")
    for kw in native_inputs():
        lp = network(kw["weights_mu"], kw["goals"], kw["edges"], kw.get("upper_caps"))
        times = ([], [])
        for repeat in range(5 if timed else 1):
            values = []
            for mode in ((0, 1) if repeat % 2 == 0 else (1, 0)):
                start = perf_counter_ns()
                arg = kw
                if mode:
                    red = presolve(lp)
                    if red.fixed:
                        # Only the regression chain. Its first remaining vertex
                        # is now the zero goal. Compare every row before solving.
                        m = len(red.live)
                        edges = [(u, u-1, Q(0)) for u in range(1, m)]
                        if (red.fixed != {0: 0, 1: 0} or
                                red.lp != network([1]*m, [0], edges)):
                            raise ValueError("unexpected network reduction")
                        arg = dict(name=kw["name"], num_vertices=m, goals=[0], edges=edges)
                cert = synth(**arg)
                checked = checker.verify_quotient_lp_certificate(cert)
                if not checked["valid"]:
                    raise ValueError(checked["reason"])
                value = checker.parse_q(checked["primal_objective"])
                if mode and lp.value(red.lift(tuple(map(checker.parse_q, cert["primal_h"])))) != value:
                    raise ValueError("native lift failed")
                times[mode].append(perf_counter_ns()-start)
                values.append(value)
            if values[0] != values[1]:
                raise ValueError("native optimum shift")
        yield kw["name"], red, values[0], median(times[0]), median(times[1])


if __name__ == "__main__":
    if sys.argv[1:] == ["--native"]:
        print("instance\tremaining\tblocks\toptimum\tdelta\tfull_ns\tpresolve_solve_lift_ns")
        for name, red, value, a, b in native_runs(True):
            print(name, len(red.live), len(red.blocks), value, 0, a, b, sep="\t")
    elif len(sys.argv) == 1:
        timing()
    else:
        raise SystemExit("usage: benchmarks.py [--native]")
