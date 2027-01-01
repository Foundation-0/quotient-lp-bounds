"""Exact checks for the bounded-excursion deficit composition study.

Standard library only. Every number is an int or a Fraction. Every check raises
CheckFailed explicitly, so `python3 -O` runs the same checks.

Conventions match the Lean files. An edge is (src, weight, dst). A potential phi
satisfies phi(dst) <= phi(src) + weight on every edge. The lifted graph has
vertices (class, i), where i counts the negative edges taken in a row, 0 <= i <= L.
"""

import hashlib
import json
import random
import sys
from fractions import Fraction as Q
from itertools import product


class CheckFailed(Exception):
    """A stated fact did not hold."""


def require(condition, message):
    if not condition:
        raise CheckFailed(message)


def must_reject(check, message):
    """Negative control: `check` has to raise CheckFailed."""
    try:
        check()
    except CheckFailed:
        return 1
    raise CheckFailed("control was accepted: " + message)


# --------------------------------------------------------------------------
# The program and its solver
# --------------------------------------------------------------------------

def bump(i, w):
    return i + 1 if w < 0 else 0


def lift(edges, horizon):
    """One inequality per lifted edge."""
    out = []
    for (a, w, b) in edges:
        for i in range(horizon + 1):
            j = bump(i, w)
            if j <= horizon:
                out.append(((a, i), w, (b, j)))
    return out


def endpoints(edges):
    return sorted({e[0] for e in edges} | {e[2] for e in edges})


def least_to(edges, targets):
    """Bellman-Ford towards `targets`.

    Returns (dist, None), where dist[v] is the least weight of a walk from v to a
    target, or (None, cycle) with a negative closed walk as an edge list.
    """
    verts = sorted(set(endpoints(edges)) | set(targets))
    dist = {v: Q(0) for v in targets}
    step = {}
    changed = None
    for _ in range(len(verts) + 1):
        changed = None
        for e in edges:
            a, w, b = e
            if b in dist and (a not in dist or w + dist[b] < dist[a]):
                dist[a] = w + dist[b]
                step[a] = e
                changed = a
        if changed is None:
            return dist, None
    v = changed
    for _ in range(len(verts)):
        v = step[v][2]
    cycle, u = [], v
    while True:
        cycle.append(step[u])
        u = step[u][2]
        if u == v:
            return None, cycle


def solve(edges, horizon, goals):
    """Potential with phi >= 0 on goal classes, or a lifted negative cycle.

    -phi(v) is the least weight of a lifted walk from v to a goal. Vertices that
    reach no goal get a value from the free problem, moved far enough down.
    """
    lifted = lift(edges, horizon)
    classes = endpoints(edges)
    verts = [(c, i) for c in classes for i in range(horizon + 1)]
    free, cycle = least_to(lifted, verts)
    if cycle is not None:
        return None, cycle
    ends = [(g, i) for g in goals for i in range(horizon + 1)]
    dist, cycle = least_to(lifted, ends)
    require(cycle is None, "goal problem has a cycle the free problem missed")
    shift = max([dist[v] - free[v] for v in dist], default=Q(0))
    return {v: -min(dist.get(v, shift + free[v]), shift + free[v]) for v in verts}, None


# --------------------------------------------------------------------------
# Checkers. They read certificates only and never call the solver.
# --------------------------------------------------------------------------

def check_potential(edges, horizon, goals, phi):
    count = 0
    for (a, w, b) in edges:
        for i in range(horizon + 1):
            j = i + 1 if w < 0 else 0
            if j > horizon:
                continue
            require(phi[(b, j)] <= phi[(a, i)] + w, "potential breaks an edge")
            count += 1
    for g in goals:
        for i in range(horizon + 1):
            require(phi[(g, i)] >= 0, "potential is negative on a goal")
    return count


def longest_negative_run(weights):
    best = run = 0
    for w in weights:
        run = run + 1 if w < 0 else 0
        best = max(best, run)
    return best


def check_walk(edges, walk):
    allowed = set(edges)
    for k, e in enumerate(walk):
        require(e in allowed, "walk uses an unknown edge")
        if k:
            require(walk[k - 1][2] == e[0], "walk is broken")


def check_refuting_cycle(edges, horizon, cycle):
    """Closed, negative, and still within the horizon when repeated."""
    require(len(cycle) > 0, "cycle is empty")
    check_walk(edges, cycle)
    require(cycle[-1][2] == cycle[0][0], "cycle is not closed")
    total = sum((e[1] for e in cycle), Q(0))
    require(total < 0, "cycle weight is not negative")
    require(any(e[1] >= 0 for e in cycle), "repeating the cycle breaks the horizon")
    require(longest_negative_run([e[1] for e in cycle] * 2) <= horizon,
            "repeating the cycle breaks the horizon")
    limit = (horizon + 1) * len(endpoints(edges))
    require(len(cycle) <= limit, "cycle is longer than (L + 1) * |V|")
    return total


def check_farkas(edges, horizon, lifted_cycle):
    """Multiplier 1 per use of an inequality: unknowns cancel, right side < 0."""
    allowed = set(lift(edges, horizon))
    coefficient, right = {}, Q(0)
    for (a, w, b) in lifted_cycle:
        require((a, w, b) in allowed, "multiplier on an unknown inequality")
        coefficient[b] = coefficient.get(b, 0) + 1
        coefficient[a] = coefficient.get(a, 0) - 1
        right += w
    require(all(c == 0 for c in coefficient.values()), "unknowns do not cancel")
    require(right < 0, "combined inequality is not a contradiction")
    return right


def project(cycle):
    return [(a[0], w, b[0]) for (a, w, b) in cycle]


def best_walk(edges, horizon, start, goals, phi):
    """Walk from (start, 0) to a goal along tight edges, fewest edges first."""
    lifted = lift(edges, horizon)
    frontier, seen = [((start, 0), [])], {(start, 0)}
    while frontier:
        following = []
        for v, path in frontier:
            if v[0] in goals and phi[v] == 0:
                return path
            for e in lifted:
                if e[0] == v and phi[e[2]] == phi[v] + e[1] and e[2] not in seen:
                    seen.add(e[2])
                    following.append((e[2], path + [e]))
        frontier = following
    return None


def show(edges):
    return [[str(a), str(w), str(b)] for (a, w, b) in edges]


# --------------------------------------------------------------------------
# Instance 1: 32 states, 6 classes, a dip of two steps
# --------------------------------------------------------------------------

DIP = [("C", Q(0), "A"), ("A", Q(-1, 4), "D"), ("D", Q(-1, 4), "D"),
       ("D", Q(1), "R"), ("D", Q(0), "G"), ("R", Q(0), "B"), ("R", Q(4), "A"),
       ("B", Q(0), "A"), ("B", Q(0), "G")]


def dip_system(rungs):
    """5 * rungs + 2 states. States D1 and D2 of a rung share the class D."""
    value = {"C": Q(4), "A": Q(3), "D1": Q(53, 20), "D2": Q(23, 10),
             "R": Q(16, 5), "B": Q(31, 10), "G": Q(0)}
    moves = []

    def move(s, t, slack):
        moves.append((s, t, slack + value[s[0]] - value[t[0]]))

    goal = ("G", 0)
    move(("C", 0), ("A", 0), Q(0))
    for r in range(rungs):
        move(("A", r), ("D1", r), Q(-1, 4))
        move(("D1", r), ("D2", r), Q(-1, 4))
        move(("D2", r), ("R", r), Q(1) + Q(r, 16))
        move(("D2", r), goal, Q(0))
        move(("R", r), ("B", r), Q(0))
        move(("R", r), ("A", r), Q(4))
        move(("B", r), ("A", (r + 1) % rungs), Q(0))
        move(("B", r), goal, Q(0))
    states = sorted({m[0] for m in moves} | {m[1] for m in moves})
    return states, moves, {s: value[s[0]] for s in states}, goal


def class_of(state):
    return "D" if state[0] in ("D1", "D2") else state[0]


def check_projection(moves, bound):
    """Each move lies over a class edge whose weight is at most the move's slack."""
    weight = {(a, b): w for (a, w, b) in DIP}
    labels = {}
    for (s, t, cost) in moves:
        require(cost >= 0, "negative cost")
        key = (class_of(s), class_of(t))
        require(key in weight, "move has no class edge")
        require(weight[key] <= cost - (bound[s] - bound[t]), "class edge is too heavy")
        labels[(s, t)] = weight[key]
    return labels


def longest_run_in_system(labels):
    """Longest run of negative class edges over all paths, or None if unbounded."""
    negative = {}
    for (s, t), w in labels.items():
        if w < 0:
            negative.setdefault(s, []).append(t)
    memo, active = {}, set()

    def depth(s):
        if s in active:
            return None
        if s not in memo:
            active.add(s)
            below = [depth(t) for t in negative.get(s, [])]
            active.discard(s)
            memo[s] = None if None in below else max([1 + d for d in below], default=0)
        return memo[s]

    runs = [depth(s) for s in sorted(negative)]
    return None if None in runs else max(runs, default=0)


def dip_report():
    goals = ["G"]
    plain, cycle = least_to(DIP, endpoints(DIP))
    require(plain is None, "the class graph should have no ordinary potential")
    require(cycle == [("D", Q(-1, 4), "D")], "unexpected ordinary refutation")

    phi, cycle = solve(DIP, 2, goals)
    require(cycle is None, "horizon 2 should be solvable")
    inequalities = check_potential(DIP, 2, goals, phi)

    sizes = []
    for rungs in (6, 60, 600):
        states, moves, bound, goal = dip_system(rungs)
        labels = check_projection(moves, bound)
        run = longest_run_in_system(labels)
        require(run == 2, "the dip should have exactly two steps")
        true, bad = least_to([(s, c, t) for (s, t, c) in moves], [goal])
        require(bad is None, "true distances should exist")
        corrected = {s: bound[s] - phi[(class_of(s), 0)] for s in states}
        for s in states:
            require(corrected[s] <= true[s], "corrected bound is not a lower bound")
        start = ("C", 0)
        require(bound[start] == Q(4), "candidate at the start")
        require(true[start] == Q(7, 2), "true cost at the start")
        require(corrected[start] == true[start], "corrected bound should be attained")
        sizes.append({"states": len(states), "moves": len(moves), "classes": 6,
                      "longest_negative_run": run, "inequalities": inequalities,
                      "candidate_at_start": str(bound[start]),
                      "corrected_at_start": str(corrected[start]),
                      "true_cost_at_start": str(true[start]),
                      "states_where_candidate_is_too_high":
                          sum(1 for s in states if bound[s] > true[s])})
    require([s["states"] for s in sizes] == [32, 302, 3002], "state counts")

    # Least slack over all 32-state paths from the start to the goal with n steps.
    states, moves, bound, goal = dip_system(6)
    labels = check_projection(moves, bound)
    now, by_length = {("C", 0): Q(0)}, {}
    for n in range(1, 2001):
        nxt = {}
        for (s, t), w in labels.items():
            if s in now and (t not in nxt or now[s] + w < nxt[t]):
                nxt[t] = now[s] + w
        now = nxt
        if goal in now:
            by_length[n] = now[goal]
    require(min(by_length.values()) == Q(-1, 2), "least slack over all lengths")
    require(all(v >= Q(-1, 2) for v in by_length.values()), "slack below the bound")

    table = []
    for horizon in range(0, 8):
        phi_h, cycle_h = solve(DIP, horizon, goals)
        row = {"L": horizon, "covers_the_system": horizon >= 2}
        if cycle_h is None:
            check_potential(DIP, horizon, goals, phi_h)
            row["feasible"] = True
            row["bound"] = str(-phi_h[("C", 0)])
        else:
            down = project(cycle_h)
            row["feasible"] = False
            row["cycle_weight"] = str(check_refuting_cycle(DIP, horizon, down))
            check_farkas(DIP, horizon, cycle_h)
            row["cycle_edges"] = len(down)
            row["shortest_refuting_cycle"] = shortest_refuting_length(DIP, horizon)
        table.append(row)
    require([r["feasible"] for r in table] == [True] * 5 + [False] * 3, "horizon table")
    require([r.get("bound") for r in table[:5]] == ["0", "-1/4", "-1/2", "-3/4", "-1"],
            "horizon bounds")
    # Six classes, yet no refuting cycle has fewer than eight edges.
    require(table[5]["shortest_refuting_cycle"] == 8, "shortest cycle at horizon 5")
    # Horizons 0 and 1 are solvable but do not cover the system, and their bound is wrong.
    require(Q(4) + Q(table[1]["bound"]) > Q(7, 2), "horizon 1 should overstate the cost")

    witness = best_walk(DIP, 2, "C", goals, phi)
    require(witness is not None, "no attaining walk")
    down = project(witness)
    check_walk(DIP, down)
    dual = sum((e[1] for e in down), Q(0))
    require(dual == -phi[("C", 0)], "duality gap")
    return {"ordinary_potential_exists": False, "ordinary_refutation": show(
                [("D", Q(-1, 4), "D")]),
            "systems": sizes, "horizons": table,
            "primal": str(-phi[("C", 0)]), "dual": str(dual), "attaining_walk": show(down),
            "path_lengths_checked": [1, 2000],
            "path_lengths_reaching_goal": len(by_length),
            "least_slack_over_all_lengths": str(min(by_length.values()))}, phi


# --------------------------------------------------------------------------
# Instance 2: the triangle with no uniform bound
# --------------------------------------------------------------------------

TRIANGLE = [(0, Q(-1), 1), (1, Q(-1), 2), (2, Q(1), 0)]


def triangle_report():
    phi, cycle = solve(TRIANGLE, 2, [0])
    require(phi is None, "the triangle should have no solution at horizon 2")
    right = check_farkas(TRIANGLE, 2, cycle)
    down = project(cycle)
    total = check_refuting_cycle(TRIANGLE, 2, down)
    require(len(down) == 3 and total == Q(-1), "expected the triangle itself")
    phi1, cycle1 = solve(TRIANGLE, 1, [0])
    require(cycle1 is None, "horizon 1 never closes the triangle")
    check_potential(TRIANGLE, 1, [0], phi1)
    return {"L": 2, "feasible": False, "cycle": show(down), "cycle_weight": str(total),
            "multipliers": [1] * len(cycle), "combined_right_side": str(right),
            "weight_after_1000_turns": str(1000 * total),
            "feasible_at_L_1": True}, down


# --------------------------------------------------------------------------
# The length bound (L + 1) * |V|
# --------------------------------------------------------------------------

def shortest_refuting_length(edges, horizon):
    """Least number of edges in a negative closed lifted walk, by exact iteration."""
    lifted = lift(edges, horizon)
    verts = endpoints(lifted)
    best = {(v, v): Q(0) for v in verts}
    for n in range(1, (horizon + 1) * len(endpoints(edges)) + 1):
        nxt = {}
        for (s, a), d in best.items():
            for (x, w, b) in lifted:
                if x == a and ((s, b) not in nxt or d + w < nxt[(s, b)]):
                    nxt[(s, b)] = d + w
        best = nxt
        if any(best.get((v, v), Q(0)) < 0 for v in verts):
            return n
    return None


def length_report():
    rows = []
    for horizon in range(1, 9):
        edges = [("o", Q(-1), "o"), ("o", Q(horizon - 1), "o")]
        n = shortest_refuting_length(edges, horizon)
        require(n == horizon + 1, "shortest refuting cycle should have L + 1 edges")
        rows.append({"L": horizon, "classes": 1, "shortest_refuting_cycle": n})
    return rows


# --------------------------------------------------------------------------
# Random instances, each compared with plain enumeration of walks
# --------------------------------------------------------------------------

def enumerate_least(edges, horizon, start, goals, max_edges):
    """Least weight over explicitly listed walks. Shares no code with the lift."""
    best, stack = None, [(start, 0, Q(0), 0)]
    while stack:
        v, run, total, used = stack.pop()
        if v in goals and (best is None or total < best):
            best = total
        if used == max_edges:
            continue
        for (a, w, b) in edges:
            if a == v:
                r = run + 1 if w < 0 else 0
                if r <= horizon:
                    stack.append((b, r, total + w, used + 1))
    return best


def random_report(trials, seed):
    rng = random.Random(seed)
    tally = {"feasible": 0, "infeasible": 0, "zero_gap": 0, "goal_unreachable": 0,
             "longer_than_class_count": 0}
    for _ in range(trials):
        n = rng.randint(1, 3)
        horizon = rng.randint(0, 2)
        pairs = sorted(product(range(n), repeat=2))
        edges = sorted({(a, Q(rng.randint(-6, 5), rng.randint(1, 4)), b)
                        for (a, b) in rng.sample(pairs, min(len(pairs), rng.randint(1, 5)))})
        start, goals = edges[0][0], [edges[-1][2]]
        phi, cycle = solve(edges, horizon, goals)
        if cycle is not None:
            tally["infeasible"] += 1
            check_farkas(edges, horizon, cycle)
            check_refuting_cycle(edges, horizon, project(cycle))
            if len(cycle) > len(endpoints(edges)):
                tally["longer_than_class_count"] += 1
            continue
        tally["feasible"] += 1
        check_potential(edges, horizon, goals, phi)
        limit = (horizon + 1) * len(endpoints(edges)) - 1
        listed = enumerate_least(edges, horizon, start, goals, limit)
        if listed is None:
            tally["goal_unreachable"] += 1
            continue
        require(listed == -phi[(start, 0)], "gap between program and enumeration")
        tally["zero_gap"] += 1
    require(tally["zero_gap"] + tally["goal_unreachable"] == tally["feasible"], "tally")
    require(tally["infeasible"] > 0 and tally["zero_gap"] > 0, "one-sided sample")
    return dict(tally, trials=trials, seed=seed)


# --------------------------------------------------------------------------
# A system that no finite horizon covers
# --------------------------------------------------------------------------

def halved_step(n):
    return (3 * n + 1) // 2 if n % 2 else n // 2


def odd_run(n):
    run = 0
    while n % 2:
        n, run = halved_step(n), run + 1
    return run


def trailing_ones(n):
    count = 0
    while n % 2:
        n, count = n // 2, count + 1
    return count


def unbounded_report():
    for n in range(1, 4097):
        require(odd_run(n) == trailing_ones(n), "odd run differs from trailing ones")
    for k in range(1, 65):
        require(odd_run(2 ** k - 1) == k, "2^k - 1 should take k odd steps")
    for k in range(1, 13):
        # 2^(k+1) - 1 and its image are both -1 modulo 2^k.
        n = 2 ** (k + 1) - 1
        require(n % 2 ** k == 2 ** k - 1 and halved_step(n) % 2 ** k == 2 ** k - 1,
                "class of -1 should have an odd loop")
    return {"starts_checked": 4096, "largest_run_checked": 64,
            "moduli_with_odd_loop_at_minus_one": [2 ** k for k in range(1, 13)]}


# --------------------------------------------------------------------------
# Negative controls
# --------------------------------------------------------------------------

def controls(phi, triangle_cycle):
    n = 0
    for v in [("A", 0), ("D", 0), ("D", 1)]:
        low = dict(phi)
        low[v] = low[v] - Q(1, 10 ** 6)
        n += must_reject(lambda p=low: check_potential(DIP, 2, ["G"], p), "lowered potential")
    n += must_reject(lambda: check_potential(DIP, 3, ["G"], {
        (c, i): phi[(c, min(i, 2))] for c in "CADRBG" for i in range(4)}), "reused horizon")
    n += must_reject(lambda: check_refuting_cycle(TRIANGLE, 2, triangle_cycle[:2]), "open")
    n += must_reject(lambda: check_refuting_cycle(TRIANGLE, 1, triangle_cycle), "short horizon")
    n += must_reject(lambda: check_refuting_cycle(DIP, 2, [("D", Q(-1, 4), "D")]), "all negative")
    n += must_reject(lambda: check_farkas(TRIANGLE, 2, lift(TRIANGLE, 2)[:2]), "no cancellation")
    states, moves, bound, _ = dip_system(6)
    high = dict(bound)
    high[("A", 3)] += Q(1, 10 ** 6)
    n += must_reject(lambda: check_projection(moves, high), "raised candidate")
    return n


def main():
    dip, phi = dip_report()
    triangle, cycle = triangle_report()
    receipt = {
        "arithmetic": "fractions.Fraction and int only",
        "dip_system": dip,
        "triangle": triangle,
        "cycle_length_bound_is_tight": length_report(),
        "random_instances": random_report(2000, 20261223),
        "uncovered_example": unbounded_report(),
        "negative_controls_rejected": controls(phi, cycle),
        "result": "PASS",
    }
    body = json.dumps(receipt, indent=2, sort_keys=True)
    digest = hashlib.sha256(body.encode("ascii")).hexdigest()
    sys.stdout.write(body + "\nreceipt_sha256 " + digest + "\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())
