"""Recompute the ring-loading certificate using exact rational arithmetic."""

from pathlib import Path
import sys
import itertools
import json
from fractions import Fraction

ZERO = Fraction(0)
ONE = Fraction(1)
HALF = Fraction(1, 2)
THREE_HALVES = Fraction(3, 2)



def require(cond, msg):
    if not cond:
        raise RuntimeError(msg)


def fstr(x):
    if x.denominator == 1:
        return str(x.numerator)
    return str(x.numerator) + "/" + str(x.denominator)


def pair_str(p):
    return [fstr(p[0]), fstr(p[1])]


def lcg_next(state):
    return (state * 1103515245 + 12345) % 2147483648


def rand_below(state, bound):
    state = lcg_next(state)
    return state, state % bound


def D_of_z(z):
    total = ZERO
    for v in z:
        total += v
    pref = ZERO
    best = -total if total < 0 else total
    for v in z:
        pref += v
        val = 2 * pref - total
        if val < 0:
            val = -val
        if val > best:
            best = val
    return best


def prefixes_of(z):
    out = [ZERO]
    pref = ZERO
    for v in z:
        pref += v
        out.append(pref)
    return out


def min_D_exact(pairs):
    m = len(pairs)
    best = None
    best_mask = 0
    best_z = ()
    for mask in range(1 << m):
        z = []
        for i in range(m):
            u, v = pairs[i]
            if (mask >> i) & 1:
                z.append(v)
            else:
                z.append(-u)
        total = ZERO
        for v in z:
            total += v
        pref = ZERO
        d = -total if total < 0 else total
        cut = False
        for v in z:
            pref += v
            val = 2 * pref - total
            if val < 0:
                val = -val
            if val > d:
                d = val
            if best is not None and d >= best:
                cut = True
                break
        if not cut and (best is None or d < best):
            best = d
            best_mask = mask
            best_z = tuple(z)
    return best, best_mask, best_z


def greedy_signing(pairs):
    # Invariant: every prefix P_k lies in [-1/2, 1/2].
    # Hence |S| = |P_m| <= 1/2 and |2*P_k - S| <= 1 + 1/2 = 3/2.
    z = []
    pref = ZERO
    for (u, v) in pairs:
        step = v if pref + v <= HALF else -u
        z.append(step)
        pref += step
        require(-HALF <= pref <= HALF, "greedy prefix invariant broke")
    return z


def check_prefix_suffix():
    state = 20261215
    total_checks = 0
    range_checks = 0
    seq_count = 0
    for idx in range(50):
        m = (idx % 10) + 1
        z = []
        for _ in range(m):
            state, num = rand_below(state, 41)
            state, den_idx = rand_below(state, 6)
            den = (2, 3, 4, 5, 6, 10)[den_idx]
            state, sign = rand_below(state, 2)
            val = Fraction(num - 20, den)
            if sign == 0:
                val = -val
            z.append(val)
        seq_count += 1
        prefs = prefixes_of(z)
        total = prefs[m]
        for k in range(m + 1):
            left = ZERO
            for i in range(k):
                left += z[i]
            right = ZERO
            for i in range(k, m):
                right += z[i]
            require(left == prefs[k], "prefix sum mismatch")
            require(left - right == 2 * prefs[k] - total, "prefix-suffix identity failed")
            require(prefs[k] + right == total, "prefix plus suffix mismatch")
            total_checks += 1
        lo = prefs[0]
        hi = prefs[0]
        for p in prefs:
            if p < lo:
                lo = p
            if p > hi:
                hi = p
        require(D_of_z(z) >= hi - lo, "D below prefix range")
        range_checks += 1
    return {
        "sequences": seq_count,
        "identity_checks": total_checks,
        "range_checks": range_checks,
        "name": "prefix_suffix_eq_two_prefix_sub_total",
    }


def arc_edges(start, stop, n):
    out = []
    e = start % n
    while e != stop % n:
        out.append(e)
        e = (e + 1) % n
    return out


def edge_loads(n, arc1, arc2, d1, d2, a, b):
    set1 = set(arc1)
    set2 = set(arc2)
    loads = []
    for e in range(n):
        load = a if e in set1 else d1 - a
        load += b if e in set2 else d2 - b
        loads.append(load)
    return loads


def check_uncrossing():
    instances = 0
    edge_checks = 0
    # At half splits either opposite boundary shift doubles the peak.
    for t in (HALF, -HALF):
        before = edge_loads(4, [0], [2], ONE, ONE, HALF, HALF)
        after = edge_loads(4, [0], [2], ONE, ONE, HALF + t, HALF - t)
        require(max(before) == ONE and max(after) == 2, "disjoint counterexample")
    for idx in range(20):
        kind = idx % 2
        if kind == 0:
            n = 5 + (idx % 4)
            arc1 = arc_edges(0, 2, n)
            arc2 = arc_edges(n - 1, 3, n)
            d1 = Fraction(2)
            d2 = Fraction(3, 2)
            a = Fraction(1, 2) + Fraction(idx % 3, 8)
            b = Fraction(1, 2)
            delta = d1 - a
            if b < delta:
                delta = b
            rel = "nested"
        else:
            n = 4 + (idx % 5)
            arc1 = arc_edges(0, 2, n)
            arc2 = arc_edges(2, 4, n)
            d1 = Fraction(2)
            d2 = Fraction(1, 2)
            a = Fraction(1, 8) + Fraction(idx % 4, 32)
            b = Fraction(3, 8)
            delta = b
            rel = "disjoint"
        set1 = set(arc1)
        set2 = set(arc2)
        if rel == "nested":
            require(set1.issubset(set2), "nested arcs not nested")
        else:
            require(set1.isdisjoint(set2), "disjoint arcs not disjoint")
        require(ZERO < a < d1, "first variable not interior")
        require(ZERO < b < d2, "second variable not interior")
        require(delta > 0, "delta not positive")
        sym = set1.symmetric_difference(set2)
        loads0 = edge_loads(n, arc1, arc2, d1, d2, a, b)
        a_new = a + delta
        b_new = b - delta
        loads1 = edge_loads(n, arc1, arc2, d1, d2, a_new, b_new)
        for e in range(n):
            if e not in sym:
                require(loads1[e] == loads0[e], "load outside sym diff changed")
            change = 2 * delta * (int(e in set1) - int(e in set2))
            require(loads1[e] - loads0[e] == change, "wrong exchange increment")
            edge_checks += 1
        # Test the universal orientation separately from the original samples.
        t = min(d1 - a, b if rel == "nested" else d2 - b)
        u, v = a + t, b - t if rel == "nested" else b + t
        require(t > 0 and 0 <= u <= d1 and 0 <= v <= d2, "infeasible move")
        require(u == d1 or v in (ZERO, d2), "missed boundary")
        moved = edge_loads(n, arc1, arc2, d1, d2, u, v)
        for e in range(n):
            require(moved[e] <= loads0[e], "oriented move increased load")
        max0 = loads0[0]
        max1 = loads1[0]
        for e in range(n):
            if loads0[e] > max0:
                max0 = loads0[e]
            if loads1[e] > max1:
                max1 = loads1[e]
        require(max1 <= max0, "max load increased under uncrossing")
        at_bound = 0
        if a_new == 0 or a_new == d1:
            at_bound += 1
        if b_new == 0 or b_new == d2:
            at_bound += 1
        require(at_bound >= 1, "no variable driven to a bound")
        before = 2
        after = 0
        if ZERO < a_new < d1:
            after += 1
        if ZERO < b_new < d2:
            after += 1
        require(after < before, "fractional variable count did not drop")
        instances += 1
    return {
        "instances": instances,
        "edge_load_checks": edge_checks,
        "original_samples_peak_nonincreasing": True,
        "oriented_samples_pointwise_nonincreasing": True,
        "opposite_disjoint_counterexample_checked": True,
        "outside_symdiff_invariant": True,
        "relation_kinds": ["nested", "disjoint"],
        "variable_driven_to_bound": True,
        "name": "schrijver_seymour_winkler_uncrossing_exchange",
    }


def min_D_scaled(pairs):
    m = len(pairs)
    best = None
    for mask in range(1 << m):
        total = 0
        zs = []
        for i in range(m):
            u, v = pairs[i]
            step = v if (mask >> i) & 1 else -u
            zs.append(step)
            total += step
        pref = 0
        d = total if total >= 0 else -total
        cut = False
        for step in zs:
            pref += step
            val = 2 * pref - total
            if val < 0:
                val = -val
            if val > d:
                d = val
            if best is not None and d >= best:
                cut = True
                break
        if not cut and (best is None or d < best):
            best = d
    return best


def gcd_int(a, b):
    while b:
        a, b = b, a % b
    return a


def min_D_pairs_exact(pairs):
    scale = 1
    for (u, v) in pairs:
        for den in (u.denominator, v.denominator):
            scale = scale * den // gcd_int(scale, den)
    scaled = []
    for (u, v) in pairs:
        su = u.numerator * (scale // u.denominator)
        sv = v.numerator * (scale // v.denominator)
        scaled.append((su, sv))
    return Fraction(min_D_scaled(scaled), scale)


def grid_max(m, q):
    opts = []
    for u in range(q + 1):
        for v in range(q + 1 - u):
            opts.append((u, v))
    best = -1
    witness = None
    for pairs in itertools.product(opts, repeat=m):
        d = min_D_scaled(pairs)
        if d > best:
            best = d
            witness = pairs
    return best, witness


def scaled_witness(pairs, q):
    return [[fstr(Fraction(u, q)), fstr(Fraction(v, q))] for (u, v) in pairs]


def check_minimax_small():
    qs = (2, 3, 4, 5, 6, 8, 10)
    # m = 1: analytic bound min(u, v) <= (u+v)/2 <= 1/2 on every grid,
    # with equality at (1/2, 1/2), which lies on every even-q grid.
    m1_per_q = {}
    for q in qs:
        best = -1
        for u in range(q + 1):
            for v in range(q + 1 - u):
                small = u if u < v else v
                require(2 * small <= q, "m=1 bound min(u,v) <= 1/2 failed")
                if small > best:
                    best = small
        m1_per_q[str(q)] = fstr(Fraction(best, q))
    d1, _, _ = min_D_exact(((HALF, HALF),))
    require(d1 == HALF, "m=1 tight witness value wrong")
    # m = 2: for z0, z1 the value is |z0| + |z1|, since
    # max(|z0+z1|, |z0-z1|) = |z0| + |z1|.  Hence the optimum is
    # min(u0,v0) + min(u1,v1) <= 1, with equality at halves.
    m2_per_q = {}
    m2_best = Fraction(-1)
    m2_wit = None
    for q in qs:
        b, w = grid_max(2, q)
        val = Fraction(b, q)
        m2_per_q[str(q)] = fstr(val)
        if val > m2_best:
            m2_best = val
            m2_wit = (w, q)
    require(m2_best == ONE, "m=2 grid maximum is not 1")
    # m = 3: exhaustive grid over the same denominators.
    m3_per_q = {}
    m3_best = Fraction(-1)
    m3_wit = None
    for q in qs:
        b, w = grid_max(3, q)
        val = Fraction(b, q)
        m3_per_q[str(q)] = fstr(val)
        if val > m3_best:
            m3_best = val
            m3_wit = (w, q)
    require(m3_best == ONE, "m=3 grid maximum is not 1")
    specific = {}
    cases = {
        "m2_halves": ((HALF, HALF), (HALF, HALF)),
        "m2_asym_23_13": ((Fraction(2, 3), Fraction(1, 3)), (Fraction(1, 3), Fraction(2, 3))),
        "m2_one_zero_half": ((ONE, ZERO), (HALF, HALF)),
        "m3_halves": ((HALF, HALF), (HALF, HALF), (HALF, HALF)),
        "m3_asym": ((Fraction(2, 3), Fraction(1, 3)), (Fraction(1, 3), Fraction(2, 3)), (HALF, HALF)),
        "m3_zero_pad_halves": ((ZERO, ZERO), (HALF, HALF), (HALF, HALF)),
    }
    for key in sorted(cases):
        val, mask, z = min_D_exact(cases[key])
        specific[key] = {
            "D": fstr(val),
            "mask": mask,
            "pairs": [pair_str(p) for p in cases[key]],
            "z": [fstr(x) for x in z],
        }
    require(specific["m2_halves"]["D"] == "1", "m2 halves exact value wrong")
    require(specific["m2_asym_23_13"]["D"] == "2/3", "m2 asym exact value wrong")
    require(specific["m2_one_zero_half"]["D"] == "1/2", "m2 one-zero exact value wrong")
    require(specific["m3_halves"]["D"] == "1/2", "m3 halves exact value wrong")
    require(specific["m3_zero_pad_halves"]["D"] == "1", "m3 padded halves exact value wrong")
    return {
        "D_STAR_M1": HALF,
        "D_STAR_M2_grid": m2_best,
        "D_STAR_M3_grid": m3_best,
        "m1_grid_max_per_q": m1_per_q,
        "m2_grid_max_per_q": m2_per_q,
        "m2_grid_witness": scaled_witness(m2_wit[0], m2_wit[1]),
        "m3_grid_max_per_q": m3_per_q,
        "m3_grid_witness": scaled_witness(m3_wit[0], m3_wit[1]),
        "m3_grid_witness_q": m3_wit[1],
        "name": "exact_finite_m_minimax",
        "q_values": list(qs),
        "specific": specific,
    }


def check_greedy_and_search():
    state = 987654321
    greedy_max = ZERO
    opt_max_200 = ZERO
    pref_checks = 0
    for idx in range(200):
        m = (idx % 12) + 1
        pairs = []
        for _ in range(m):
            # Use a common denominator of 10 for a clean mesh pair.
            state, unum = rand_below(state, 11)
            state, rem = rand_below(state, 11 - unum)
            pairs.append((Fraction(unum, 10), Fraction(rem, 10)))
        for (u, v) in pairs:
            require(u >= 0 and v >= 0 and u + v <= ONE, "pair outside triangle")
        gz = greedy_signing(pairs)
        prefs = prefixes_of(gz)
        for p in prefs:
            require(-HALF <= p <= HALF, "greedy prefix outside interval")
            pref_checks += 1
        gd = D_of_z(gz)
        require(gd <= THREE_HALVES, "greedy D above 3/2")
        if gd > greedy_max:
            greedy_max = gd
        od, _, _ = min_D_exact(pairs)
        require(od <= gd, "optimum above greedy value")
        require(od <= THREE_HALVES, "optimum above 3/2")
        if od > opt_max_200:
            opt_max_200 = od
    # Structured adversarial templates and padding witnesses, m = 5..10.
    templates = [
        (HALF, HALF),
        (Fraction(2, 3), Fraction(1, 3)),
        (Fraction(1, 3), Fraction(2, 3)),
        (ONE, ZERO),
        (ZERO, ONE),
        (Fraction(1, 4), Fraction(3, 4)),
        (Fraction(3, 4), Fraction(1, 4)),
        (Fraction(1, 5), Fraction(4, 5)),
        (Fraction(4, 5), Fraction(1, 5)),
        (Fraction(2, 5), Fraction(3, 5)),
        (Fraction(3, 5), Fraction(2, 5)),
        (Fraction(1, 10), Fraction(9, 10)),
        (Fraction(9, 10), Fraction(1, 10)),
        (Fraction(1, 3), Fraction(1, 3)),
        (ZERO, ZERO),
    ]
    best_overall = ZERO
    best_witness = None
    structured_count = 0

    def consider(pairs):
        nonlocal best_overall, best_witness
        val = min_D_pairs_exact(pairs)
        if val > best_overall:
            best_overall = val
            best_witness = tuple(pairs)
        return val

    for m in range(5, 11):
        for t in templates:
            consider([t] * m)
            structured_count += 1
        for a in templates:
            for b in templates:
                seq = []
                for i in range(m):
                    seq.append(a if i % 2 == 0 else b)
                consider(seq)
                structured_count += 1
        padded = [(ZERO, ZERO)] * (m - 2) + [(HALF, HALF), (HALF, HALF)]
        val = consider(padded)
        require(val == ONE, "padded halves witness value wrong")
        structured_count += 1
    # Deterministic 1/10-mesh sampling plus strict hill climbing per m.
    mesh_best_per_m = {}
    mesh_samples = 0
    for m in range(5, 11):
        local_best = -1
        local_wit = None
        for _ in range(160):
            pairs = []
            for _i in range(m):
                state, unum = rand_below(state, 11)
                state, vnum = rand_below(state, 11 - unum)
                pairs.append((unum, vnum))
            mesh_samples += 1
            d = min_D_scaled(pairs)
            if d > local_best:
                local_best = d
                local_wit = [list(p) for p in pairs]
        for _step in range(14):
            improved = None
            improved_val = local_best
            for i in range(m):
                moves = ((1, 0), (-1, 0), (0, 1), (0, -1), (1, -1), (-1, 1))
                for (du, dv) in moves:
                    cand = [list(p) for p in local_wit]
                    cand[i][0] += du
                    cand[i][1] += dv
                    if cand[i][0] < 0 or cand[i][1] < 0 or cand[i][0] + cand[i][1] > 10:
                        continue
                    val = min_D_scaled(cand)
                    if val > improved_val:
                        improved_val = val
                        improved = cand
            if improved is None:
                break
            local_wit = improved
            local_best = improved_val
        frac_pairs = [(Fraction(u, 10), Fraction(v, 10)) for (u, v) in local_wit]
        exact_val, _, _ = min_D_exact(frac_pairs)
        require(exact_val == Fraction(local_best, 10), "mesh scaled value mismatch")
        mesh_best_per_m[str(m)] = fstr(exact_val)
        if exact_val > best_overall:
            best_overall = exact_val
            best_witness = tuple(frac_pairs)
    require(best_witness is not None, "no witness recorded")
    require(best_overall >= opt_max_200, "search maximum misses greedy sample")
    recheck, _, _ = min_D_exact(list(best_witness))
    require(recheck == best_overall, "recorded witness does not match maximum")
    return {
        "GREEDY_LE_3_2_VERIFIED": True,
        "greedy_max_D_over_200": greedy_max,
        "greedy_prefix_checks": pref_checks,
        "instances_200_opt_max": opt_max_200,
        "max_observed_minimax": best_overall,
        "max_witness_pairs": [pair_str(p) for p in best_witness],
        "mesh_1_10_best_per_m": mesh_best_per_m,
        "mesh_1_10_samples": mesh_samples,
        "name": "greedy_3_2_upper_and_lower_witness_search",
        "structured_instances": structured_count,
    }


def to_jsonable(obj):
    if isinstance(obj, Fraction):
        return fstr(obj)
    if isinstance(obj, dict):
        out = {}
        for key in obj:
            out[key] = to_jsonable(obj[key])
        return out
    if isinstance(obj, (list, tuple)):
        return [to_jsonable(x) for x in obj]
    return obj


def main():
    c1 = check_prefix_suffix()
    c2 = check_uncrossing()
    c3 = check_minimax_small()
    c4 = check_greedy_and_search()
    max_obs = c4["max_observed_minimax"]
    exceeds = max_obs > ONE
    cert = {
        "checks": {
            "check1_prefix_suffix": c1,
            "check2_uncrossing": c2,
            "check3_minimax_small": to_jsonable(c3),
            "check4_greedy_and_search": to_jsonable(c4),
        },
        "checks_passed": 4,
        "d_star_m1": fstr(c3["D_STAR_M1"]),
        "d_star_m2": fstr(c3["D_STAR_M2_grid"]),
        "d_star_m3_grid": fstr(c3["D_STAR_M3_grid"]),
        "exceeds_one_observed": exceeds,
        "greedy_le_3_2_verified": True,
        "max_observed_minimax": fstr(max_obs),
        "notes": [
            "m=1 and m=2 values are analytic; m=3 value is the exhaustive grid maximum over the listed denominators.",
            "The m=2 halves witness has exact D value 1.",
            "max_observed covers the 200 greedy instances, structured templates, padded witnesses, and the 1/10 mesh search.",
        ],
        "uncrossing_verified": True,
        "verdict": "PASS",
    }
    text = json.dumps(cert, indent=2, sort_keys=True) + "\n"
    expected = Path(__file__).with_name("RING_LOADING_CERT.json")
    require(expected.read_bytes() == text.encode("utf-8"), "certificate mismatch")
    sys.stdout.buffer.write(text.encode("utf-8"))


if __name__ == "__main__":
    main()
