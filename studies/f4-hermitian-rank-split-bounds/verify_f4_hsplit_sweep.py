#!/usr/bin/env python3
"""Independent exact verifier for the GF(4) Hermitian-rank-split sweep
(stdlib only, ZERO floats, NO bare asserts).

Run (R4 x3):  python3 -I -B verify_f4_hsplit_sweep.py ;
              python3 -I -O -B verify_f4_hsplit_sweep.py ;
              python3 -I -B -W error verify_f4_hsplit_sweep.py
Every check is an explicit require() raising RuntimeError (unaffected by -O).
Prints one deterministic JSON document (no timings) to stdout.

GF(4) Hermitian-rank-split checks
  1  Krawtchouk matrices two ways; E_h parity counts by brute force over F4^h (h<=4)
      and closed form.
  2  every exclusion certificate of the sweep (exact integer Farkas), case coverage of
      all Hermitian ranks h, extension-lemma chains, Griesmer exclusions.
  3  improved cells vs the LIVE codetables.de bounds (parsed snapshot + raw sha256).

Self-contained: reads only files inside this folder (the pinned Grassl table
copy pinned_gf4_grassl.csv, the sweep results, and the live snapshot with raw
HTML)."""
import sys, os, json, hashlib, csv
from fractions import Fraction
from math import comb

HERE = os.path.dirname(os.path.abspath(__file__))

FAILS = []


def require(cond, msg):
    if not cond:
        raise RuntimeError("REQUIRE FAILED: " + msg)


def sha(path):
    with open(path, "rb") as f:
        return hashlib.sha256(f.read()).hexdigest()


# ------------------------------------------------------------------ GF(2) helpers
def rows_to_ints(rows):
    out = []
    for r in rows:
        v = 0
        for q in r:
            v ^= 1 << q
        out.append(v)
    return out


def gf2_rank(vecs):
    piv = {}
    for v in vecs:
        for p, row in piv.items():
            if (v >> p) & 1:
                v ^= row
        if v:
            p = (v & -v).bit_length() - 1
            for pp in list(piv):
                if (piv[pp] >> p) & 1:
                    piv[pp] ^= v
            piv[p] = v
    return len(piv)


def read_code(path):
    with open(path) as f:
        t = f.read().split()
    n, mx, mz = int(t[0]), int(t[1]), int(t[2])
    p = 3
    rows = []
    for _ in range(mx + mz):
        w = int(t[p])
        rows.append([int(x) for x in t[p + 1:p + 1 + w]])
        p += 1 + w
    return n, rows[:mx], rows[mx:]


def css_basic(n, HX, HZ):
    X = rows_to_ints(HX)
    Z = rows_to_ints(HZ)
    for x in X:
        for z in Z:
            require((x & z).bit_count() % 2 == 0, "CSS orthogonality")
    rx, rz = gf2_rank(X), gf2_rank(Z)
    roww = sorted(set(len(set(r)) for r in HX + HZ))
    colX = [0] * n
    colZ = [0] * n
    for r in HX:
        for q in r:
            colX[q] += 1
    for r in HZ:
        for q in r:
            colZ[q] += 1
    # Tanner connectivity (X checks)
    par = list(range(n))

    def f(a):
        while par[a] != a:
            par[a] = par[par[a]]
            a = par[a]
        return a
    for r in HX:
        for q in r[1:]:
            ra, rb = f(r[0]), f(q)
            if ra != rb:
                par[rb] = ra
    comps = len(set(f(i) for i in range(n)))
    # 4-cycles: pairs of checks (same type) sharing >= 2 qubits
    def fc(R):
        cnt = 0
        for i in range(len(R)):
            for j in range(i + 1, len(R)):
                s = (R[i] & R[j]).bit_count()
                cnt += s * (s - 1) // 2
        return cnt
    return {"n": n, "rank_HX": rx, "rank_HZ": rz, "k": n - rx - rz, "row_weights": roww,
            "col_weights_X": sorted(set(colX)), "col_weights_Z": sorted(set(colZ)),
            "tanner_components_X": comps, "four_cycles_X": fc(X), "four_cycles_Z": fc(Z)}


def check_logical(n, Hker, Hstab, vec):
    v = 0
    for q in vec:
        v ^= 1 << q
    for r in rows_to_ints(Hker):
        require((r & v).bit_count() % 2 == 0, "logical not in kernel")
    S = rows_to_ints(Hstab)
    require(gf2_rank(S + [v]) == gf2_rank(S) + 1, "witness is a stabilizer")
    return len(set(vec))


def lower_bound(n, Hker, Hstab, L, pool):
    """exhaustive: no logical of weight <= L. returns total nodes."""
    chunks = [list(range(i, n, 32)) for i in range(32)]
    res = pool.map(pydist.css_lower_bound_job, [(n, Hker, Hstab, c, L) for c in chunks])
    found = sum(len(fl) for fl, _ in res)
    require(found == 0, f"logical of weight <= {L} exists")
    return sum(nd for _, nd in res)


def first_logical(n, Hker, Hstab, L):
    E = pydist.Engine(n, Hker, Hstab)
    for r in range(n):
        f, _ = E.search(r, L, first_only=True)
        if f:
            return f[0].bit_count()
    return None


def exact_distance(n, HX, HZ, d, pool, wX=None, wZ=None):
    """prove d_X = d_Z = d: lower bound L=d-1 on both sides + weight-d witnesses."""
    out = {}
    out["dX_lb_nodes"] = lower_bound(n, HZ, HX, d - 1, pool)
    out["dZ_lb_nodes"] = lower_bound(n, HX, HZ, d - 1, pool)
    if wX is not None:
        require(check_logical(n, HZ, HX, wX) == d, "X witness weight")
        require(check_logical(n, HX, HZ, wZ) == d, "Z witness weight")
        out["witnesses"] = "engine witnesses re-verified"
    else:
        require(first_logical(n, HZ, HX, d) == d, "no X logical of weight d found")
        require(first_logical(n, HX, HZ, d) == d, "no Z logical of weight d found")
        out["witnesses"] = "found by pydist"
    out["d"] = d
    return out


# ------------------------------------------------------------------ sweep checks
Q = 4
_K = {}


def kraw(n):
    """Krawtchouk K_j(x) (q=4) by the three-term recurrence in j (exact integer division
    checked); every entry USED by a certificate is re-derived from the direct binomial
    definition in kdirect() (method 2)."""
    if n in _K:
        return _K[n]
    K2 = [[1] * (n + 1), [3 * n - 4 * x for x in range(n + 1)]]
    for j in range(1, n):
        row = []
        for x in range(n + 1):
            num = (3 * (n - j) + j - 4 * x) * K2[j][x] - 3 * (n - j + 1) * K2[j - 1][x]
            require(num % (j + 1) == 0, "recurrence exact division")
            row.append(num // (j + 1))
        K2.append(row)
    _K[n] = K2
    return K2


_KD = {}


def kdirect(n, j, x):
    key = (n, j, x)
    if key not in _KD:
        lo, hi = max(0, j - (n - x)), min(j, x)   # all other terms vanish (binomial = 0)
        _KD[key] = sum((-1) ** s * 3 ** (j - s) * comb(x, s) * comb(n - x, j - s) for s in range(lo, hi + 1))
    return _KD[key]


def E(h, M):
    return M // 2 + (-1) ** h * (M >> (h + 1))


def parity_counts_bruteforce(hmax=4):
    """#{x in F4^h : #nonzero coords even} (= zeros of sum_i N(x_i), N(x)=x^3)."""
    out = {}
    for h in range(hmax + 1):
        z = 0
        for t in range(4 ** h):
            nz = 0
            for _ in range(h):
                nz += (t % 4) != 0
                t //= 4
            z += (nz % 2 == 0)
        require(2 * z == 4 ** h + (-1) ** h * 2 ** h, f"z_h closed form h={h}")
        out[h] = z
    return out


def griesmer_excludes(n, k, d):
    s, p = 0, 1
    for _ in range(k):
        s += -(-d // p)
        p *= Q
    return s > n


CNT = {"certificates": 0, "dual_rows": 0, "kraw_entries_crosschecked": 0}


def check_cert(n, k, d, cert, M):
    """exact Farkas check; returns the constraint form (xs set, B0, B1)."""
    K = kraw(n)
    CNT["certificates"] += 1
    xs = cert["xs"]
    require(all(d <= x <= n for x in xs), "xs range")
    ic = cert["int"]
    Y = ic["Y"]
    Z = {int(j): v for j, v in ic["Z"].items()}
    P, Qv = ic["P"], ic["Q"]
    B0, B1 = cert["B0"], cert["B1"]
    require(all(v >= 0 for v in Z.values()) and P >= 0 and Qv >= 0, "dual signs")
    require(all(1 <= j <= n for j in Z), "dual index range")
    for j in Z:
        for x in list(xs) + [0]:
            require(K[j][x] == kdirect(n, j, x), "Krawtchouk recurrence == direct definition")
            CNT["kraw_entries_crosschecked"] += 1
    for x in xs:
        lhs = Y - sum(v * K[j][x] for j, v in Z.items())
        if B0 is not None:
            lhs += P if x % 2 == 0 else Qv
        require(lhs >= 0, f"dual row x={x}")
        CNT["dual_rows"] += 1
    obj = Y * (M - 1) + sum(v * K[j][0] for j, v in Z.items())
    if B0 is not None:
        obj += P * B0 + Qv * B1
    require(obj < 0, "strictly negative objective")
    return xs, B0, B1


def verify_hsplit(n, k, d, cases):
    """verify that the infeasible cases cover every Hermitian rank h in [hmin, k];
    returns the set of h NOT covered."""
    M = Q ** k
    hmin = max(0, k - n // 2)
    allx = list(range(d, n + 1))
    covered = set()
    for c in cases:
        st = c["status"]
        if "h" in c and st == "impossible":
            require(c["h"] < hmin or c["h"] > k, "impossible case justified")
            continue
        if not st.startswith("infeasible"):
            continue
        if st == "infeasible-empty":
            require(False, "empty case not expected")
        xs, B0, B1 = check_cert(n, k, d, c["cert"], M)
        if "h" in c:
            h = c["h"]
            s = E(h, M) - 1
            require(c["S"] == s, "S = E_h - 1")
            if s == M - 1:   # all-even case: odd variables dropped
                require(B0 is None and xs == [x for x in allx if x % 2 == 0], "all-even form")
            else:
                require(xs == allx and B0 == s and B1 == M - 1 - s, "equality form")
            covered.add(h)
        else:
            ha, hb = c["h_range"]
            lo, hi = c["S_lo"], c["S_hi"]
            require(xs == allx and B0 == hi and B1 == M - 1 - lo, "interval form")
            for h in range(ha, hb + 1):
                require(lo <= E(h, M) - 1 <= hi, "h in interval")
                covered.add(h)
    return set(range(hmin, k + 1)) - covered


def track_B():
    out = {}
    out["parity_counts_bruteforce_h0_4"] = parity_counts_bruteforce(4)
    # E_h sanity for all k<=20: integer, between M/4 and M
    for k in range(1, 21):
        M = Q ** k
        for h in range(0, k + 1):
            e = E(h, M)
            require(4 ** (k - h) * (4 ** h + (-1) ** h * 2 ** h) == 2 * e, "E_h = |R| z_h")
    with open(os.path.join(HERE, "sweep_data/live_codetables_all.json")) as f:
        live = json.load(f)
    for key, rec in live.items():
        n_, k_ = map(int, key.split(","))
        p = os.path.join(HERE, "live_codetables_raw", f"q4_n{n_}_k{k_}.html")
        require(sha(p) == rec["sha256"], "raw html sha256")
    pinned = {}
    with open(os.path.join(HERE, "pinned_gf4_grassl.csv")) as f:
        for n_, k_, l_, h_ in list(csv.reader(f))[1:]:
            pinned[(int(n_), int(k_))] = (int(l_), int(h_))
    with open(os.path.join(HERE, "sweep_data/hsplit_sweep_results.jsonl")) as f:
        R = [json.loads(l) for l in f]
    require(len(R) == 3490 and all("error" not in r for r in R), "sweep complete, no errors")
    cells = []
    nex = {"hsplit": 0, "hsplit+extension": 0, "griesmer": 0}
    strict = 0
    for r in sorted(R, key=lambda r: (r["n"], r["k"])):
        n, k, lo, hi = r["n"], r["k"], r["lo"], r["hi"]
        require(pinned[(n, k)] == (lo, hi), "cell bounds = pinned table")
        exp = hi
        for e in r["exclusions"]:
            d = e["d"]
            require(d == exp and d > lo, "consecutive descent above lo")
            exp -= 1
            if e["method"] == "griesmer":
                require(griesmer_excludes(n, k, d), "griesmer")
            else:
                miss = verify_hsplit(n, k, d, e["cases"])
                if e["method"] == "hsplit":
                    require(not miss, f"all h covered ({n},{k},{d})")
                else:
                    require(e["method"] == "hsplit+extension", "method")
                    require(d % 2 == 1 and miss <= {0, 1}, "only h in {0,1} via extension")
                    n1, k1, d1 = e["extension_cell"]
                    require((n1, k1, d1) == (n + 1, k, d + 1), "extension cell")
                    sub = e["extension_proof"]
                    if sub["method"] == "griesmer":
                        require(griesmer_excludes(n1, k1, d1), "ext griesmer")
                    else:
                        require(not verify_hsplit(n1, k1, d1, sub["cases"]), "ext all h covered")
                if e.get("ordinary") == "infeasible":
                    oc = {"xs": list(range(d, n + 1)), "B0": None, "B1": None, "int": e["ordinary_cert"]}
                    check_cert(n, k, d, oc, Q ** k)
                else:
                    strict += 1
            nex[e["method"]] += 1
        require(r["new_hi"] == exp and r["improved"] == (exp < hi), "new_hi")
        if r["improved"]:
            L = live.get(f"{n},{k}")
            require(L is not None, f"live snapshot for ({n},{k})")
            require((L["lo"], L["hi"]) == (lo, hi), f"live == pinned ({n},{k})")
            require(r["new_hi"] < L["hi"] and r["new_hi"] >= L["lo"], "improves live UB, consistent with LB")
            cells.append([n, k, lo, hi, r["new_hi"], [e["method"] for e in r["exclusions"]],
                          ["ordinary-LP-closes" if e.get("ordinary") == "infeasible" else
                           ("griesmer" if e["method"] == "griesmer" else "strict") for e in r["exclusions"]]])
    out["improved_cells"] = cells
    out["n_improved_cells"] = len(cells)
    out["exclusions_by_method"] = nex
    out["strict_exclusions_ordinary_LP_feasible"] = strict
    # focus cells (the six strict wins) all unconditional now
    focus = {(98, 16): 60, (116, 7): 82, (143, 13): 96, (191, 10): 135, (195, 10): 138, (196, 7): 142}
    got = {(c[0], c[1]): c[4] for c in cells}
    for key, v in focus.items():
        require(got.get(key, 10 ** 9) <= v, f"focus cell {key} unconditional")
    out["focus_cells_unconditional"] = {f"{a},{b}": got[(a, b)] for (a, b) in focus}
    out["counters"] = dict(CNT, kd_cache_size=len(_KD))
    return out


def main():
    doc = {"verifier": "verify_f4_hsplit_sweep.py", "floats_used": False}
    doc["f4HermitianSplit"] = track_B()
    doc["status"] = "ALL CHECKS PASSED"
    print(json.dumps(doc, sort_keys=True, indent=1))


if __name__ == "__main__":
    main()
