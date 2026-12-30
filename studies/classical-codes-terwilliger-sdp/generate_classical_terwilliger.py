"""Offline search and exact dual repair. No solver output is trusted by the checkers."""

import hashlib
import json
import math
import os
import sys
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
import verify_classical_terwilliger as V


def sqs10():
    # Exact cover of triples by quadruples.
    options = defaultdict(set)
    for b in combinations(range(10), 4):
        for t in combinations(b, 3):
            options[t].add(b)

    def search(live):
        if not live:
            return []
        t = min(live, key=lambda k: len(live[k]))
        for block in sorted(live[t]):
            take = list(combinations(block, 3))
            clash = set.union(*(live[u] for u in take))
            rest = search({u: blocks - clash for u, blocks in live.items() if u not in take})
            if rest is not None:
                return [block] + rest

    return [sum(1 << i for i in b) for b in search(options)]


def packing11():
    # Search a threefold symmetric packing of triples in quadruples.
    import numpy as np
    from scipy.optimize import LinearConstraint, milp

    def rotate(v):
        return tuple(sorted(3 * (i // 3) + (i + 1) % 3 if i < 9 else i for i in v))

    cols = []
    for v in combinations(range(11), 4):
        orb = sorted({v, rotate(v), rotate(rotate(v))})
        if v == orb[0]:
            cols.append(orb)
    matrix = np.array(
        [[sum(set(t) <= set(v) for v in orb) for orb in cols] for t in combinations(range(11), 3)]
    )
    result = milp(
        [-len(orb) for orb in cols], integrality=1, constraints=LinearConstraint(matrix, 0, 1)
    )
    return [sum(1 << i for i in v) for orb, y in zip(cols, result.x) if y > 0.5 for v in orb]


def witnesses():
    h7 = [v for v in range(128) if all((v & m).bit_count() % 2 == 0 for m in (85, 102, 120))]
    base = [0]
    for i in range(12):
        base += [v ^ (0b101011100011 << i) for v in base]
    extended = [v | ((v.bit_count() % 2) << 23) for v in base]
    octads = [v for v in extended if v.bit_count() == 8]
    mask = min(octads)

    def project(v):
        return sum(
            ((v >> k) & 1) << j for j, k in enumerate(i for i in range(24) if not (mask >> i) & 1)
        )

    nr = [
        project(v)
        for v in extended
        if not v & mask or ((v & mask).bit_count() == 2 and v & (mask & -mask))
    ]
    squares = {i * i % 11 for i in range(1, 11)}
    paley = [0] + [sum(1 << ((i + j) % 11) for j in squares | {0}) for i in range(11)]
    codes = {
        (2, 7, 3, 0): ("Hamming", h7),
        (2, 16, 6, 0): ("Nordstrom-Robinson", nr),
        (2, 23, 7, 0): ("Golay", base),
        (2, 24, 8, 0): ("extended Golay", extended),
        (2, 12, 6, 0): ("Hadamard", paley + [4095 ^ v for v in paley]),
        (2, 10, 4, 4): ("S(3,4,10)", sqs10()),
        (2, 12, 6, 4): (
            "TD(4,3)",
            [
                sum(1 << (3 * i + j % 3) for i, j in enumerate((x, y, x + y, x + 2 * y)))
                for x, y in product(range(3), repeat=2)
            ],
        ),
    }
    codes[2, 11, 4, 4] = ("order-3 packing", packing11())
    codes[2, 23, 8, 11] = ("Golay weight 11", [v for v in base if v.bit_count() == 11])
    codes[2, 21, 8, 0] = ("shortened Golay", [v >> 3 for v in extended if v % 8 == 0])
    codes[2, 13, 6, 0] = ("shortened NR", [v >> 3 for v in nr if v % 8 == 0])
    h13 = [
        v
        for v in range(8192)
        if v.bit_count() % 2 == 0
        and all(sum((i >> j) & (v >> i) & 1 for i in range(13)) % 2 == 0 for j in range(4))
    ]
    codes[2, 13, 4, 0] = ("shortened Hamming", h13)
    for t in (0, 1, 2):
        codes[2, 24 - t, 8, 8 - t] = (
            f"S({5 - t},{8 - t},{24 - t})",
            [v >> t for v in octads if (v + 1) % (1 << t) == 0],
        )
    result = {p: (name, sorted(format(u, f"0{p[1]}b") for u in vs)) for p, (name, vs) in codes.items()}
    # A degree-five factor of X^11-1 over F_3.
    for coeff in product(range(3), repeat=5):
        g = list(coeff) + [1]
        r = [-1] + [0] * 10 + [1]
        for i in reversed(range(7)):
            for j in range(6):
                r[i + j] -= g[j] * r[i + 5]
        if not any(a % 3 for a in r):
            break
    ternary = []
    for m in product(range(3), repeat=6):
        c = [sum(m[j] * g[i - j] for j in range(6) if 0 <= i - j <= 5) % 3 for i in range(11)]
        ternary.append("".join(map(str, c + [(-sum(c)) % 3])))
    result[3, 11, 5, 0] = ("ternary Golay", [s[:-1] for s in ternary])
    result[3, 12, 6, 0] = ("extended ternary Golay", ternary)
    for n, d in [(10, 5), (11, 6)]:
        result[3, n, d, 0] = ("shortened ternary Golay", [s[1 : 1 + n] for s in ternary if s[0] == "0"])
    mul = [0, 2, 3, 1]
    result[4, 6, 4, 0] = (
        "hexacode",
        [
            "".join(map(str, (x, y, z, x ^ y ^ z, x ^ mul[y] ^ mul[mul[z]], x ^ mul[mul[y]] ^ mul[z])))
            for x, y, z in product(range(4), repeat=3)
        ],
    )
    return result


def preflight():
    data = witnesses()
    for params, (name, words) in data.items():
        m = V.Model(params, params == (2, 11, 4, 4))
        counts = V.code_check(m, words)
        rank = m.primal(counts)
        V.check(
            sum(V.F(counts[x] * m.v[i], m.mult[x] * counts[m.zero]) for i, x in m.pair.items())
            == len(words),
            "wrong primal objective",
        )
        print("primal PSD", name, len(words), rank, flush=True)
    return data


def simplex(m):
    # Bland's primal simplex, slack basis, exact tableau.
    cols = [m.pair[i] for i in m.dist]
    n, k = len(cols), len(m.lp)
    tableau = [
        [F(-r[x]) for x in cols] + [F(i == j) for j in range(k)] + [F(1)] for i, r in enumerate(m.lp)
    ]
    tableau.append([F(-m.obj[x]) for x in cols] + [F(0)] * k + [F(1)])
    basis = list(range(n, n + k))
    while any(v < 0 for v in tableau[-1][:-1]):
        j = next(j for j, v in enumerate(tableau[-1]) if v < 0)
        i = min(
            (i for i in range(k) if tableau[i][j] > 0),
            key=lambda i: (tableau[i][-1] / tableau[i][j], basis[i]),
        )
        basis[i] = j
        row = [t / tableau[i][j] for t in tableau[i]]
        for u, r in enumerate(tableau):
            if r[j]:
                tableau[u] = [v - r[j] * w for v, w in zip(r, row)]
        tableau[i] = row
    x = [F(0)] * (n + k)
    for i, b in enumerate(basis):
        x[b] = tableau[i][-1]
    return tableau[-1][-1], x[:n], tableau[-1][n:-1]


def zeroes(m):
    return {t: [[0] * len(ix) for _ in ix] for t, (ix, _) in m.blocks.items()}


def radial(m, dual):
    # Lift a Delsarte polynomial into the radial Schrijver/GST blocks.
    mat = zeroes(m)
    for k, weight in enumerate(dual, 1):
        if weight:
            y = [F(m.eigen(k, i), v) for i, v in enumerate(m.v)]
            norm = sum(v * a * a for a, v in zip(y, m.v))
            for name in ("P.0.0", "N.0.0"):
                for i, a in enumerate(y):
                    for j, b in enumerate(y):
                        mat[name][i][j] += weight * a * b / norm
    den = math.lcm(*(c.denominator for row in mat["P.0.0"] for c in row))
    return den, {t: [[int(c * den) for c in r] for r in a] for t, a in mat.items()}, [0] * m.m, {}


def search(m, optimum, density=1):
    import clarabel as cl
    import numpy as np
    import scipy.sparse as sp

    typ = density * float(optimum) / sum(m.v)
    scale = {o: typ if o[0] == 0 else typ**2 for o in m.free}
    cols = {o: j for j, o in enumerate(m.free)}
    c = np.array([-m.obj.get(o, 0) * scale[o] for o in m.free])
    # Solve primal; record every congruence so that dual rounding undoes it.
    rr, cc, dd, rhs = [], [], [], []

    def push(row, mul):
        for o, a in row.items():
            if o != m.zero:
                rr.append(len(rhs))
                cc.append(cols[o])
                dd.append(-a * mul * scale[o])
        rhs.append(row.get(m.zero, 0) * mul)

    for o in m.free:
        push({o: 1}, 1 / scale[o])
    for row in m.lp:
        push(row, 1)
    scales = {}
    for name, row in m.cuts.items():
        scales[name] = 1 / max(abs(a) * scale.get(o, 1) for o, a in row.items())
        push(row, scales[name])
    cones = [cl.NonnegativeConeT(len(rhs))]
    maps = []
    for name, (ix, entries) in m.blocks.items():
        active = sorted(set(i for i, j in entries if i == j))
        if not active:
            continue
        factors = {}
        for i in active:
            diag = entries[i, i]
            diagscale = max(abs(v) * scale.get(o, 1) for o, v in diag.items())
            factors[i] = 1 / math.sqrt(diagscale)
        cones.append(cl.PSDTriangleConeT(len(active)))
        for v, j in enumerate(active):
            for i in active[: v + 1]:
                mul = factors[i] * factors[j]
                maps.append((name, i, j, mul if i == j else mul / math.sqrt(2)))
                push(entries.get((i, j), {}), mul if i == j else mul * math.sqrt(2))
    A = sp.csc_matrix((dd, (rr, cc)), shape=(len(rhs), len(c)))
    config = cl.DefaultSettings()
    config.verbose = False
    config.max_threads = 1
    config.max_iter = 160
    config.tol_gap_abs = config.tol_gap_rel = config.tol_feas = 2.0e-9
    result = cl.DefaultSolver(
        sp.csc_matrix((len(c), len(c))), c, A, np.array(rhs), cones, config
    ).solve()
    print(m.params, "lp", optimum, "numerical", 1 - result.obj_val, result.status, flush=True)
    den = 10**22
    z = iter(result.z[len(m.free) :])
    lin = [max(0, round(next(z) * den)) for _ in m.lp]
    cuts = {t: max(0, round(next(z) * den * s)) for t, s in scales.items()}
    mat = zeroes(m)
    for t, i, j, s in maps:
        mat[t][i][j] = mat[t][j][i] = round(next(z) * den * s)
    for name, a in mat.items():
        add = 0
        while True:
            try:
                V.ldl(a)
                break
            except ValueError:
                add = max(1, add * 10)
                if add > den * 10**5:
                    raise
                for i, r in enumerate(a):
                    r[i] += add
    # Reprice the linear multipliers at the rounded matrix solution. Eliminate
    # triple constraints by assigning their positive excess among incident pairs.
    from scipy.optimize import linprog

    fixed = {t: v for t, v in cuts.items() if t.startswith("B.")}
    raw, _, _ = V.contract(m, mat, [0] * m.m, fixed)
    routes = {}
    for x in m.free:
        if x[0] and raw[x] > 0:
            routes[x] = ["T." + V.label(x) + "." + str(i) for i in sorted(set(x[:3]))]
    pairs = list(m.obj)[1:]
    rows = [raw, *m.lp]
    shell = [t for t in m.cuts if t.startswith(("S.", "O.", "D."))]
    rows.extend(m.cuts[t] for t in shell)
    units = [den] + [1] * (len(rows) - 1)
    for x, names in routes.items():
        for t in names:
            rows.append({o: a * raw[x] for o, a in m.cuts[t].items() if o != x})
            units.append(-den * m.cuts[t][x])
    costs = [r.get(m.zero, 0) / s for r, s in zip(rows, units)]
    coeff = [[r.get(o, 0) / (s * m.obj[o]) for r, s in zip(rows, units)] for o in pairs]
    eq = np.zeros((len(routes), len(rows)))
    h = 1 + m.m + len(shell)
    for j, names in enumerate(routes.values()):
        eq[j, 0] = -1
        eq[j, h : h + len(names)] = 1
        h += len(names)
    lp = linprog(
        costs,
        coeff,
        [-1] * len(pairs),
        eq,
        np.zeros(len(routes)),
        options={"primal_feasibility_tolerance": 1.0e-9, "dual_feasibility_tolerance": 1.0e-9},
    )
    if lp.success and lp.x[0] > 1.0e-6:
        weights = lp.x / lp.x[0]
        lin = [max(0, round(v * den)) for v in weights[1 : m.m + 1]]
        cuts = dict.fromkeys(m.cuts, 0) | fixed
        for t, v in zip(shell, weights[m.m + 1 :]):
            cuts[t] = max(0, round(v * den))
        h = 1 + m.m + len(shell)
        for x, names in routes.items():
            for t in names:
                cuts[t] = max(0, round(weights[h] * raw[x] / (-m.cuts[t][x])))
                h += 1
    # Exact repair by moving any triple excess to the cheapest incident pair.
    f, _, _ = V.contract(m, mat, lin, cuts)
    for o in m.free:
        if o[0] and f[o] > 0:
            names = ["T." + V.label(o) + "." + str(i) for i in sorted(set(o[:3]))]

            def price(t):
                row = m.cuts[t]
                x = next(x for x in row if x != o)
                return F(row[x], -row[o] * m.obj[x])

            t = min(names, key=price)
            row = m.cuts[t]
            extra = (f[o] - row[o] - 1) // (-row[o])
            cuts[t] += extra
            for x, a in row.items():
                f[x] += extra * a
    den = min(-f[m.pair[i]] // m.v[i] for i in m.dist)
    V.check(den > 0, "dual repair failed")
    return den, mat, lin, {t: v for t, v in cuts.items() if v}


def solve(p, enhanced=False, witness=None, density=1, odd=0):
    m = V.Model(p, enhanced)
    if odd:
        m.parity(odd)
    optimum, xp, yd = simplex(m)
    if witness and len(witness[1]) == optimum:
        proof = radial(m, yd)
    else:
        proof = search(m, optimum, density)
    den, mat, lin, cuts = proof
    f, _, _ = V.contract(m, mat, lin, cuts)
    bound = 1 + F(f[m.zero], den)
    if bound >= optimum:
        den, mat, lin, cuts = radial(m, yd)
        f, _, _ = V.contract(m, mat, lin, cuts)
        bound = 1 + F(f[m.zero], den)
    V.check(not odd or math.floor(bound) + 1 == odd, "parity target")
    meta = {
        "id": V.ident(p, enhanced, odd),
        "params": list(p),
        "level": "odd" if odd else "cut" if enhanced else "base",
        "lp": str(optimum),
        "bound": str(bound),
        "upper": math.floor(bound),
        "witness": witness[0] if witness else "",
        "tag": "N0",
    }
    doc = {
        "statement": meta,
        "lp_primal": list(map(str, xp)),
        "lp_dual": list(map(str, yd)),
        "den": den,
        "matrices": mat,
        "linear": lin,
        "cuts": cuts,
        "slacks": {V.label(o): str(F(-f[o], den * m.obj.get(o, 1)) - int(o in m.obj)) for o in m.free},
        "words": witness[1] if witness else [],
    }
    print(
        meta["id"],
        optimum,
        "->",
        bound,
        "floor",
        meta["upper"],
        "gain",
        int(optimum) - int(bound),
        flush=True,
    )
    return doc


def catalogue(sharp):
    selected = set(sharp)
    cuts = {(2, 11, 4, 4)}
    for d, lengths, plus in [
        (4, [11, 12, 17, 21], [11, 12, 17]),
        (6, [17, 18, 19, 20, 21, 22, 23], [17, 18, 19]),
        (8, [17, 18, 19, 20], [17, 18, 19]),
        (10, [21, 22, 23], [21, 22]),
    ]:
        selected.update((2, n, d, 0) for n in lengths)
        cuts.update((2, n, d, 0) for n in plus)
    for d, cases in [
        (6, [(16, 7), (17, 7), (17, 8), (18, 6), (19, 8), (22, 6), (23, 7), (24, 8)]),
        (8, [(21, 9), (21, 10), (22, 9), (22, 10), (22, 11)]),
    ]:
        selected.update((2, n, d, w) for n, w in cases)
    cuts.update(
        (2, n, d, w)
        for n, d, w in [(17, 6, 7), (21, 8, 10), (22, 8, 10), (22, 6, 6), (23, 6, 7), (24, 6, 8)]
    )
    for q, cases, plus in [
        (
            3,
            [
                (6, 3),
                (7, 3),
                (7, 4),
                (8, 4),
                (9, 4),
                (10, 4),
                (11, 4),
                (12, 5),
                (12, 7),
                (13, 8),
                (14, 9),
            ],
            [(9, 4), (11, 4), (12, 5), (13, 8), (14, 9)],
        ),
        (
            4,
            [(7, 4), (8, 4), (8, 5), (9, 5), (9, 6), (10, 5), (10, 6), (10, 7), (11, 6)],
            [(7, 4), (9, 6), (10, 5), (10, 6), (10, 7), (11, 6)],
        ),
    ]:
        selected.update((q, n, d, 0) for n, d in cases)
        cuts.update((q, n, d, 0) for n, d in plus)
    return [(p, False) for p in sorted(selected)] + [(p, True) for p in sorted(cuts)]


def encode(data):
    return (json.dumps(data, sort_keys=True, separators=(",", ":")) + "\n").encode("ascii")


def build(target):
    sharp = preflight()
    records = []
    folder = target / "certificates"
    folder.mkdir(exist_ok=True, parents=True)
    for p, flag in catalogue(sharp) + [((2, 17, 6, 0), "odd")]:
        density = 2 if p in [(2, 22, 10, 0), (2, 19, 6, 8)] else 1
        witness = sharp.get(p) if flag or p != (2, 11, 4, 4) else None
        doc = solve(p, bool(flag), witness, density, 341 if flag == "odd" else 0)
        raw = encode(doc)
        meta = doc["statement"]
        V.audit(V.parse(raw), meta)
        (folder / (meta["id"] + ".json")).write_bytes(raw)
        records.append(dict(statement=meta, sha256=hashlib.sha256(raw).hexdigest()))
    content = encode(sorted(records, key=lambda rec: rec["statement"]["id"] + ".json"))
    pin = hashlib.sha256(content).hexdigest()
    V.inventory(content, [p.name for p in folder.iterdir()], pin)
    (target / "manifest.json").write_bytes(content)
    print("Manifest", pin, "records", len(records))


if __name__ == "__main__":
    for key in ["OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"]:
        os.environ[key] = "1"
    os.environ["CUDA_VISIBLE_DEVICES"] = ""
    build(Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT / "rebuilt")
