"""Rebuild the certificates in ordinary monomials, independently of the primary verifier."""

import argparse
import json
import math
import os
from functools import cache
from fractions import Fraction as Fr
from pathlib import Path
import stat
import sys


class MathFailure(Exception):
    pass


class FormatFailure(Exception):
    pass


def need(test, reason):
    if not test:
        raise MathFailure(reason)


def fields(value, names):
    if not isinstance(value, dict) or set(value) != set(names.split()):
        raise FormatFailure("object fields")


def read_certificate(directory):
    absolute = Path(os.path.abspath(directory))
    current = Path(absolute.anchor)
    for part in absolute.parts[1:]:
        current = current.joinpath(part)
        if stat.S_ISLNK(os.lstat(current).st_mode):
            raise FormatFailure("root path contains a symlink")
    if not stat.S_ISDIR(os.lstat(absolute).st_mode):
        raise FormatFailure("root must be a directory")
    directory = absolute.resolve()
    for name in ("TMPDIR", "TEMP", "TMP"):
        setting = os.getenv(name)
        if setting and Path(setting).resolve().is_relative_to(directory):
            raise FormatFailure("temporary directory inside root")

    def object_from_pairs(pairs):
        obj = dict(pairs)
        if len(obj) != len(pairs):
            raise FormatFailure("duplicate key")
        return obj

    def reject_number(_token):
        raise FormatFailure("only integer JSON numbers are allowed")

    path = directory.joinpath("CERTIFICATES.json")
    if not stat.S_ISREG(os.lstat(path).st_mode):
        raise FormatFailure("certificate must be a regular file")
    content = path.read_bytes()
    if b"\r" in content or len(content) > 12_000_000:
        raise FormatFailure("certificate byte format")
    try:
        return json.loads(content.decode("ascii"), object_pairs_hook=object_from_pairs,
                          parse_float=reject_number, parse_constant=reject_number)
    except (UnicodeError, ValueError, RecursionError) as exc:
        raise FormatFailure("invalid certificate JSON") from exc


def rat(text):
    if type(text) is not str or not 1 <= len(text) <= 500 or not text.isascii():
        raise FormatFailure("expected rational string")
    try:
        value = Fr(text)
    except (ValueError, ZeroDivisionError) as exc:
        raise FormatFailure("rational syntax") from exc
    if str(value) != text:
        raise FormatFailure("noncanonical rational")
    return value


def sym_lower(rows, n):
    need(type(rows) is list and len(rows) == n, "matrix row count")
    M = [[None] * n for _ in range(n)]
    for i, row in enumerate(rows):
        need(type(row) is list and len(row) == i + 1, "lower-triangle row length")
        for j, x in enumerate(row):
            M[i][j] = M[j][i] = rat(x)
    return M


# ---------------------------------------------------------------- exact PSD (rational LDL^T)
def psd(M):
    n = len(M)
    A = [list(r) for r in M]
    for k in range(n):
        p = A[k][k]
        if p < 0:
            return False
        if p == 0:
            if any(A[k][j] for j in range(k + 1, n)):
                return False
            continue
        rk = A[k]
        for i in range(k + 1, n):
            f = Fr(A[i][k], p)
            if f:
                Ai = A[i]
                for j in range(k + 1, n):
                    Ai[j] -= f * rk[j]
    return True


def cheb_list(N):
    T = [[1], [0, 1]]
    for _ in range(2, N + 1):
        a = [0] + [2 * c for c in T[-1]]
        b = T[-2] + [0] * (len(a) - len(T[-2]))
        T.append([x - y for x, y in zip(a, b)])
    return T


CH = cheb_list(22)


@cache
def polynomial(dimension, degree):
    """Solve the zonal differential equation downwards from its leading term."""
    coefficients = [Fr(0)] * (degree + 1)
    coefficients[degree] = Fr(1)
    for exponent in range(degree - 2, -1, -2):
        coefficients[exponent] = Fr(
            (exponent + 2) * (exponent + 1) * coefficients[exponent + 2],
            (exponent - degree) * (exponent + degree + dimension - 2))
    normalizer = sum(coefficients)
    need(normalizer > 0, "zonal normalization denominator")
    return tuple(Fr(coefficient, normalizer) for coefficient in coefficients)


@cache
def integer_polynomial(dimension, degree):
    coefficients = polynomial(dimension, degree)
    denominator = int_scale(coefficients)
    return denominator, tuple(int(denominator*c) for c in reversed(coefficients))


def evaluate(dimension, degree, node):
    denominator, reversed_coefficients = integer_polynomial(dimension, degree)
    total = reversed_coefficients[0]
    node_power = 1
    for coefficient in reversed_coefficients[1:]:
        node_power *= node.denominator
        total = node.numerator*total + coefficient*node_power
    return Fr(total, denominator*node_power)


def uadd(a, b, s=1):
    n = max(len(a), len(b))
    return [(a[i] if i < len(a) else 0) + s * (b[i] if i < len(b) else 0) for i in range(n)]


def umul(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                out[i + j] += x * y
    return out


def utrim(a):
    a = list(a)
    while a and a[-1] == 0:
        a.pop()
    return a


def tadd(acc, p, c=1):
    for k, v in p.items():
        acc[k] = acc.get(k, 0) + c * v


def tmul(p, q):
    out = {}
    for (a, b, c), x in p.items():
        for (d, e, f), y in q.items():
            k = (a + d, b + e, c + f)
            out[k] = out.get(k, 0) + x * y
    return out


def tclean(p):
    return {k: v for k, v in p.items() if v}


_TT = {}


def tensor(a, b, c):
    """Monomial expansion of T_a(u) T_b(v) T_c(t)."""
    key = (a, b, c)
    if key not in _TT:
        out = {}
        for i, x in enumerate(CH[a]):
            if x:
                for j, y in enumerate(CH[b]):
                    if y:
                        for k, z in enumerate(CH[c]):
                            if z:
                                out[(i, j, k)] = x * y * z
        _TT[key] = out
    return _TT[key]


def orbit_sums(p):
    s = {}
    for k, v in p.items():
        kk = tuple(sorted(k))
        s[kk] = s.get(kk, 0) + v
    return {k: v for k, v in s.items() if v}


def int_scale(values):
    den = 1
    for v in values:
        other = v.denominator
        remainder = den % other
        if remainder:
            divisor = other
            while remainder:
                divisor, remainder = remainder, divisor % remainder
            den *= other // divisor
    return den


def quad_form(G, Z):
    """z^T G z in monomials, G Fraction matrix, Z list of monomial dicts."""
    n = len(Z)
    gden = int_scale(x for r in G for x in r)
    zden = int_scale(v for z in Z for v in z.values())
    Gi = [[int(x * gden) for x in r] for r in G]
    Zi = [{k: int(v * zden) for k, v in z.items()} for z in Z]
    q = {}
    for i in range(n):
        w = {}
        row = Gi[i]
        for j in range(n):
            g = row[j]
            if g:
                for k, v in Zi[j].items():
                    w[k] = w.get(k, 0) + g * v
        for (a, b, c), x in Zi[i].items():
            for (d, e, f), y in w.items():
                if y:
                    kk = (a + d, b + e, c + f)
                    q[kk] = q.get(kk, 0) + x * y
    div = gden * zden * zden
    return {k: Fr(v, div) for k, v in q.items() if v}


# ---------------------------------------------------------------- certificate semantics
def sorted_triples(r):
    for a in range(r + 1):
        for b in range(a, r + 1):
            for c in range(b, r + 1):
                if a + b + c <= r:
                    yield a, b, c


def swap(p):
    return (p[1], p[0], p[2])


def basis_tensor(r, mode):
    """Basis elements as lists of {tensor index: coefficient} dicts."""
    out = []
    for a, b, c in sorted_triples(r):
        p = [(a, b, c), (b, c, a), (c, a, b)]
        if mode == 0:
            el = {}
            for q in p + [swap(x) for x in p]:
                el[q] = 1
            out.append(el)
        elif a < b < c:
            d = []
            for x in p:
                d.append({x: 1, swap(x): -1})
            if mode == 1:
                el = {}
                for e in d:
                    tadd(el, e)
                out.append(tclean(el))
            else:
                for e in d[1:]:
                    el = dict(d[0])
                    tadd(el, e, -1)
                    out.append(tclean(el))
        elif mode == 2 and len({a, b, c}) == 2:
            out.append({(a, c, b): 1, (c, a, b): -1})
    return out


def tensor_to_mono(el):
    out = {}
    for (a, b, c), w in el.items():
        tadd(out, tensor(a, b, c), w)
    return tclean(out)


DEPTH = [0, 1, 2, 3, 2]


def blocks(D):
    res = []
    for l, dep in enumerate(DEPTH):
        r = D - dep
        if r < 0:
            continue
        for m in range(3):
            els = [tensor_to_mono(e) for e in basis_tensor(r, m)]
            if els:
                res.append(("G%d%d" % (l, m), l, els))
    return res


def localizers(s):
    def h(idx):
        e = [0, 0, 0]
        e[idx] = 1
        x = tuple(e)
        e2 = tuple(2 * i for i in e)
        return tclean({(0, 0, 0): s, x: s - 1, e2: -1})  # (s-x)(1+x)
    hs = [h(0), h(1), h(2)]
    one = {(0, 0, 0): 1}
    L1 = {}
    for x in hs:
        tadd(L1, x)
    L2 = {}
    for i, j in ((0, 1), (0, 2), (1, 2)):
        tadd(L2, tmul(hs[i], hs[j]))
    L3 = tmul(tmul(hs[0], hs[1]), hs[2])
    g = {(0, 0, 0): 1, (1, 1, 1): 2, (2, 0, 0): -1, (0, 2, 0): -1, (0, 0, 2): -1}
    return [one, tclean(L1), tclean(L2), tclean(L3), g]


def build_Q(n, D):
    """Q_k(u,v,t) = sum_m c_{k-2m} X^{k-2m} Y^m with explicit Gegenbauer of dim n."""
    X = {(0, 0, 1): 1, (1, 1, 0): -1}
    Y = {(0, 0, 0): 1, (2, 0, 0): -1, (0, 2, 0): -1, (2, 2, 0): 1}
    Xp = [{(0, 0, 0): 1}]
    Yp = [{(0, 0, 0): 1}]
    for _ in range(D):
        Xp.append(tmul(Xp[-1], X))
        Yp.append(tmul(Yp[-1], Y))
    Qs = []
    for k in range(D + 1):
        co = polynomial(n, k)
        q = {}
        for m in range(k // 2 + 1):
            c = co[k - 2 * m]
            if c:
                tadd(q, tmul(Xp[k - 2 * m], Yp[m]), c)
        Qs.append(tclean(q))
    return Qs


def build_Hraw(d, D, F):
    Qs = build_Q(d - 1, D)
    H = {}
    for k in range(D + 1):
        Fk = F[k]
        n = len(Fk)
        A = {}
        for i in range(n):
            ri = [0]
            for j in range(n):
                if Fk[i][j]:
                    ri = uadd(ri, [Fk[i][j] * c for c in CH[j]])
            for p, x in enumerate(CH[i]):
                if x:
                    for q, y in enumerate(ri):
                        if y:
                            A[(p, q, 0)] = A.get((p, q, 0), 0) + x * y
        A = tclean(A)
        if A:
            tadd(H, tmul(A, Qs[k]))
    return tclean(H)


def subst_uni(p, which):
    """Substitute a pattern like ('x','x',1) into trivariate p -> univariate coeff list."""
    out = {}
    for (a, b, c), v in p.items():
        e = 0
        for exp, w in zip((a, b, c), which):
            if w == "x":
                e += exp
        out[e] = out.get(e, 0) + v
    n = max(out) + 1 if out else 1
    return [out.get(i, 0) for i in range(n)]


def certify_sdp(o, s):
    fields(o, "d s N D style a B F P G patch U floor")
    dimension, degree, target, style = (o[k] for k in ("d", "D", "N", "style"))
    need(type(degree) is int and 8 <= degree <= 9 and type(target) is int
         and style == "bv", "SDP parameters")
    if type(o["a"]) is not list or len(o["a"]) not in (20, 22):
        raise FormatFailure("SDP pair degree")
    weights = [rat(x) for x in o["a"]]
    need(min(weights) >= 0, "nonnegative Gegenbauer coefficients")
    order = max(degree, len(weights)//2)
    if type(o["P"]) is not list or len(o["P"]) != 2:
        raise FormatFailure("interval blocks")
    if type(o["F"]) is not list or len(o["F"]) != degree + 1:
        raise FormatFailure("harmonic blocks")
    pair_matrix = sym_lower(o["B"], 2)
    intervals = [sym_lower(rows, order + 1 - i) for i, rows in enumerate(o["P"])]
    harmonics = [sym_lower(rows, degree + 1 - k) for k, rows in enumerate(o["F"])]
    specs = blocks(degree)
    fields(o["G"], " ".join(key for key, _, _ in specs))
    grams = {key: sym_lower(o["G"][key], len(elements)) for key, _, elements in specs}
    for matrix in [pair_matrix, *intervals, *harmonics, *grams.values()]:
        need(psd(matrix), "positive semidefinite Gram block")

    kernel = build_Hraw(dimension, degree, harmonics)
    b11, b12 = pair_matrix[0]
    b22 = pair_matrix[1][1]
    f2 = [1 + 2*b12 + b22]
    for j, weight in enumerate(weights, 1):
        f2 = uadd(f2, [weight*c for c in polynomial(dimension, j)])
    for pattern in (("x", "x", 1), ("x", 1, "x"), (1, "x", "x")):
        f2 = uadd(f2, subst_uni(kernel, pattern))
    upper = 1 + sum(weights) + b11 + sum(kernel.values())
    floor = o["floor"]
    need(upper == rat(o["U"]) and type(floor) is int and floor <= upper < floor+1,
         "SDP objective and floor")
    need(target in (0, floor + 1), "SDP exclusion size")

    def interval_form(matrix):
        accumulated = []
        for i, row in enumerate(matrix):
            for j, coefficient in enumerate(row):
                if coefficient:
                    accumulated = uadd(accumulated,
                                       [coefficient*c for c in umul(CH[i], CH[j])])
        return accumulated

    h = [s, s - 1, -1]
    f2 = uadd(f2, interval_form(intervals[0]))
    f2 = uadd(f2, umul(h, interval_form(intervals[1])))
    need(not utrim(f2), "pair identity")

    residual = dict(kernel)
    tadd(residual, {(0, 0, 0): b22})
    loc = localizers(s)
    for key, index, elements in specs:
        tadd(residual, tmul(quad_form(grams[key], elements), loc[index]))
    patch = o["patch"]
    if type(patch) is not list or len(patch) > (2*degree + 1)**3:
        raise FormatFailure("patch list")
    repair = {}
    used = set()
    for entry in patch:
        if type(entry) is not list or len(entry) != 4:
            raise FormatFailure("patch entry")
        i, j, k, value = entry
        index = (i, j, k)
        need(all(type(e) is int and 0 <= e <= 2*degree for e in index),
             "patch indices")
        need(index not in used and sum(index) <= 2*degree,
             "patch degree and coverage")
        used.add(index)
        weight = rat(value)
        if index == (0, 0, 0):
            need(weight > 0, "positive constant patch")
            tadd(repair, {(0, 0, 0): weight})
        else:
            need(weight != 0, "nonzero patch weight")
            tadd(repair, {(0, 0, 0): abs(weight)})
            tadd(repair, tensor(i, j, k), weight)
    tadd(residual, repair)
    need(not orbit_sums(residual), "triangle identity")
    return upper, floor


# Independent check of the all-degree tail in the metric diag(1, 1/h).
# Its two coordinates are P_k and P_(k-1) minus x*P_k.
TAIL = 64
UNITS = 10**22


def tail_bound(dimension, node, weight, chain):
    if node == -1:
        need(chain[TAIL] == 1 and chain[TAIL + 1] == -1, "antipodal parity")
        norm = Fr(1)
    else:
        h = 1 - node**2
        ratio = Fr(TAIL, TAIL + dimension - 2)
        need(h > 0 and 0 < ratio < 1, "tail metric domain")
        a, b, c, d = node, -ratio, h, node*ratio
        need(a*a + Fr(c*c, h) == 1 and a*b + Fr(c*d, h) == 0
             and b*b + Fr(d*d, h) == Fr(ratio**2, h), "tail matrix identity")
        present = chain[TAIL]
        residual = chain[TAIL - 1] - node*present
        need(a*present + b*residual == chain[TAIL + 1], "tail initial step")
        norm = present**2 + Fr(residual**2, h)
        need(h*norm == h*present**2 + residual**2, "tail norm identity")
    square = (UNITS*weight)**2 * norm
    n, d = square.numerator, square.denominator
    upper = 1 + math.isqrt(n // d)
    need(d*(upper-1)**2 <= n < d*upper**2, "tail outward rounding")
    return upper


@cache
def finite_degree_checks(dimension):
    all_coefficients = [polynomial(dimension, k) for k in range(TAIL + 2)]
    need(len(all_coefficients) == 66, "finite moment coverage")
    for k, coefficients in enumerate(all_coefficients):
        need(sum(coefficients) == 1, "Gegenbauer normalization")
        for j, coefficient in enumerate(coefficients):
            above = coefficients[j+2] if j+2 <= k else 0
            need((j+2)*(j+1)*above == (j-k)*(j+k+dimension-2)*coefficient,
                 "zonal differential equation")
        if 1 <= k <= TAIL:
            following = all_coefficients[k+1]
            previous = all_coefficients[k-1]
            lhs = [(k+dimension-2)*value for value in following]
            rhs = uadd([0]+[(2*k+dimension-2)*value for value in coefficients],
                       previous, -k)
            need(lhs == rhs, "Gegenbauer recurrence")


def discrete_dual(case, dimension, cosine, mass):
    atoms = case["atoms"]
    if type(atoms) is not list or not 1 <= len(atoms) <= 64:
        raise FormatFailure("atom count")
    finite_degree_checks(dimension)
    scores = [Fr(1) for _ in range(TAIL)]
    cost, off_diagonal = 0, Fr(0)
    for atom in atoms:
        if type(atom) is not list or len(atom) != 2:
            raise FormatFailure("atom pair")
        node, weight = map(rat, atom)
        need(-1 <= node <= cosine and weight > 0, "dual support or weight")
        off_diagonal += weight
        chain = [evaluate(dimension, k, node) for k in range(TAIL + 2)]
        cost += tail_bound(dimension, node, weight, chain)
        scores = [score + weight*value for score, value in zip(scores, chain[1:TAIL+1])]
    need(off_diagonal == mass - 1, "off-diagonal mass")
    scores += [Fr(UNITS - cost, UNITS)]
    margin = min(scores)
    need(0 < margin < 1, "strict moment margin")
    scaled_mass = off_diagonal * (1 + margin)
    need(all((1 + margin)*score - margin >= margin*margin for score in scores),
         "dilated moment inequality")
    lift = 1 + scaled_mass - mass
    need(lift == off_diagonal*margin and lift > Fr(1, 250), "strict objective lift")
    need(margin == rat(case["margin"]), "reported exact margin")
    return margin, lift, scaled_mass + 1, scores.index(margin) + 1


def projection(cap, source, target):
    fields(cap, "dimension s projected_s cutoff_sq previous_cutoff max_neighbors boundary_delta")
    dimension = cap["dimension"]
    count = cap["max_neighbors"]
    s, q, h, old, delta = (rat(cap[key]) for key in
                           ("s", "projected_s", "cutoff_sq", "previous_cutoff", "boundary_delta"))
    need(type(dimension) is int and dimension == 5 and source["d"] == dimension
         and target["d"] == dimension-1 and s == rat(source["s"]) and q == rat(target["s"]),
         "projection dimensions and cosines")
    need(0 < q < s < 1 and 0 < h < old*old < s*s, "cap interval")
    # The difference of squared quotients has factor b-a and a bracket
    # bounded below by 2*s*(sqrt(h)*(1+h) - 2*s*s).
    need(h*(1+h)**2 > 4*s**4, "algebraic cap monotonicity")
    one = (0, 0, 0)
    left_numerator = {one: s, (1, 0, 1): -1}
    right_numerator = {one: s, (0, 1, 1): -1}
    difference = tmul(tmul(left_numerator, left_numerator), {one: 1, (0, 2, 0): -1})
    tadd(difference, tmul(tmul(right_numerator, right_numerator), {one: 1, (2, 0, 0): -1}), -1)
    bracket = {(0, 0, 1): 2*s, (1, 1, 1): 2*s, (1, 0, 0): -s*s,
               (0, 1, 0): -s*s, (1, 0, 2): -1, (0, 1, 2): -1}
    tadd(difference, tmul({(0, 1, 0): 1, (1, 0, 0): -1}, bracket), -1)
    need(not tclean(difference), "cap squared quotient identity")
    need(s-h == q*(1-h), "cap contact equation")
    upper = rat(target["U"])
    need(type(count) is int and upper // 1 == count, "projected integer ceiling")
    need(0 < delta < h, "witness perturbation")
    for radial_square in (h, h-delta):
        transverse = 1-radial_square
        off = s-radial_square
        determinant = transverse**2 - off**2
        need(transverse > 0 and determinant > 0 and radial_square <= s*s,
             "contact Gram positivity")
        need((off == q*transverse if radial_square == h else q*transverse < off < transverse),
             "sharp projection cutoff")
    return dict(dimension=dimension, s=str(s), projected_s=str(q), cutoff_sq=str(h),
                previous_cutoff=str(old), max_neighbors=count, boundary_delta=str(delta))


def audit(data):
    fields(data, "cases cap")
    labels = "s13 s16 s19 s21 b4 b5 b52 b6 b62 b7 b72".split()
    parameters = (
        (4, "27/100", 13), (4, "9/25", 16), (4, "81/200", 19), (4, "89/200", 21),
        (4, "12/25", 24), (5, "9/20", 38), (5, "12/25", 42), (6, "9/20", 62),
        (6, "12/25", 72), (7, "9/20", 99), (7, "12/25", 123),
    )
    cases = data["cases"]
    need(isinstance(cases, dict) and len(cases) == len(labels) == len(parameters)
         and set(cases) == set(labels), "portfolio coverage")
    for case in cases.values():
        fields(case, "mass atoms margin sdp")
        fields(case["sdp"], "d s N D style a B F P G patch U floor")
    cap = projection(data["cap"], cases["b52"]["sdp"], cases["s16"]["sdp"])
    results = {}
    for label, (dimension, cosine, mass) in zip(labels, parameters, strict=True):
        case = cases[label]
        o = case["sdp"]
        s = rat(o["s"])
        need(type(o["d"]) is int and type(case["mass"]) is int and
             (o["d"], s, case["mass"]) == (dimension, Fr(cosine), mass),
             "companion row parameters")
        margin, lift, lower, active = discrete_dual(case, dimension, s, mass)
        upper, floor = certify_sdp(o, s)
        need(upper < lower and floor < mass, "real and integer separation")
        results[label] = dict(d=dimension, s=str(s), mass=mass, active=active,
                              margin=str(margin), lift=str(lift), lower=str(lower),
                              upper=str(upper), floor=floor)
    need(set(results) == set(cases), "verified portfolio coverage")
    need(results["s16"]["floor"] == cap["max_neighbors"], "verified cap ceiling")
    return {"cases": results, "cap": cap}


def main():
    options = argparse.ArgumentParser(description=__doc__)
    options.add_argument("--root", default=Path(__file__).parent, type=Path)
    options.add_argument("--pure-math", action="store_true",
                         help="recompute all proofs (also the default)")
    args = options.parse_args()
    try:
        if sys.version_info < (3, 10) or os.name != "posix":
            raise FormatFailure("unsupported platform")
        data = read_certificate(args.root)
    except (FormatFailure, OSError) as exc:
        print("REJECT input", exc)
        return 1
    try:
        result = audit(data)
    except FormatFailure as exc:
        print("REJECT input", exc)
        return 1
    except MathFailure as exc:
        print("REJECT algebra", exc)
        return 1
    print(json.dumps(result, sort_keys=True, separators=(",", ":")))
    return 0


if __name__ == "__main__":
    sys.exit(main())
