"""Verify the LP, projection, and companion polynomial certificates over Q."""

import argparse
import json
import math
import os
from fractions import Fraction as Q
from pathlib import Path
import stat
import sys


class InputError(Exception):
    pass


class Algebra(Exception):
    pass


def require(condition, message):
    if not condition:
        raise Algebra(message)


def keys(obj, fields):
    if type(obj) is not dict or set(obj) != set(fields):
        raise InputError("object fields")


def seq(obj, size):
    if type(obj) is not list or len(obj) != size:
        raise InputError("list size")
    return obj


def integer(value, low, high):
    if type(value) is not int:
        raise InputError("expected integer")
    require(low <= value <= high, "integer range")
    return value


def rat(value):
    if (type(value) is not str or not 1 <= len(value) <= 500
            or any(char not in "0123456789-/" for char in value)):
        raise InputError("rational token")
    try:
        result = Q(value)
    except (ValueError, ZeroDivisionError) as exc:
        raise InputError("rational syntax") from exc
    if str(result) != value:
        raise InputError("noncanonical rational")
    return result


def bundle_root(path):
    absolute = Path(os.path.abspath(path))
    current = Path(absolute.anchor)
    for part in absolute.parts[1:]:
        current = current.joinpath(part)
        if stat.S_ISLNK(os.lstat(current).st_mode):
            raise InputError("root path contains a symlink")
    if not stat.S_ISDIR(os.lstat(absolute).st_mode):
        raise InputError("root must be a directory")
    root = absolute.resolve()
    for variable in ("TMPDIR", "TEMP", "TMP"):
        value = os.environ.get(variable)
        if value and Path(value).resolve().is_relative_to(root):
            raise InputError("temporary directory inside root")
    return root


def load(root):
    def unique(pairs):
        result = {}
        for key, value in pairs:
            if key in result:
                raise InputError("duplicate key")
            result[key] = value
        return result

    def invalid(_):
        raise InputError("forbidden JSON number")

    file = root.joinpath("CERTIFICATES.json")
    if not stat.S_ISREG(os.lstat(file).st_mode):
        raise InputError("certificate must be a regular file")
    raw = file.read_bytes()
    if len(raw) > 12_000_000 or b"\r" in raw:
        raise InputError("certificate byte format")
    try:
        return json.loads(raw.decode("ascii"), object_pairs_hook=unique,
                          parse_float=invalid, parse_constant=invalid)
    except (UnicodeError, ValueError, RecursionError) as exc:
        raise InputError("invalid certificate JSON") from exc


ZERO = (0, 0, 0)
C = {(0,): 1}
X = {(1,): 1}
W = {ZERO: 1}
U = {(1, 0, 0): 1}
V = {(0, 1, 0): 1}
T = {(0, 0, 1): 1}


def gcd(left, right):
    left, right = abs(left), abs(right)
    while right:
        left, right = right, left % right
    return left


def integral(values):
    den = 1
    for value in values:
        other = value.denominator
        if den % other:
            den = (den // gcd(den, other)) * other
    return den, [v.numerator * (den // v.denominator) for v in values]


def ldl(mat):
    # Fraction-free symmetric elimination. A zero pivot requires a zero row.
    n = len(mat)
    _, flat = integral([v for row in mat for v in row])
    common = 0
    for value in flat:
        common = gcd(common, value)
        if common == 1:
            break
    common = common or 1
    flat = [x//common for x in flat]
    a = [flat[i*n:(i+1)*n] for i in range(n)]
    prev = 1
    for k, r in enumerate(a):
        p = r[k]
        require(p >= 0, "negative LDL pivot")
        if not p:
            require(not any(r[k:]), "nonzero null row")
            continue
        for i in range(k+1, n):
            row = a[i]
            for j in range(i, n):
                row[j], rem = divmod(row[j]*p - r[i]*r[j], prev)
                require(not rem, "inexact elimination")
        prev = p


def matrix(o, n):
    a = [[rat(v) for v in seq(row, i+1)] for i, row in enumerate(seq(o, n))]
    for i in range(n):
        a[i].extend(a[j][i] for j in range(i+1, n))
    ldl(a)
    return a


def add(*terms):
    p = {}
    for scale, z in terms:
        for k, v in z.items():
            p[k] = p.get(k, 0) + scale*v
    return {k: v for k, v in p.items() if v}


def product(a, b):
    if len(a) == 1:
        return ((a[0]+b[0],), (abs(a[0]-b[0]),))
    i, j, k = a
    l, m, n = b
    return ((x, y, z) for x in (i+l, abs(i-l)) for y in (j+m, abs(j-m))
            for z in (k+n, abs(k-n)))


def mul(a, b, sym=False):
    if not a or not b:
        return {}
    d, p = integral(a.values())
    e, q = integral(b.values())
    out = {}
    for x, v in zip(a, p):
        for y, w in zip(b, q):
            c = v*w
            for key in product(x, y):
                if sym:
                    key = tuple(sorted(key))
                out[key] = out.get(key, 0) + c
    h = d*e*(1 << len(next(iter(a))))
    return {k: Q(v, h) for k, v in out.items() if v}


def gegen(d, count, one, x, y):
    # Homogenize P_k by x = t-uv and y = (1-u^2)(1-v^2).
    z = [one, x]
    for k in range(2, count+1):
        z.append(add((Q(2*k+d-4, k+d-3), mul(x, z[-1])),
                     (Q(1-k, k+d-3), mul(y, z[-2]))))
    return z


def assemble(n, D, a, B, F):
    pair = add((1+2*B[0][1]+B[1][1], C),
               *zip(a, gegen(n, len(a), C, X, C)[1:]))
    tri = add((B[1][1], W))
    cross = add((1, T), (-1, mul(U, V)))
    y = mul(add((1, W), (-1, mul(U, U))), add((1, W), (-1, mul(V, V))))
    h = gegen(n-1, D, W, cross, y)
    power = C
    value = 1 + sum(a) + B[0][0]
    for k, mat in enumerate(F):
        uv = {(i, j, 0): v for i, row in enumerate(mat) for j, v in enumerate(row)}
        tri = add((1, tri), (1, mul(h[k], uv, True)))
        diag = {}
        for (i, j, _), v in uv.items():
            for key in [(i+j,), (abs(i-j),)]:
                diag[key] = diag.get(key, 0) + Q(v, 2)
            if k == 0:
                value += v
                for key in [(i,), (j,)]:
                    diag[key] = diag.get(key, 0) + v
        pair = add((1, pair), (1, mul(power, diag)))
        power = mul(power, add((1, C), (-1, mul(X, X))))
    return pair, tri, value


def basis(r, mode):
    for a in range(r+1):
        for b in range(a, r-a+1):
            for c in range(b, r-a-b+1):
                plus = [(a,b,c), (b,c,a), (c,a,b)]
                minus = [(y,x,z) for x,y,z in plus]
                if mode == 0:
                    yield dict.fromkeys(plus+minus, 1)
                elif a < b < c:
                    odd = [{p:1, q:-1} for p, q in zip(plus, minus)]
                    if mode == 1:
                        yield add(*[(1, v) for v in odd])
                    else:
                        for v in odd[1:]:
                            yield add((1, odd[0]), (-1, v))
                elif mode == 2 and a != c:
                    yield {(a,c,b):1, (c,a,b):-1}


def localizers(s):
    b = [add((s, W), (s-1, x), (-1, mul(x, x))) for x in (U,V,T)]
    g = add((1,W), (2,mul(U,mul(V,T))), *[(-1,mul(x,x)) for x in (U,V,T)])
    h1 = add(*[(1,x) for x in b])
    h2 = add(*[(1,mul(b[i],b[i-1])) for i in range(3)])
    return [W, h1, h2, mul(b[0],mul(b[1],b[2])), g]


def gram(mat, vec):
    # Orbit sums of coefficients represent the S3 average in the orbit-average basis.
    den, vals = integral([mat[i][j] for i in range(len(mat)) for j in range(i+1)])
    vd, vflat = integral([v for p in vec for v in p.values()])
    vi = iter(vflat)
    vec = [[(a,next(vi)) for a in p] for p in vec]
    h = len(vec[0][0][0])
    out = {}
    it = iter(vals)
    for i, p in enumerate(vec):
        for j in range(i+1):
            t = next(it) * (1 if i == j else 2)
            for x, v in p:
                for y, w in vec[j]:
                    f = t*v*w
                    for k in product(x,y):
                        if h == 3:
                            k = tuple(sorted(k))
                        out[k] = out.get(k,0)+f
    q = den*vd*vd*(1 << h)
    return {k:Q(v,q) for k,v in out.items() if v}


def blocks(D):
    for l, depth in enumerate((0, 1, 2, 3, 2)):
        for m in range(3):
            z = list(basis(D-depth,m))
            if z:
                yield 'G'+str(l)+str(m), l, z


def triangle_sos(s, D, mats):
    loc = localizers(s)
    parts = {}
    for name,l,z in blocks(D):
        parts[l] = add((1,parts.get(l,{})),(1,gram(mats[name],z)))
    return add(*[(1,mul(v,loc[l],True)) for l,v in parts.items()])


def interval_sos(s, mats):
    h = add((s,C),(s-1,X),(-1,mul(X,X)))
    def ev(a):
        return gram(a,[{(i,):1} for i in range(len(a))])
    return add((1,ev(mats[0])),(1,mul(h,ev(mats[1]))))


def elementary(k, sign):
    # Explicit weighted square for 1 + sign T_k. Factor 1-x is (s-x)+(1-s).
    def second(j):
        return {(i,):2 if i else 1 for i in range(j,-1,-2)}
    r = k//2
    if k % 2:
        v = add((1,second(r)),(-sign,second(r-1)))
        factor = add((1,C),(sign,X))
    elif sign == 1:
        v = {(r,):1}
        factor = {(0,):2}
    else:
        v = second(r-1)
        factor = add((2,C),(-2,mul(X,X)))
    result = mul(factor,mul(v,v))
    require(result == add((1,C),(sign,{(k,):1})), "factor identity")
    return result


def correction(data, D):
    # All patch entries are weights of explicit products of weighted squares.
    require(type(data) is list and len(data) <= (2*D+1)**3, "patch size")
    seen = set()
    factors = {}
    sums = {}
    for entry in data:
        a,b,c,v = seq(entry,4)
        k = tuple(integer(i,0,2*D) for i in (a,b,c))
        require(k not in seen and sum(k)<=2*D, "patch index")
        seen.add(k)
        w = rat(v)
        require(w != 0, "empty patch")
        if k == ZERO:
            ldl([[w]])
            sums[k] = sums.get(k,0)+w
            continue
        weight = Q(abs(w),4)
        ldl([[weight]])
        for i in (-1,1):
            for j in (-1,1):
                zz = []
                for r, sign in zip(k,(i,j,i*j*(1 if w>0 else -1))):
                    if (r,sign) not in factors:
                        factors[r,sign] = elementary(r,sign)
                    zz.append(factors[r,sign])
                for (x,),u in zz[0].items():
                    for (y,),v in zz[1].items():
                        for (z,),t in zz[2].items():
                            h = (x,y,z)
                            sums[h] = sums.get(h,0)+weight*u*v*t
    return mul(sums,W,True)


def verify(o):
    keys(o, "d s N D style a B F P G patch U floor".split())
    d = integer(o["d"],4,7)
    s = rat(o["s"])
    require(-1 < s < 1, "domain")
    D = integer(o["D"],8,9)
    N = integer(o["N"],0,10000)
    style = o["style"]
    require(style == "bv", "style")
    require(type(o["a"]) is list and 1 <= len(o["a"]) <= 40 and len(o["a"])%2==0, "pair degree")
    a = list(map(rat,o["a"]))
    require(min(a)>=0, "negative Gegenbauer coefficient")
    B = matrix(o["B"],2)
    F = [matrix(obj,D+1-k) for k,obj in enumerate(seq(o["F"],D+1))]
    b = max(D,len(a)//2)
    p = [matrix(obj,b+1-j) for j,obj in enumerate(seq(o["P"],2))]
    specs = list(blocks(D))
    keys(o["G"],[name for name,_,_ in specs])
    G = {key:matrix(o["G"][key],len(z)) for key,_,z in specs}
    f2,f3,value = assemble(d,D,a,B,F)
    require(value == rat(o["U"]), "objective")
    bound = integer(o["floor"],1,10000)
    require(bound == value.numerator//value.denominator, "floor")
    require(N==0 or N==bound+1, "Tammes threshold")
    require(not add((1,f2),(1,interval_sos(s,p))), "pair identity")
    sos = triangle_sos(s, D, G)
    require(not add((1,f3),(1,sos),(1,correction(o["patch"],D))), "triangle identity")
    return value, bound


# (Dimension, cosine, obstruction mass) from the companion certificates.
PORTFOLIO = {
    "s13": (4, Q(27, 100), 13),
    "s16": (4, Q(9, 25), 16),
    "s19": (4, Q(81, 200), 19),
    "s21": (4, Q(89, 200), 21),
    "b4": (4, Q(12, 25), 24),
    "b5": (5, Q(9, 20), 38),
    "b52": (5, Q(12, 25), 42),
    "b6": (6, Q(9, 20), 62),
    "b62": (6, Q(12, 25), 72),
    "b7": (7, Q(9, 20), 99),
    "b72": (7, Q(12, 25), 123),
}
FIRST_TAIL = 64
SCALE = 10**22


def series(dimension, x, end):
    previous, current = Q(1), x
    values = [previous, current]
    for k in range(1, end):
        denom = k + dimension - 2
        following = x * current + Q(k, denom) * (x * current - previous)
        require(denom * following == (2 * k + dimension - 2) * x * current - k * previous,
                "Gegenbauer recurrence")
        values.append(following)
        previous, current = current, following
    require(values[0] == 1 and values[1] == x, "Gegenbauer normalization")
    return values


def tail_radius(dimension, x, w, values):
    if x == -1:
        energy = Q(1)
        require(values[-2] == 1 and values[-1] == -1,
                "antipodal parity")
    else:
        a, b, c = values[-3:]
        gap = 1 - x*x
        require(gap > 0 and dimension > 2, "tail contraction domain")
        energy = b*b + Q((a - x*b)**2, gap)
        term = Q((a - x*b)**2, gap)
        lam = Q(FIRST_TAIL, FIRST_TAIL + dimension - 2)
        next_energy = b*b + Q((c - x*b)**2, gap)
        require(0 < lam < 1 and energy >= b*b and
                energy - next_energy == (1 - lam*lam)*term >= 0,
                "tail energy identity")
    target = SCALE*SCALE*w*w*energy
    rounded = math.isqrt(target // 1) + 1
    require((rounded - 1)**2 <= target < rounded**2,
            "tail outward rounding")
    return rounded


def separation(dimension, cosine, mass, case):
    atoms = case["atoms"]
    if type(atoms) is not list or not 1 <= len(atoms) <= 64:
        raise InputError("atom count")
    support = [(rat(x), rat(w)) for x, w in (seq(pair, 2) for pair in atoms)]
    require(all(-1 <= x <= cosine and w > 0 for x, w in support), "dual support or weight")
    require(sum(w for _, w in support) == mass - 1, "off-diagonal mass")
    moments = [Q(1)] * FIRST_TAIL
    radius = 0
    for x, w in support:
        values = series(dimension, x, FIRST_TAIL + 1)
        radius += tail_radius(dimension, x, w, values)
        for k in range(1, FIRST_TAIL + 1):
            moments[k - 1] += w * values[k]
    require(len(moments) == 64, "finite moment coverage")
    moments.append(1 - Q(radius, SCALE))
    margin = min(moments)
    require(0 < margin < 1, "strict moment margin")
    factor = 1 + margin
    require(all(1 + factor*(value - 1) >= margin**2 for value in moments),
            "dilated moment inequality")
    lift = (mass - 1) * margin
    lower = 1 + factor * sum(w for _, w in support)
    require(lower == mass + lift and lift > Q(1, 250), "strict objective lift")
    require(margin == rat(case["margin"]), "reported exact margin")
    return margin, lift, lower, moments.index(margin) + 1


def cap_bound(cap, cases):
    keys(cap, ("dimension", "s", "projected_s", "cutoff_sq",
               "previous_cutoff", "max_neighbors", "boundary_delta"))
    dimension = integer(cap["dimension"], 5, 5)
    s = rat(cap["s"])
    q = rat(cap["projected_s"])
    square = rat(cap["cutoff_sq"])
    old = rat(cap["previous_cutoff"])
    delta = rat(cap["boundary_delta"])
    maximum = integer(cap["max_neighbors"], 1, 100)
    ambient = cases["b52"]["sdp"]
    projected = cases["s16"]["sdp"]
    require(dimension == ambient["d"] == projected["d"] + 1 and
            s == rat(ambient["s"]) and q == rat(projected["s"]),
            "projection dimensions and cosines")
    require(0 < q < s < 1 and s**4 < square < old**2 < s*s,
            "cap interval and derivative signs")
    numerator = add((s, W), (-1, mul(U, V)))
    residual = add((1, W), (-1, mul(U, U)))
    derivative = add((-1, mul(V, residual)), (1, mul(U, numerator)))
    require(derivative == add((s, U), (-1, V)), "cap derivative identity")
    require((1 - q)*square == s - q and
            Q(s - square, 1 - square) == q, "cap contact equation")
    projected_upper = rat(projected["U"])
    require(maximum <= projected_upper < maximum + 1, "projected integer ceiling")
    # At equal radial squares the Schur complement has diagonal 1-h
    # and off-diagonal s-h. Its two eigenvalues give a Gram witness.
    require(0 < delta < square, "witness perturbation")
    for h in (square, square - delta):
        edge = Q(s - h, 1 - h)
        require(h <= s*s and 1 - s*s > 0 and 1 - h > 0 and 1 + s - 2*h > 0
                and 1 - s > 0 and (1 - h)**2 - (s - h)**2 > 0,
                "contact Gram positivity")
        require((edge == q if h == square else q < edge < 1),
                "sharp projection cutoff")
    return dict(dimension=dimension, s=str(s), projected_s=str(q),
                cutoff_sq=str(square), previous_cutoff=str(old),
                max_neighbors=maximum, boundary_delta=str(delta))


def verify_all(data):
    keys(data, ("cases", "cap"))
    cases = data["cases"]
    require(type(cases) is dict and cases.keys() == PORTFOLIO.keys(),
            "portfolio coverage")
    for case in cases.values():
        keys(case, ("mass", "atoms", "margin", "sdp"))
        keys(case["sdp"], "d s N D style a B F P G patch U floor".split())
    cap = cap_bound(data["cap"], cases)
    results = {}
    for label, expected in PORTFOLIO.items():
        case = cases[label]
        sdp = case["sdp"]
        dimension = integer(sdp["d"], 4, 7)
        cosine = rat(sdp["s"])
        mass = integer(case["mass"], 2, 1000)
        require((dimension, cosine, mass) == expected, "companion row parameters")
        margin, lift, lower, active = separation(dimension, cosine, mass, case)
        upper, floor = verify(sdp)
        require(floor < mass and upper < lower, "real and integer separation")
        results[label] = dict(d=dimension, s=str(cosine), mass=mass, active=active,
                              margin=str(margin), lift=str(lift), lower=str(lower),
                              upper=str(upper), floor=floor)
    require(results.keys() == PORTFOLIO.keys(), "verified portfolio coverage")
    require(cap["max_neighbors"] == results["s16"]["floor"], "verified cap ceiling")
    return dict(cases=results, cap=cap)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path(__file__).parent)
    parser.add_argument("--pure-math", action="store_true",
                        help="recompute all proofs (also the default)")
    args = parser.parse_args()
    try:
        if sys.version_info < (3, 10) or os.name != "posix":
            raise InputError("unsupported platform")
        data = load(bundle_root(args.root))
    except (InputError, OSError) as exc:
        print("REJECT input", exc)
        return 1
    try:
        result = verify_all(data)
    except InputError as exc:
        print("REJECT input", exc)
        return 1
    except Algebra as exc:
        print("REJECT algebra", exc)
        return 1
    print(json.dumps(result, sort_keys=True, separators=(",", ":")))
    return 0


if __name__ == "__main__":
    sys.exit(main())
