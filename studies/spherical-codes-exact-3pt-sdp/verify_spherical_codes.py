"""Exact polynomial and PSD checker. No optimizer, external algebra or tolerances."""
from fractions import Fraction as Q
import hashlib
import json
import math
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
ZERO = (0, 0, 0)
C = {(0,): 1}
X = {(1,): 1}
W = {ZERO: 1}
U = {(1, 0, 0): 1}
V = {(0, 1, 0): 1}
T = {(0, 0, 1): 1}


class Invalid(ValueError):
    pass


def require(ok, message):
    if not ok:
        raise Invalid(message)


def reject(*_):
    raise Invalid("forbidden JSON token")


def unique(items):
    out = {}
    for k, v in items:
        require(k not in out, "duplicate key")
        out[k] = v
    return out


def load(data):
    try:
        require(len(data) <= 16000000, "oversized")
        obj = json.loads(data.decode("utf-8"), object_pairs_hook=unique,
                         parse_float=reject, parse_constant=reject)
        todo = [(obj, 0)]
        while todo:
            v, depth = todo.pop()
            require(depth < 16, "depth")
            if type(v) in (dict, list):
                todo.extend((x, depth+1) for x in (v.values() if type(v) is dict else v))
            else:
                require(type(v) in (int, str), "token type")
        return obj
    except (ValueError, RecursionError, UnicodeError, OverflowError) as exc:
        raise Invalid("bad JSON") from exc


def keys(o, names):
    require(type(o) is dict and set(o) == set(names), "object fields")


def seq(o, n):
    require(type(o) is list and len(o) == n, "list size")
    return o


def integer(x, lo, hi):
    require(type(x) is int and lo <= x <= hi, "integer")
    return x


def rat(x):
    require(type(x) is str and 1 <= len(x) <= 300 and x.isascii()
            and all(a in "0123456789-/" for a in x), "rational token")
    try:
        q = Q(x)
    except (ValueError, ZeroDivisionError) as exc:
        raise Invalid("rational syntax") from exc
    require(str(q) == x, "noncanonical rational")
    return q


def integral(values):
    den = math.lcm(*(v.denominator for v in values))
    return den, [v.numerator * (den // v.denominator) for v in values]


def ldl(mat):
    # Fraction-free symmetric elimination. A zero pivot requires a zero row.
    n = len(mat)
    _, flat = integral([v for row in mat for v in row])
    common = math.gcd(*flat) or 1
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


def at(p, s):
    top = max((max(k) for k in p), default=0)
    t = [1, s]
    for _ in range(2, top+1):
        t.append(2*s*t[-1]-t[-2])
    return sum(w*math.prod(t[i] for i in k) for k, w in p.items())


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
    return [W, h1, h2, mul(b[0],mul(b[1],b[2])), g, mul(g,h1), mul(g,h2)]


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


def blocks(D, style, s):
    for l, depth in enumerate([0,1,2,3,2,3,4] if style == "extra" else [0,1,2,3,2]):
        for m in range(3):
            z = list(basis(D-depth,m))
            if style == "contact" and m == 0 and l in (0,4):
                z = [add((1,p),(-at(p,s),W)) for p in z[1:]]
            if z:
                yield 'G'+str(l)+str(m), l, z


def triangle_sos(s, D, style, mats):
    loc = localizers(s)
    parts = {}
    for name,l,z in blocks(D,style,s):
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


def correction(data, D, style, s):
    # All patch entries are weights of explicit products of weighted squares.
    # In contact mode the extra generator s-u precedes Reynolds averaging.
    require(type(data) is list and len(data) <= (2*D+1)**3, "patch size")
    seen = set()
    factors = {}
    sums = {}
    for entry in data:
        a,b,c,v = seq(entry,4)
        k = tuple(integer(i,0,2*D) for i in (a,b,c))
        require(k not in seen and sum(k)+(style=="contact")<=2*D, "patch index")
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
    return mul(sums,add((s,W),(-1,U)) if style=="contact" else W,True)


def verify(o):
    keys(o, "id d s N D style a B F P G patch U floor".split())
    name = o["id"]
    require(type(name) is str and name.isascii() and name.isalnum() and len(name)<=24, "id")
    d = integer(o["d"],3,8)
    s = rat(o["s"])
    require(-1 < s < 1, "domain")
    D = integer(o["D"],0,16)
    N = integer(o["N"],0,10000)
    style = o["style"]
    require((D==0 and style=="lp") or (D>=4 and style in ("bv","contact","extra")), "style")
    require(type(o["a"]) is list and 1 <= len(o["a"]) <= 40 and len(o["a"])%2==0, "pair degree")
    a = list(map(rat,o["a"]))
    require(min(a)>=0, "negative Gegenbauer coefficient")
    B = matrix(o["B"],2)
    F = [matrix(obj,D+1-k) for k,obj in enumerate(seq(o["F"],D+1))]
    b = max(D,len(a)//2)
    p = [matrix(obj,b+1-j) for j,obj in enumerate(seq(o["P"],2))]
    specs = list(blocks(D,style,s)) if D else []
    keys(o["G"],[name for name,_,_ in specs])
    G = {key:matrix(o["G"][key],len(z)) for key,_,z in specs}
    if not D:
        require(B==[[0,0],[0,0]] and F==[[[0]]] and o["patch"]==[], "LP specialization")
    f2,f3,value = assemble(d,D,a,B,F)
    require(value == rat(o["U"]), "objective")
    bound = integer(o["floor"],1,10000)
    require(bound == value.numerator//value.denominator, "floor")
    require(N==0 or N==bound+1, "Tammes threshold")
    require(not add((1,f2),(1,interval_sos(s,p))), "pair identity")
    sos = triangle_sos(s,D,style,G) if D else {}
    require(not add((1,f3),(1,sos),(1,correction(o["patch"],D,style,s))), "triangle identity")
    if style=="contact":
        require(at(f2,s)==at(f3,s)==0, "contact")
    return f2,f3


def obstruction(data, d, s, floor):
    size, masses = seq(data,2)
    integer(size,floor+1,1000)
    require(type(masses) is list and 0<len(masses)<=64, "mass count")
    atoms = [(rat(x),rat(w)) for x,w in (seq(row,2) for row in masses)]
    require(all(-1<=x<=s and w>0 for x,w in atoms) and sum(w for x,w in atoms)==size-1, "LP mass")
    states = [(x,w,Q(1),x) for x,w in atoms]
    for k in range(1,2001):
        # Round bounds outwards. Each P_k itself is computed exactly.
        scale = 10**18
        require(scale+sum(math.floor(scale*w*b) for x,w,a,b in states)>=0, "LP moment")
        if k%8==0:
            total = 0
            for x,w,a,b in states:
                energy = 1 if x==-1 else b*b+Q((a-x*b)**2,1-x*x)
                total += math.isqrt(math.floor(scale*scale*w*w*energy))+1
            if total <= scale:
                return size,k
        states = [(x,w,b,Q((2*k+d-2)*x*b-k*a,k+d-2)) for x,w,a,b in states]
    raise Invalid("LP tail")


def catalog():
    o = load(ROOT.joinpath("portfolio.json").read_bytes())
    require(type(o) is dict and 12<=len(o)<=18, "portfolio count")
    for name, row in o.items():
        require(name.isascii() and name.isalnum() and len(name)<=24, "portfolio id")
        seq(row,8)
    return o


def check_row(name,row,raw):
    o = load(raw)
    require(type(o) is dict and o.get("id")==name, "file binding")
    verify(o)
    require([o["d"],o["s"],o["N"],o["D"],len(o["a"]),o["style"],o["U"],o["floor"]]==row,
            "portfolio mismatch")
    return o


def manifest(data, base=ROOT, expected=None):
    try:
        lines = data.decode("ascii").splitlines()
        files = []
        for line in lines:
            sig,sep,name = line.partition("  ")
            require(sep and len(sig)==64 and name and name!="SHA256SUMS" and
                    all(a not in ("",".","..") for a in name.split("/")), "manifest path")
            f = base.joinpath(name)
            require(f.resolve().is_relative_to(base.resolve()) and f.is_file() and not f.is_symlink(), "file")
            require(hashlib.sha256(f.read_bytes()).hexdigest()==sig, "digest")
            files.append(name)
        require(files==sorted(set(files)) and data.endswith(b"\n"), "manifest order")
        essential = {"verify_spherical_codes.py","mutate_spherical_codes.py","check_known_codes.py",
                     "portfolio.json","lp_obstructions.json","charts.json","generate_spherical_codes.py","REPORT.md",
                     "README.md","PRIOR_ART_SPHERICAL_CODES.md","parity.txt","verification.txt","mutation_audit.txt"}
        essential.update("certificates/"+name+".json" for name in catalog())
        # Integer search seeds never enter the acceptance path. Require them only when shipped,
        # so a seeds-free package can still be sealed and checked.
        if base.joinpath("seeds").is_dir():
            essential.update("seeds/"+name+".json" for name,row in catalog().items() if row[3])
        essential.update({"point_checks.txt","reproduce.py"})
        require((essential if expected is None else expected).issubset(files), "manifest coverage")
    except Invalid:
        raise
    except (UnicodeError,OSError,ValueError) as exc:
        raise Invalid("manifest") from exc


def main(args):
    if args == ["--seal"]:
        manifest(ROOT.joinpath("SHA256SUMS").read_bytes())
        print("SHA256SUMS OK")
    elif args:
        require(len(args)==1, "one input file")
        raw = Path(args[0]).read_bytes()
        obj = load(raw)
        require(type(obj) is dict and type(obj.get("id")) is str and obj["id"] in catalog(), "unknown id")
        check_row(obj["id"],catalog()[obj["id"]],raw)
        print("OK",obj["id"])
    else:
        rows = catalog()
        require({p.stem for p in ROOT.joinpath("certificates").glob("*.json")}==set(rows), "file list")
        lp = load(ROOT.joinpath("lp_obstructions.json").read_bytes())
        keys(lp,[name for name in rows if name[0] in ("s","b")])
        for name,row in rows.items():
            o = check_row(name,row,ROOT.joinpath("certificates",name+".json").read_bytes())
            print("OK",name,"d",o["d"],"s",o["s"],"N",o["N"],"D",o["D"],"L",len(o["a"]),
                  "U",o["U"],"floor",o["floor"],"blocks",4+o["D"]+len(o["G"]),"patch",len(o["patch"]))
            if name in lp:
                size,k = obstruction(lp[name],o["d"],rat(o["s"]),o["floor"])
                print("LP",name,"all degrees >=",size,"tail from",k)
        print("PASS",len(rows),"certificates. Exact pair and triple identities, LDL and floors.")


if __name__=="__main__":
    try:
        main(sys.argv[1:])
    except (Invalid, OSError, ValueError, RecursionError, OverflowError) as exc:
        print("Invalid",str(exc))
        sys.exit(1)
