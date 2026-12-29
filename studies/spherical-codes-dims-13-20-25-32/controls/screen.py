"""Exact analytic controls. This script produces no certificate coordinates."""
from collections import Counter
import csv
from fractions import Fraction
from itertools import combinations, product
from math import ceil, sumprod
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
DIMS = (*range(13, 21), *range(25, 33))
T = 10**12


def check(ok, reason):
    if not ok:
        raise ValueError(reason)


def rows():
    with (ROOT.parent/"prior_art"/"benchmarks.csv").open(encoding="utf-8", newline="") as f:
        return {(int(r["d"]),int(r["N"])): (int(r["source_N"]), r["token"])
                for r in csv.DictReader(f)}


def coxeter_todd():
    # In GF(4) encode 0,1,w,w^2 by 0,1,2,3. Multiplication by w:
    times_w = (0, 2, 3, 1)
    units = ((0,0), (2,0), (-1,1), (-1,-1))  # (real*2, imaginary*2/sqrt(3))
    for i,v,s in product(range(6), units[1:], (-2,2)):
        row = [0]*12
        row[2*i:2*i+2] = (s*v[0],s*v[1])
        yield tuple(row)
    for a,b,c in product(range(4), repeat=3):
        w = times_w
        hexad = (a,b,c,a^b^c,a^w[b]^w[w[c]],a^w[w[b]]^w[c])
        support = [j for j,h in enumerate(hexad) if h]
        if len(support)==4:
            for signs in product((-1,1), repeat=4):
                row = [0]*12
                for i,s in zip(support,signs):
                    u,v = units[hexad[i]]
                    row[2*i:2*i+2] = (s*u,s*v)
                yield tuple(row)


def affine(m):
    return [sum((((a&i).bit_count() ^ b) & 1) << i for i in range(1<<m))
            for a,b in product(range(1<<m),range(2))]


def barnes_wall():
    for i,j in combinations(range(16),2):
        for x,y in product((-2,2),repeat=2):
            v = [0]*16
            v[i],v[j] = x,y
            yield tuple(v)
    for mask in affine(4):
        if mask.bit_count()==8:
            support = [i for i in range(16) if mask>>i & 1]
            for signs in product((-1,1),repeat=8):
                if sum(signs)%4==0:
                    v = [0]*16
                    for i,s in zip(support,signs):
                        v[i]=s
                    yield tuple(v)


def nr():
    # Find eight pairwise bent quadratic differences, up to a common shift.
    rm = affine(4)
    monomials = [sum(((x>>i) & (x>>j) & 1)<<x for x in range(16))
                 for i,j in combinations(range(4),2)]
    quadratic = [0]
    for term in monomials:
        quadratic += [q^term for q in quadratic]
    bent = {q for q in quadratic if all((q^w).bit_count() in (6,10) for w in rm)}

    def extend(start,pool):
        if len(start)==8:
            return start
        for i,v in enumerate(pool):
            options = [u for u in pool[i+1:] if u^v in bent]
            if len(options)+len(start)>=7:
                out = extend(start+[v],options)
                if out:
                    return out
        return None

    bases = extend([0],sorted(bent))
    check(bases is not None, "Kerdock set")
    return [q^x for q in bases for x in rm]


def quadratic32():
    # Each bit of x^3 is quadratic over GF(2), since squaring is linear.
    def mul(a,b):
        z = 0
        while b:
            if b & 1:
                z ^= a
            b >>= 1
            a <<= 1
            if a & 32:
                a ^= 0b100101  # x^5+x^2+1
        return z

    cube = [mul(x,mul(x,x)) for x in range(32)]
    check(len(set(cube))==32, "cube map")
    layer = [sum(((a & z).bit_count() & 1)<<x for x,z in enumerate(cube))
             for a in range(32)]
    return [u^v for u,v in product(layer,affine(5))]


def golay():
    code = [0]
    generator = sum(1<<i for i in (0,1,5,6,7,9,11))
    for shift in range(12):
        code += [v^(generator<<shift) for v in code]
    extended = [v | ((v.bit_count() & 1)<<23) for v in code]
    check(Counter(map(int.bit_count,extended))=={0:1,8:759,12:2576,16:759,24:1},
          "Golay enumerator")
    return [v for v in extended if v.bit_count()==8]


def cosine(x,weights,norm):
    check(len(x)==len(set(x)), "repeated point")
    y = [tuple(v*w for v,w in zip(p,weights,strict=True)) for p in x]
    check(all(sumprod(a,b)==norm for a,b in zip(x,y)), "inconsistent norms")
    top = max(sumprod(y[i],x[j]) for i,j in combinations(range(len(x)),2))
    return Fraction(top,norm)


def signs_cosine(words,n):
    distance = min((u^v).bit_count() for u,v in combinations(words,2))
    check(distance>0 and all(0<=u<(1<<n) for u in words), "invalid binary input")
    return 1-Fraction(2*distance,n)


def orthogonal(label,dimension,size,value,targets):
    # Add signed axes in all spare dimensions. These contribute 0 and -1 only.
    check(value>0, "expected positive maximum")
    for d in targets:
        yield label,d,size+2*(d-dimension),value


def screen():
    small = list(coxeter_todd())
    check(len(small)==756, "Coxeter-Todd count")
    gram = (1,3)*6
    original = cosine(small,gram,16)
    check(original==Fraction(1,2), "K12 contact")
    yield from orthogonal("K12",12,len(small),original,range(13,16))
    large = list(barnes_wall())
    check(len(large)==4320, "Barnes-Wall count")
    check(cosine(large,(1,)*16,8)==Fraction(1,2), "BW16 contact")
    for label,x,w,norm,targets in (("K12",small,gram,16,range(13,16)),
                                    ("BW16",large,(1,)*16,8,range(16,21))):
        pole = x[0]
        dual = tuple(u*a for u,a in zip(pole,w))
        cap = [tuple(2*a-b for a,b in zip(v,pole)) for v in x
               if 2*sumprod(v,dual)==norm]
        check(len(cap)=={"K12":82,"BW16":280}[label], "cap size")
        s = cosine(cap,w,3*norm)
        yield from orthogonal(label+" projected cap",len(w)-1,len(cap),s,targets)
    words = nr()
    check(signs_cosine(words,16)==Fraction(1,4), "NR distance")
    for d in range(13,17):
        k = 16-d
        cut = [x>>k for x in words if not x & ((1<<k)-1)]
        check(len(cut)==256>>k, "NR shortening size")
        yield "NR shortening",d,len(cut),signs_cosine(cut,d)
    yield from orthogonal("NR and signed axes",16,288,Fraction(1,4),range(16,21))
    for k in range(2,6):
        check(all(signs_cosine(words[j*32:j*32+32],16)==0 for j in range(k)),
              "RM(1,4) basis")
        # Balance a simplex latitude across k mutually unbiased signed bases.
        s = Fraction(k-1,5*k-1)
        check(s == (1-s)/4 - s/(k-1), "height")
        yield "NR simplex latitudes",15+k,32*k,s
    octads = golay()
    intersections = {(u&v).bit_count() for u,v in combinations(octads,2)}
    check(intersections=={0,2,4}, "octad intersections")
    centered = Fraction(24*max(intersections)-8**2,24*8-8**2)
    yield from orthogonal("Golay centered octads",23,len(octads),centered,range(25,33))
    # Project heptads and letters off the all-ones vector and append one
    # weighted coordinate. All pairings are integers after scaling by 23.
    heptads = [u for u in octads if u>>23]
    lines = [tuple(23*((u>>j)&1)-7 for j in range(23))+(1,) for u in heptads]
    lines += [tuple(46*(i==j)-2 for j in range(23))+(-3,) for i in range(23)]
    check(len(lines)==276 and all(sum(x[:23])==0 for x in lines), "line dimension")
    signed = lines + [tuple(-a for a in x) for x in lines]
    line_max = cosine(signed,(1,)*23+(69,),5*23**2)
    check(line_max==Fraction(1,5), "signed line contact")
    yield from orthogonal("Golay signed lines",23,len(signed),line_max,range(25,33))
    larger = quadratic32()
    check(len(larger)==2048 and signs_cosine(larger,32)==Fraction(1,4),
          "RM(2,5) subcode")
    for d in range(27,32):
        k = 32-d
        cut = [x>>k for x in larger if not x & ((1<<k)-1)]
        check(len(cut)==2048>>k, "RM shortening size")
        yield "RM(2,5) subcode shortening",d,len(cut),signs_cosine(cut,d)
    yield "RM(2,5) 1022 and poles",32,1024,signs_cosine(cut[:1022],31)


def main():
    bench = rows()
    writer = csv.writer(sys.stdout,lineterminator="\n")
    writer.writerow(("construction","d","N","maximum","source_N","cohn","ceiling","ticks"))
    for label,d,n,t in screen():
        check(d in DIMS and 2*d<n<=1024, "out of scope")
        m,token = bench[d,n]
        old = Fraction(token)*T
        check(old.denominator==1, "bad baseline")
        units = ceil(t*T)
        writer.writerow((label,d,n,t,m,token,f"0.{units:012}",old-units))


if __name__=="__main__":
    main()
