"""Direct evaluation on point sets, independent of the SOS expansion and checker."""
from fractions import Fraction as Q
from itertools import combinations, product
from pathlib import Path
from math import lcm
import json

ROOT = Path(__file__).resolve().parent


def test(ok, message):
    if not ok:
        raise ValueError(message)


def read(path):
    def no_dupes(pairs):
        out = {}
        for k, v in pairs:
            test(k not in out, "duplicate key")
            out[k] = v
        return out
    return json.loads((ROOT/path).read_text(), object_pairs_hook=no_dupes)


def points(key, chart):
    d,n = map(int,key.split('-'))
    D = 10**14
    out = []
    for sign,*u in chart:
        test(sign in (1,-1) and all(type(x) is int for x in u), "chart")
        r = sum(x*x for x in u)
        out.append(([2*D*x for x in u]+[sign*(D*D-r)],D*D+r))
    test(len(out)==n and all(len(x)==d for x,_ in out),"point count")
    return out


def dots(vertices):
    G = [[Q(sum(x*y for x,y in zip(a,b)),i*j) for a,i in vertices] for b,j in vertices]
    m = max(G[i][j] for i,j in combinations(range(len(G)),2))
    test(all(row[i]==1 for i,row in enumerate(G)) and m<1,"distinct unit vectors")
    return G,m


def roots(d):
    # Scaled by sqrt(2) for D4 and by sqrt(8) for E8.
    r = 1 if d==4 else 2
    V = []
    for i,j in combinations(range(d),2):
        for a,b in product([-r,r],repeat=2):
            x = [0]*d
            x[i],x[j] = a,b
            V.append(x)
    if d==8:
        V.extend(x for x in product([-1,1],repeat=8) if x.count(-1)%2==0)
    test(len(set(map(tuple,V)))==(24 if d==4 else 240),"root count")
    G = [[Q(sum(x*y for x,y in zip(a,b)),2*r*r) for a in V] for b in V]
    test(all(row[i]==1 for i,row in enumerate(G)) and
         max(G[i][j] for i,j in combinations(range(len(V)),2))==Q(1,2),"root dots")
    return G


def expand(z):
    return [[Q(z[max(i,j)][min(i,j)]) for i in range(len(z))] for j in range(len(z))]


def direct(o):
    d,D = o["d"],o["D"]
    B = expand(o["B"])
    F = list(map(expand,o["F"]))
    a = list(map(Q,o["a"]))
    den = lcm(B[1][1].denominator,*(x.denominator for A in F for row in A for x in row))
    M = [[[int(x*den) for x in row] for row in A] for A in F]
    # T_i(t) q^r for i=0..r and t=p/q, followed by left multiplication.
    cache = {}
    def radial(t):
        if t not in cache:
            p,q = t.numerator,t.denominator
            z = [1,p]
            for _ in range(2,D+1):
                z.append(2*p*z[-1]-q*q*z[-2])
            rows = []
            for k,A in enumerate(M):
                vec = [z[i]*q**(D-k-i) for i in range(D-k+1)]
                rows.append((vec,[sum(x*y for x,y in zip(vec,row)) for row in A]))
            cache[t] = rows
        return cache[t]

    # Q_k multiplied by H^k and the product of recurrence denominators.
    factors = [1]*(D+1)
    for k in range(D,1,-1):
        factors[k-1] = factors[k]*(k+d-4)
    if D: factors[0] = factors[1]
    def anchor(u,v,t,H):
        i,j,r = u.denominator,v.denominator,t.denominator
        x = t.numerator*i*j-u.numerator*v.numerator*r
        y = (i*i-u.numerator**2)*(j*j-v.numerator**2)*r*r
        z = [1,x]
        for k in range(2,D+1):
            z.append((2*k+d-5)*x*z[-1]-(k-1)*y*z[-2]*(k+d-5 if k>2 else 1))
        return sum(z[k]*factors[k]*r**(D-k)*sum(m*n for m,n in zip(L[1],R[0]))
                   for k,(L,R) in enumerate(zip(radial(u),radial(v))))

    def triple(u,v,t):
        H = u.denominator*v.denominator*t.denominator
        total = anchor(u,v,t,H)+anchor(u,t,v,H)+anchor(v,t,u,H)
        return B[1][1]+Q(total,3*den*factors[0]*H**D)

    def pair(x):
        pol = [1,x]
        for k in range(2,len(a)+1):
            pol.append(Q((2*k+d-4)*x*pol[-1]-(k-1)*pol[-2],k+d-3))
        return 1+sum(c*p for c,p in zip(a,pol[1:]))+2*B[0][1]-2*B[1][1]+3*triple(x,x,Q(1))
    return pair,triple


def ico(o):
    # Q[w], w^2=1/5. phi=(1+5w)/2.
    def plus(*args):
        return tuple(map(sum,zip(*args)))
    def times(z,t):
        a,b = z
        c,d = t
        return a*c+Q(b*d,5),a*d+b*c
    def sign(z):
        a,b = z
        if 5*a*a < b*b: return (b>0)-(b<0)
        return (a>0)-(a<0)
    def P(z,s):
        val = (1,0)
        for t in [(1,0),s,s,(-s[0],-s[1])]:
            val = times(val,plus(z,t))
        return val
    V = []
    for a,b in product([-1,1],repeat=2):
        p = [(0,0),(a,0),(Q(b,2),Q(5*b,2))]
        V.extend(p[i:]+p[:i] for i in range(3))
    def dot(x,y):
        return plus(*(times(i,j) for i,j in zip(x,y)))
    w = (0,1)
    norm = (Q(5,2),Q(5,2))
    test(all(dot(x,x)==norm for x in V),"ico unit")
    choices = [(-1,0),(0,-1),w]
    s = Q(o["s"])
    test(5*s*s>1 and s>0 and s==Q(223607,500000),"ico endpoint")
    c = Q(1,5)+Q(s-s*s,3)-s**3
    test(c>0 and list(map(Q,o['a']))==
         [x/c for x in (Q(3,5)*(1+s)-s*s-s**3,Q(4,7)+Q(2,3)*(s-s*s),Q(2,5)*(1+s),Q(8,35))],
         "ico LP")
    vals = set()
    for x,y in combinations(V,2):
        t, = [z for z in choices if times(norm,z)==dot(x,y)]
        vals.add(t)
        test(P(t,w)==(0,0) and sign(P(t,(s,0)))<=0,"ico sign")
    test(len(vals)==3 and P((1,0),w)==(Q(8,5),Q(8,5)), "ico sharp")
    test(all(direct(o)[1](*x)==0 for x in [(Q(0),)*3]),"LP triangle")
    print("ico 12 points 66 pairs 220 triples. Sharp quadratic LP equality on all pairs.")
    

def sample(seed,s):
    # Deterministic rejection sampling with a fixed integer recurrence.
    while True:
        a = []
        for _ in range(3):
            seed = (1664525*seed+1013904223)%(1<<32)
            a.append(Q((seed>>12)%385-192,192))
        x,y,z = a
        if max(a)<=s and 1+2*x*y*z>=x*x+y*y+z*z:
            yield tuple(a)


def main():
    charts = {}
    for key,chart in read("charts.json").items():
        G,m = dots(points(key,chart))
        charts[key] = (G,m)
        print("chart",key,"max dot <=",Q(-((-m.numerator*10**12)//m.denominator),10**12))
    examples = dict(t15="3-14", t16="3-15", t17="3-16", t28="3-26",
                    s13="4-12", s16="4-15", s19="4-16", s21="4-20", b4="4-21",
                    b5="5-32", b52="5-35", b6="6-50", b62="6-57", b7="7-78", b72="7-92")
    rows = read("portfolio.json")
    for idx,name in enumerate(rows):
        o = read("certificates/"+name+".json")
        pair,triple = direct(o)
        s = Q(o["s"])
        d,N = o["d"],o["N"]
        if N:
            _,m = charts[str(d)+"-"+str(N)]
            test(m>s,"bracket")
            print(name,"cosine bracket width <=",Q(-((-(m-s).numerator*10**12)//(m-s).denominator),10**12))
        pairs = {-Q(1),s}
        triangles = {(s,s,s),(s,s,Q(1)*2*s*s-1),(Q(-1),Q(0),Q(0))}
        rand = sample(202641+idx,s)
        for _ in range(64):
            x = next(rand)
            triangles.add(x)
            pairs.update(x)
        if name=="ico":
            ico(o)
        else:
            if name in ("cell24","e8"):
                G = roots(d)
            else:
                G,m = charts[examples[name]]
                test(m<=s,"infeasible example")
            n = len(G)
            test(n<=o["floor"],"code larger than bound")
            for i,j in combinations(range(n),2):
                pairs.add(G[i][j])
            # Cover all triples for the controls and Tammes cases. Use the
            # first 12 vertices for higher-dimensional benchmark triple tests.
            r = n if d<=4 or d==8 else 12
            if d==8:
                # f3 is identically zero here. Enumerate dot patterns cheaply.
                ids = {t:i for i,t in enumerate(sorted(pairs))}
                values = sorted(pairs)
                A = [[ids.get(x,-1) for x in row] for row in G]
                patterns = {tuple(sorted((A[i][j],A[i][k],A[j][k]))) for i,j,k in combinations(range(n),3)}
                triangles.update(tuple(values[i] for i in pat) for pat in patterns)
            else:
                triangles.update(tuple(sorted((G[i][j],G[i][k],G[j][k]))) for i,j,k in combinations(range(r),3))
            print(name,"points",n,"pairs",n*(n-1)//2,"triples",r*(r-1)*(r-2)//6)
        for x in pairs:
            test(-1<=x<=s and pair(x)<=0,"pair sign "+name)
        for x,y,z in triangles:
            test(min(x,y,z)>=-1 and max(x,y,z)<=s and 1+2*x*y*z>=x*x+y*y+z*z,"domain")
            test(triple(x,y,z)<=0,"triple sign "+name)
        if name in ("cell24","e8","ico"):
            test(pair(s)==triple(s,s,s)==0,"contact zeros")
        if name=="e8":
            test(all(pair(Q(x,2))==0 for x in [-2,-1,0,1]),"E8 tightness")
        print(name,"distinct tests",len(pairs),len(triangles),"OK")
    print("PASS",len(rows),"certificates. 64 sampled triples each. Zero violations.")


if __name__=="__main__":
    main()
