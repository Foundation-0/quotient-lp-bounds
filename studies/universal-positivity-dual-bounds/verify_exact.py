"""Standalone verification by integer, rational and rational-pair arithmetic."""
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
import hashlib
import json

ROOT = Path(__file__).resolve().parent

class Invalid(ValueError):
    pass

def need(ok, message):
    if not ok:
        raise Invalid(message)

def bad(_):
    raise Invalid("noninteger JSON number")

def unique(pairs):
    d = dict(pairs)
    need(len(d) == len(pairs), "duplicate key")
    return d

def parse(raw):
    data = json.loads(raw, object_pairs_hook=unique, parse_float=bad, parse_constant=bad)
    def visit(item):
        if type(item) is dict:
            for x in item.values():
                visit(x)
        elif type(item) is list:
            for x in item:
                visit(x)
        else:
            need(type(item) in (int, str, type(None)), "type")
    visit(data)
    return data

def match(x,y):
    need(x == y, "incorrect proof field")

def reject(fn,*args):
    try:
        fn(*args)
    except Invalid:
        return 1
    raise Invalid("mutation survived")

def C(n,k):
    if not 0 <= k <= n:
        return 0
    v = 1
    for i in range(1,min(k,n-k)+1):
        v = v*(n+1-i)//i
    return v

def ceil(x,y):
    return -(-x//y)

def poly(c,x):
    v = 0
    for a in reversed(c):
        v = v*x+a
    return v

def mul(a,b):
    out = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            out[i+j] += x*y
    return out

# Newton interpolation. Input expressions have bidegree at most (40,15)
# before substitution z=y^2. Coefficientwise tests use shifted powers.
def power(values):
    a=[0]*len(values)
    b=[1]
    fac=1
    while values:
        c,r=divmod(values[0],fac)
        need(r == 0, 'nonintegral differences')
        for j,u in enumerate(b):
            a[j]+=c*u
        i=len(b)-1
        b=[u-i*v for u,v in zip([0]+b,b+[0])]
        values=[y-x for x,y in zip(values,values[1:])]
        fac*=i+1
    return a
def coeff(f,q0,z0):
    data=[power([f(i,j) for i in range(q0,q0+41)]) for j in range(z0,z0+16)]
    return [[i,j,x] for i,c in enumerate(zip(*data)) for j,x in enumerate(power(c)) if x]
def H(q,z,t):
    A=1+q**3*z+q**6*z*z
    a=q**3*z-1
    v=q**4*z-1
    f=q**10*z**3-1
    b=q**4*z*z+(q+1)*z-1
    m=A*f-v*t
    p=4*q*a*(A*(A-1)*f-2*(A-1)*v*t)+(v*t)**2
    def J(w):return (q*w-1)*(w-1)
    return p*z*(q+1)*(q*q*z-1)*v*v+4*a*(m*(m-v)*J(q*z)-2*b*m*v*J(q**5*z*z)+b*(b+1)*v*v*J(q**9*z**3))
def quad(q,z):
    b=H(q,z,1)-H(q,z,-1)
    c=2*H(q,z,0)
    return 2*H(q,z,1)-b-c,b,-c
def gap(q,z,c):
    x,y,u=quad(q,z)
    return u-x*c*c*z**3-y*c*z**2
def first(q,adjust=0):
    def pt(j):return (q**j-1)//(q-1)
    def G(j):return pt(j)*pt(j-1)//(q+1)
    b=q**4+q
    A=q**6+q**3+1
    M=q**12+q**9+q**8+q**6+q**5+q**4+3-2*q**4*(q-1)-adjust
    D=A*pt(10)-M*pt(4)
    w=4*(pt(4)-1)
    P=w*(pt(10)*A*(A-1)-2*(A-1)*D)+(D-1)**2
    return M,D,w*(2*b*M*G(6)-b*(b+1)*G(10)-M*(M-1)*G(2))-P*(G(3)-G(2))

def check_positive(c):
    need(c[0][:2] == [0,0] and all(x>0 for i,j,x in c), "polynomial sign")

def upgraded(c):
    def at(q,y):
        # Direct substitution into H, without squaring an inequality.
        return -2*H(q,y*y,poly(c,q)*y**3)
    cols = [power([at(q,y) for q in range(2,43)]) for y in range(1,32)]
    result = [[i,j,x] for i,col in enumerate(zip(*cols))
              for j,x in enumerate(power(col)) if x]
    check_positive(result)
    return result

def subspaces(data,t):
    expected = {}
    for j,key in enumerate(('M','D','negative_gap')):
        v = power([first(q)[j] for q in range(3,48)])
        while v[-1] == 0:
            v.pop()
        need(min(v)>=0 and v[0]>0, "univariate sign")
        expected[key] = v
    match(data['univariate'],expected)
    a = coeff(lambda q,z:quad(q,z)[0],2,1)
    b = coeff(lambda q,z:quad(q,z)[1],2,1)
    g = coeff(lambda q,z:gap(q,z,q**5-4),2,1)
    for c in (a,b,g):
        check_positive(c)
    match(data['family'],dict(quadratic=a,linear=b,gap=g))
    count = 0
    for v in (a,b,g):
        for i,(r,s,k) in enumerate(v):
            count += reject(match,v[:i]+[[r,s,k+1]]+v[i+1:],v)
    match(count,616)
    l,r,e = t['shift']
    def sharpened(q):
        return first(q,(q-l)*(q-r)**e)
    for q in (3,4):
        need(min(sharpened(q))>0,"small q")
    v = [power([sharpened(q)[j] for q in range(5,50)]) for j in range(3)]
    need(all(row[0]>0 and min(row)>=0 for row in v),"shift sign")
    match([sharpened(q)[2] for q in (3,4,5)],[4581252,12673360,330728970])
    c = t['c']
    match(len(c),6)
    delta = power([poly(c,q)-q**5+4 for q in range(2,8)])
    need(min(delta)>=0 and delta[0]>=3, "strict family difference")
    new = upgraded(c)
    saved = parse((ROOT/'coefficients.json').read_bytes())
    match(saved,dict(gap=new,shifted=[trim(row[:]) for row in v]))
    for i,(r,s,k) in enumerate(new):
        count += reject(match,new[:i]+[[r,s,k-1]]+new[i+1:],saved['gap'])
    count += reject(upgraded,[3,3,0,-1,-2,2])
    # Gaussian counts at independent rational sizes check all scaling factors.
    for q in (2,3,4,5,7,8,9,11,13,16):
        for k in range(4,10):
            n,z = 3*k-2,q**(k-4)
            def pt(j):
                return (q**j-1)//(q-1)
            def gauss(j):
                return pt(j)*pt(j-1)//(q+1)
            A,V,N = pt(n-1)//pt(k-1),pt(k),pt(n)
            b0 = q**4*z*z+(q+1)*z-1
            for u in (0,1,F(7,3)):
                D,M = u*V,F(N*A,V)-u
                P = N*A*(A-1)-2*(A-1)*D+F(D*D,4*(V-1))
                upper = P*(gauss(n-2*k+1)-gauss(n-2*k)) + M*(M-1)*gauss(n-2*k)
                upper += b0*(b0+1)*gauss(n)-2*b0*M*gauss(n-k)
                match(H(q,z,u),4*(q**(k-1)-1)*(q**k-1)**2*(q-1)**2*(q+1)*upper)
            def bound(w):
                return (N*A-1-isqrt(w*w*z**3*V*V))//V
            need(bound(q**5-4)-bound(poly(c,q))>=3, "square root transfer")
            if q in (2,3,4) and k in (4,5,7):
                print("family",q,k,bound(q**5-4),bound(poly(c,q)))
    Z,R = 72636421,47270223
    match(Z,((3**10-1)//2)*((3**9-1)//2)//4)
    match(R,558417*((3**6-1)//2)*((3**5-1)//2)//4-84*Z)
    need(F(R*(Z-R),Z)>F(first(3)[2],156)==29367,"continuous section test")
    print("positive coefficients",len(a),len(b),len(g),len(new),
          "new univariate gap",*[x for x in v[-1] if x])
    return count

def above(B,a,b,L):
    # B >= L*(sqrt(a)-sqrt(b))^2
    need(L>0 and a>=0 and b>=0, "radical domain")
    v = B-L*(a+b)
    return v>=0 or v*v<=4*L*L*a*b

def primal(p,U):
    terms,co = p['sos'],p['coeff']
    d = 156
    match(len(co),d+1)
    need(len(terms)==2 and 0<co[0]<co[1] and min(co)>=0 and co[-1]>0, "primal domain")
    calc = [0]*(d+1)
    for w,h in terms:
        need(w>0 and len(h)==d+1,"square")
        v = mul(h,h[::-1])
        for j in range(d+1):
            calc[j] += w*(1+(j!=0))*v[d+j]
    match(calc,co)
    a,b,S = co[1],co[0],sum(co[1:])
    need(above(S,a,b,U-F(1,10**9)) and not above(S,a,b,U), "primal comparison")
    return calc

def line(block):
    if block is None:
        return F(1),F()
    d,cap = block['d'],block['cap']
    need(2<=d<=540 and cap>0 and 0<len(block['atoms'])<=2*d+4, "support")
    h = [((i+1)*(d+1-i))**2 for i in range(d+1)]
    corr = mul(h,h[::-1])[d:]
    den = 2**50
    moments = [0]*(d+1)
    for x,w in block['atoms']:
        need(abs(x)<=den and w>0,"atomic sign")
        a,b = w,w*x
        for i in range(d+1):
            moments[i] += a
            a,b = b,2*x*b-(a<<100)
    for k in range(2,d+1):
        need(moments[k]*corr[k] <= (cap*corr[0])<<(50*k), "moment cap")
    return 1-F(moments[1]*corr[1],cap*corr[0]*den),-F(moments[0],cap)

def segments(lines,ends,L):
    need(len(ends)==len(lines) and ends[-1]==2,"right edge")
    start = F(1)
    for (a,b),end in zip(lines,ends):
        need(start<end and all(above(a*t+b,t,1,L) for t in (start,end)),"endpoint")
        start = end

def landau(data,t):
    L,U = F(t['lower'],10**11),F(t['upper'],10**9)
    expanded = primal(data['primal'],U)
    d = data['dual']
    match((d['degree'],F(d['bound'])),(0,F(862203,25000)))
    old = d['segments']
    lines = [line(c) for _,c in old]
    segments(lines,[F(x,10**11) for x,_ in old],F(d['bound']))
    active = [lines[k] for k in t['switch']]
    knots = []
    for (a,b),(e,f) in zip(active,active[1:]):
        need(e>a, "slope")
        x = (b-f)/(e-a)
        match(a*x+b,max(p*x+q for p,q in lines))
        knots.append(x)
    ends = knots+[F(2)]
    segments(active,ends,L)
    count = reject(segments,active,ends,L+F(1,10**11))
    count += reject(segments,active,ends[:-1],L)
    count += reject(segments,active,[ends[1]]+ends[1:],L)
    count += reject(primal,data['primal'],U-F(1,10**9))
    for _,c in old[1:]:
        count += reject(line,dict(c,cap=1))
        atom = c['atoms'][0]
        count += reject(line,dict(c,atoms=[[atom[0],-atom[1]]]))
    p = data['primal']
    for j in range(len(p['coeff'])):
        v = list(p['coeff'])
        v[j] += 1
        count += reject(match,v,expanded)
    for i,(w,h) in enumerate(p['sos']):
        b = list(p['sos'])
        b[i] = [w+1,h]
        count += reject(primal,dict(p,sos=b),U)
    match((U-L)*10**11,2386656)
    print("all-degree envelope",L,U,"width",U-L,"switch floors at scale 10^16",
          *[x*10**16//1 for x in knots])
    return count

# Rational pairs represent a + b*sqrt(897). Only the positive real place is used.
class Quad:
    def __init__(self,a,b=0):
        self.a,self.b = F(a),F(b)
    def __neg__(self):
        return Quad(-self.a,-self.b)
    def __add__(self,y):
        y = lift(y)
        return Quad(self.a+y.a,self.b+y.b)
    __radd__ = __add__
    def __sub__(self,y):
        return self+(-y)
    def __rsub__(self,y):
        return y+(-self)
    def __mul__(self,y):
        y = lift(y)
        return Quad(self.a*y.a+897*self.b*y.b,self.a*y.b+self.b*y.a)
    __rmul__ = __mul__
    def __truediv__(self,y):
        y = lift(y)
        n = y.a*y.a-897*y.b*y.b
        need(n!=0,"zero norm")
        return self*Quad(y.a/n,-y.b/n)
    def __rtruediv__(self,y):
        return lift(y)/self
    def __eq__(self,y):
        y = lift(y)
        return self.a==y.a and self.b==y.b
    def __gt__(self,y):
        z = self-y
        a,b = z.a,z.b
        if b<0:
            return a>0 and a*a>897*b*b
        return a>0 or (b>0 and a*a<897*b*b)
    def __lt__(self,y):
        return lift(y)>self

def lift(x):
    return x if type(x) is Quad else Quad(x)

def trim(c):
    while c and c[-1]==0:
        c.pop()
    return c

def sturm(f,l,r):
    chain = [list(map(F,f)),[F(i*a) for i,a in enumerate(f) if i]]
    while len(chain[-1])>1:
        a,b = list(chain[-2]),chain[-1]
        while len(a)>=len(b):
            start = len(a)-len(b)
            q = a[-1]/b[-1]
            for i,x in enumerate(b):
                a[start+i] -= q*x
            trim(a)
        need(a,"non-squarefree")
        chain.append([-x for x in a])
    def variations(x):
        y = [poly(p,x) for p in chain]
        need(0 not in y,"endpoint zero")
        return sum(a*b<0 for a,b in zip(y,y[1:]))
    need(variations(l)==variations(r)+1,"isolation")

def gegen(kmax):
    # Dimension five, normalized at one.
    rows = [[F(1)],[F(0),F(1)]]
    for k in range(1,kmax):
        p = [F()] + [(2*k+3)*x for x in rows[k]]
        for j,a in enumerate(rows[k-1]):
            p[j] -= k*a
        rows.append([v/(k+3) for v in p])
    return rows

def expand(f,rows):
    f = list(f)
    c = [0]*len(f)
    for k in reversed(range(len(f))):
        c[k] = f[k]/rows[k][k]
        for j,x in enumerate(rows[k]):
            f[j] -= c[k]*x
    need(all(x==0 for x in f), "basis identity")
    return c

def cone_seven(t):
    f = t['quadratic']
    L = F(72374895659359,10**12)
    U = L+F(1,10**12)
    sturm(f,L,U)
    n = Quad(F(-5,2),F(5,2))
    need(L<n<U and poly(f,n)==0 and f[-1]==1,"dual root")
    s = 2*(n-50)/(3*(n-30))
    p = (n-70)/(21*(n-30))
    a = F(15,7)-2*s
    H0 = [p,-s,F(1)]
    mean = (n/5-2)/(n-2)
    edge = F(2,5)
    need(a>1 and p>0 and 0<mean<edge and poly(H0,mean)<0<poly(H0,edge),
         "two positive locations")
    rows = gegen(18)
    P = [p,0,-s,0,F(1)]
    G = mul(mul(P,P),[a,a,-1,-1])
    c = expand(G,rows)
    need(c[0]>0 and c[8]==0 and all(x<0 for x in c[9:]),"primal signs")
    match(sum(G),n*c[0])
    # Reduce monomials in y modulo y^2-s*y+p; no root approximations.
    def reduce_h(q):
        x,y = Quad(0),Quad(0)
        for v in reversed(q):
            x,y = v-p*y,x+s*y
        return x,y
    def moment(k):
        x,y = reduce_h(rows[k][::2])
        return 2+(n-2)*x+(n/5-2)*y
    match(moment(0),n)
    need(all(moment(k)==0 for k in (2,4,6,10)),"contact moments")
    need(all(moment(k)>1 for k in (8,12,14,16,18)),"positive moments")
    j,h = rows[18][::2],rows[17][1::2]
    x,y = reduce_h(mul(j,j))
    u,v = reduce_h([0]+mul(j,h))
    w,z = reduce_h([0]+mul(h,h))
    tail = [x-2*u+w,y-2*v+z]
    for r in (0,edge):
        need((n-2)*(n-2)*poly(tail,r)<4*(1-r),"infinite tail")
    return reject(sturm,f,U,U+1)

def cone_five():
    rows = gegen(8)
    a = F(1,7)
    r = [poly(p[j%2::2],a) for j,p in enumerate(rows)]
    need(all(2+28*r[k]==0 for k in (2,4)) and min(r[6],r[8])>F(-1,14),"moments")
    E = r[8]**2-2*a*r[8]*r[7]+a*r[7]**2
    need(E*196<1-a,"tail")
    match(expand(mul([1,1],mul([-1,0,7],[-1,0,7])),rows)[0],F(12,5))

def smooth(parameters):
    D,num,den,N = parameters
    need(D==80 and N==73 and 0<num<den,"kernel domain")
    # Coefficients of P_k Z in normalized Gegenbauer basis up to degree 3D.
    def h(i):
        return (2*i+3)*(i+2)*(i+1)//6
    coeff = [(D+1-i)*(D+4+i) for i in range(D+1)]
    Z = [F(h(i)*w) for i,w in enumerate(coeff)]
    def pair(v):
        return sum(x*w for x,w in zip(v,coeff))
    def xmul(v):
        r = [F()]*(len(v)+1)
        for i,x in enumerate(v):
            r[i+1] += x*F(i+3,2*i+3)
            if i:
                r[i-1] += x*F(i,2*i+3)
        return r
    b = [F(1)]
    old,cur = Z,xmul(Z)
    norm = pair(Z)
    for k in range(1,2*D+2):
        b.append(pair(cur)/norm)
        v = xmul(cur)
        for i,x in enumerate(old):
            v[i] -= F(k,2*k+3)*x
        old,cur = cur,[x*F(2*k+3,k+3) for x in v]
    need(b[-1]==0 and min(b[:-1])>0, "kernel bandwidth")
    rows = gegen(6)
    m = [F(N-2)]
    for k in (2,4,6):
        row = rows[k][::2]
        m.append((-2/b[k]-sum(x*y for x,y in zip(row,m)))/row[-1])
    u = F(num,den)
    v = (m[3]-m[2]*u)/(m[2]-m[1]*u)
    A,B = (v*m[1]-m[2])/(u*(v-u)),(m[2]-u*m[1])/(v*(v-u))
    R = m[0]-A-B
    need(0<u<v<1 and min(A,B,R)>0,"positive mass")
    def radial(y):
        x,z = F(1),F(1)
        out = [x]
        for k in range(1,2*D):
            x,z = z,((2*k+3)*(y if k%2 else 1)*z-k*x)/(k+3)
            if k%2:
                out.append(z)
        return out
    V = [2+b[2*k]*(A*i+B*j+R*z)
         for k,(i,j,z) in enumerate(zip(radial(u),radial(v),radial(F(0))))]
    match(V[:4],[N,0,0,0])
    need(min(V[4:])==V[5]>F(1,50),"smoothed moments")

def rank_certificate(t):
    for s,N in zip((2,3),t['spherical']):
        D = C(4+s,s)
        for r in range(2,6):
            need(D*(r-1)>(N-1-2*D)*C(r+s-1,s),"rank obstruction")
        need(N%2==0 and (N-1)%2==1,"parity")
    match(t['spherical'],[34,74])
    # Tight and first-excess sign matrices.
    for L,y,lo in [(15,F(1,7),2),(8,F(3,35),1)]:
        square = (F(L,5)-2)**2/y
        need(lo*lo<square<(lo+1)**2,"integral entry")
    match((F(1,5)-F(4,5)*F(2,14)),F(3,35))

def sphere(t):
    cone_five()
    faults = cone_seven(t)
    smooth(t['smooth'])
    rank_certificate(t)
    faults += reject(rank_certificate,dict(t,spherical=[35,74]))
    faults += reject(rank_certificate,dict(t,spherical=[34,75]))
    print("S^4 LP optima 30 and positive root of x^2+5x-5600; smooth mass 73; cardinalities >=34,74")
    return faults

def K(q,n,j,i):
    return sum((-1)**a*C(i,a)*C(n-i,j-a)*(q-1)**(j-a)
               for a in range(max(0,j-n+i),min(i,j)+1))

def linear_codes():
    # Degree-three ternary separation with both types and every rank.
    rays = [([103,8,1],[-466,-154,-454]),([467,41,5],[-1787,-1391,-1346])]
    def trial(w,p,i):
        return p[i%3]-sum(a*K(3,111,j,i) for j,a in enumerate(w,1))
    for w,p in rays:
        need(min(trial(w,p,i) for i in range(70,112))>=0,"ternary column")
    current = {(1,0,0)}
    gaps = []
    for rank in range(9):
        for vec in sorted(current):
            R = [a*3**(8-rank) for a in vec]
            gaps.append(max(trial(w,p,0)-sum(x*y for x,y in zip(p,R)) for w,p in rays))
        current = {tuple(v[i]+2*v[(i-b)%3] for i in range(3)) for v in current for b in (1,2)}
    match((len(gaps),min(gaps)),(17,13122))
    # Quinary split: residual leaves, then partitions of a fixed deficit.
    def H5(i):
        return sum(x*K(5,8,j,i) for j,x in enumerate((120,70,36,15,4,0,0,1)))
    need(max(H5(i) for i in range(4,9))<=0 and H5(0)<120*5**5,"order five leaf")
    need(1+4*7>5**2,"packing leaf")
    for w,d in ((51,4),(52,3)):
        need(4*w<5*44 and 44-4*w//5==d,"residual")
    def P(x,t):
        return sum(a*K(5,44,i,x)*K(5,15,j,t) for a,i,j in
                   ((75,0,1),(10,0,2),(1,0,3),(10,2,0),(1,2,1),(1,3,0)))
    values = []
    def partitions(left,count,cap,allowed,score):
        if count==0:
            if left==0:
                values.append(score)
            return
        for b in range(ceil(left,count),min(left,cap)+1):
            if b in allowed:
                partitions(left-b,count-1,b,allowed,score+allowed[b])
    for t in range(1,16):
        choices = {b:P(44-b,t) for b in range(t+1) if t-b not in (7,8)}
        partitions(44,5,t,choices,0)
    match(P(0,0)+4*P(44,0)+(5**5-1)*max(values),-315500)
    # The order-nine single-center relaxation does not exclude these counts.
    cells = [(0,0,1),(18,0,8),(16,2,24*9),(15,3,56*6),(18,3,56*3)]
    need(9*2==6*3==18 and 24+56==9**2-1,"pencil sizes")
    for j in range(19):
        for k in range(4):
            u = sum(m*K(9,18,j,x)*K(9,3,k,y) for x,y,m in cells)
            if j+k:
                need(u>=0 and u%(729*8)==0,"product transform")
            else:
                match(u,729)
    # Weight seven packing on 33 points.
    M = 135
    single = 25*(7//2)//4
    pairs = 26*single//5
    defect = M*pairs-10*21*M+30*C(33,2)
    high = 21*M-5*C(33,2)+defect//2
    req = 21-single
    free = lambda r:C(32,2)-15*r
    k = max(i for i in range(34) if req*(M-i)<=6*free(i))
    low = (7*M-(k-1)*33)*(req*(M-k)-5*free(k))
    match((k,high,low),(29,217,273))
    print("ternary rank gap 13122; quinary split -315500; order nine 76 signs; pair counts 273 > 217")

def shadow(data):
    n,r,d,A,even,mixed = data
    match((n,r,d),(58,14,5))
    M = 2**r
    a = [F(A.get(str(i),0),A["0"]) for i in range(n+1)]
    need(min(a)>=0 and sum(a)==M and a[0]==1,"shadow mass")
    T = [[K(4,n,j,i) for i in range(n+1)] for j in range(n+1)]
    for j,row in enumerate(T):
        logical = sum(x*y for x,y in zip(row,a))/M-a[j]
        S = sum((-1)**i*x*a[i] for i,x in enumerate(row))/M
        need(logical>=0 and S>=0 and (j>=d or logical==a[j]==0 or j==0 and logical==0),
             "unsplit constraints")
        if j==0:
            match(S,F(23,68))
    for mixed_case,y,margin in ((False,even,-7920432),(True,mixed,-1607419520)):
        v = [0]*(n+1)
        for k,w in y.items():
            j = int(k[1:])
            if k[0]=='b':
                need(1<=j<d,"logical degree")
                v[j] -= M*w
                for i,x in enumerate(T[j]):
                    v[i] += w*x
            else:
                need(k[0]=='s' and mixed_case and (w>=0 or j==0),"shadow sign")
                for i,x in enumerate(T[j]):
                    v[i] += w*(-1)**i*x
        match(v[0]+(M-1)*max(v[1 if mixed_case else 2::1 if mixed_case else 2]),margin)

def shell(params):
    n,j,L,cap = params
    moments = [K(3,n,k,0)+(L-1)*K(3,n,k,j) for k in range(n+1)]
    match(moments,[4,0,180,672,1890,4284,5124,4752,2259,518])
    r = L%3
    match((3*j-2*n)*L*L,3*j*L)
    match(n*r*(3-r),18)
    need(3*5**2<9**2,"strict higher coefficient estimate")
    generators = [[s]*j+[1]*(n-j) for s in (1,2,3)]
    group = [[0]*n]
    for g in generators:
        group += [[a^b for a,b in zip(x,g)] for x in group]
    def distance(x,y):
        return sum(a!=b for a,b in zip(x,y))
    full = [x for x in group if 0 not in x]
    match(len(full),cap)
    need(len({tuple(x) for x in group})==8 and
         all(distance(x,y)==j for x in full for y in full if x!=y),"attainment")
    need(all(sum(a!=b and a*b!=0 for a,b in zip(x,y))%2==0 for x in group for y in group),
         "commutation")

def graph(params):
    n,M = params
    match(n,56)
    half = n//2
    match(8*M,8*C(n,3)-n*(n-1)**2+n)
    match(M,2*C(half,3))
    match(M-n//8,6545)
    need(min((2*d-n+1)**2 for d in range(n))==1,"degree parity")

def binary_transfer(data,t):
    graph(t['graph'])
    shell(t['shell'])
    shadow(data['shadow'])
    bad_shadow = list(data['shadow'])
    bad_shadow[-1] = dict(bad_shadow[-1],s2=-1)
    print("stabilizer margins -7920432 -1607419520; shell 4 -> 3; triangles 6545 -> 6552")
    return reject(graph,[56,6545])+reject(shell,[9,8,4,4])+reject(shadow,bad_shadow)

def intersection(q,n,d,i,j):
    # At equal coordinates choose h changed symbols, then distribute the
    # d other coordinates between the two centers and third symbols.
    ans = 0
    for h in range(min(n-d,i,j)+1):
        a,b = d-i+h,d-j+h
        c = d-a-b
        if min(a,b,c)>=0:
            ans += C(n-d,h)*(q-1)**h*C(d,a)*C(d-a,b)*(q-2)**c
    return ans

def special(q,n,r,params):
    A,B,D,E,G,J,U,H = params
    need(min(params)>=0 and A>0,"local coefficients")
    m = n+int(q==2)
    s = r+1+int(q==2)
    L = C(m,r)*(q-1)**r
    if q==2:
        match((m,r,U),(28,2,0))
        need(14*B>=A,"binary tail")
        for k in range(1,14):
            for w in range(2,2*k+1):
                p = (m-w)*ceil(m-w-1,3)
                z = min(k,2*k-w+1)
                # Piecewise affine in a, with exceptional charge at 48.
                left = ceil(p,4)
                cases = {left,47,48,49}
                if 4*z>k:
                    root = z*p//(4*z-k)
                    cases.update((root,root+1))
                for a in cases:
                    if a>=left:
                        Y = max(0,k*a-z*(4*a-p))
                        charge = 4 if (k,w,a)==(2,4,48) else 0
                        need(B*k+D*a+E*Y+G*k*(k-1)*(w==2*k)+J*k*a+H*charge>=A,
                             "binary incidence")
    else:
        need(q==4 and r==1 and n in (8,10) and E==H==0,"quaternary domain")
        for w in range(1,n+1):
            for k in range(w,3*w+1):
                a = ceil(3*(n-w),2)
                disjoint = max(0,k*(k-1)-min(2*k,3*(k-w)))
                need(B*k+D*a+G*disjoint+J*k*a-U*k*(k-1)>=A,"symbol incidence")
    def entry(i):
        d = i+(i%2 if q==2 else 0)
        val = J*intersection(q,m,d,r,s)
        if d==0:
            return val+A+B*L+D*C(m,s)*(q-1)**s+84*H
        return (val-U*intersection(q,m,d,r,r)+(U*(L-1)-B)*(d==r)-D*(d==s)
                +E*C(r+s,r)*(d==r+s)+G*C(2*r,r)*(d==2*r))
    return [entry(i) for i in range(n+1)]+[-A]

def cover(row):
    q,n,r = (row[k] for k in ('q','n','R'))
    I = range(n+1)
    v = [C(n,i)*(q-1)**i for i in I]
    def conv(f,g):
        return [sum(a*b*intersection(q,n,d,i,j) for i,a in enumerate(f) if a
                    for j,b in enumerate(g) if b) for d in I]
    def shell_vector(l):
        return [int(i==l) for i in I]
    def mass(f):
        return sum(a*b for a,b in zip(f,v))
    rows = [([0]*(n+1),-1),(shell_vector(0),0),([-a for a in shell_vector(0)],-1),
            ([int(i<=r) for i in I],1)]
    for cut in row['cuts']:
        if cut[0]=='pair':
            _,s,u,b = cut
            need(q==2 and min(s,u,b)>0,"pair cut")
            for k in range(1,15):
                free = 28-2*k
                need(s*k+u*ceil(free*ceil(free-1,3),4)>=b,"free pairs")
            rows.append(([b,s,s,u,u]+[0]*(n-4),b))
        else:
            h,recipe = cut
            f,B = [0]*(n+1),0
            need(h>0,"positive divisor")
            for w,i,l in recipe:
                need(w>0 and 0<=i<len(rows) and 0<=l<=n,"dependency")
                z = conv(rows[i][0],shell_vector(l))
                f = [x+w*y for x,y in zip(f,z)]
                B += w*rows[i][1]*v[l]
            rows.append(([ceil(x,h) for x in f],ceil(B,h)))
    vectors,weights = [],[]
    for w,i,j,l in row['dual']:
        if (i,j,l)==(-4,-4,0):
            result = special(q,n,r,row['rows']['-4'])
        elif i==j==-1 and 1<=l<=n:
            result = [K(q,n,l,k) for k in I]+[0]
        else:
            need(0<=i<=j<len(rows) and 0<=l<=n,"slack product")
            (f,B),(g,D) = rows[i],rows[j]
            result = conv(conv(f,g),shell_vector(l))
            result[0] -= v[l]*(B*mass(g)+D*mass(f))
            result.append(v[l]*B*D)
        weights.append(F(w))
        vectors.append(result)
    T = F(row['t'])
    def cancel(ws):
        need(min(ws)>0,"weight sign")
        match([sum(x*y for x,y in zip(col,ws)) for col in zip(*vectors)],[T]+[0]*n+[-1])
    cancel(weights)
    match(ceil(q**n*T.denominator,T.numerator),row['bound'])
    return sum(reject(cancel,weights[:i]+[w+1]+weights[i+1:]) for i,w in enumerate(weights))

def orbits():
    def trace(l,g):
        half = (-1)**l
        third = (1,0,-1)[l%3]
        fourth = (1,1,-1,-1)[l%4]
        fifth = (2,1,0,-1,-2)[l%5]
        x = 2*l+1+{12:3*half+8*third,24:9*half+8*third+6*fourth,
                   60:15*half+20*third+12*fifth}[g]
        need(x%g==0 and x>=0,"trace")
        return x//g
    for group,halfturn in ((12,3),(24,9),(60,15)):
        for h in (1,2):
            def surplus(t):
                return h*group*sum(trace(j,group) for j in range(h,t+1,h))-t*(t+1)
            for t in range(30,90):
                need(surplus(t)>=0,"initial period")
                step = 60 if h==1 else 120*(1-t%2)+60*halfturn
                match(surplus(t+60)-surplus(t),step)
    tests = 0
    # Count by positive azimuthal order first, independent of the source's loop.
    for t in range(49,181):
        floors = []
        for g in (12,24,60):
            for h in (1,2):
                e = sum(trace(l,g) for l in range(h,t+1,h))
                floors.append(g*h*ceil(e,2))
        height = t//4+1
        need(2*(t+1)*height>=t*(t+1)//2,"large order")
        for m in range(1,t+1):
            c = 3 if m==1 else 1
            z = t//2
            allm = even = hor = diag = 0
            for j in range(1,t//m+1):
                a = j*m
                width = t-a+1
                allm += width
                hor += (width+1)//2
                diag += (width+1-j%2)//2
                even += (width+1-a%2)//2
            a,r = divmod(t,m)
            match(m*(t+2*allm)-t*(t+1),m*a+r*(m-r-1))
            s0 = t//2
            d0 = m*(s0+2*even+1)-(2*s0+1)*(s0+1)
            if m%2:
                b0 = s0%m
                form = ((b0+1)*(m-2*b0-1) if 2*b0<m else (2*b0+1-m)*(m-b0-1))
            else:
                p = m//2
                a0,b0 = divmod(s0,p)
                form = p*a0+2*p-b0-1+2*b0*(p-b0-1)
            need(d0==form>=0,"inversion identity")
            match(diag if m%2 else hor,even)
            need(2*(hor if m%2 else diag)-allm>=-1,"dihedral parity")
            for order,e in [(m,t+2*allm+c),(2*m,z+2*even+c)]+(
                 [(2*m,z+allm),(4*m,z+hor),(4*m,z+diag)] if m>1 else []):
                floors.append(order*max(height,ceil(e,2)))
        need(min(floors)>=t*(t+1)//2,"regular floor")
        tests += len(floors)
    match(tests,75966)
    match(sum(trace(l,60) for l in range(1,121)),244)
    modes = sum(trace(l,24)*(1+2*(l//12)) for l in range(1,24))
    match((modes,11760-48*12*ceil(modes+1,3)),(59,240))
    print("regular orbit screens",tests,"octahedral modes",modes)

def fourier(p):
    match((p['d'],p['degree']),(8,23))
    t = F(p['s0'])
    need(t>0 and (t/8)**4/24==F(p['density']['exact']),"packing density")
    # Three-term Laguerre recurrence, with parameter 3.
    L = [[F(1)],[F(4),F(-1)]]
    for k in range(1,23):
        v = mul([2*k+4,-1],L[k])
        for i,x in enumerate(L[k-1]):
            v[i] -= (k+3)*x
        L.append([x/(k+1) for x in v])
    match(len(p['c']),24)
    for sign,key in ((1,'P'),(-1,'Q')):
        poly = [F()]*24
        for k,c in enumerate(p['c']):
            for j,x in enumerate(L[k]):
                poly[j] += F(c)*sign**k*x
        match(poly,list(map(F,p[key])))
        match(poly[0],1)
    return t

def square_ray(block,shift,target):
    match(sorted(block),['plain','shifted'])
    v = [F()]*24
    for group,factor in [('plain',[1]),('shifted',[-shift,1])]:
        for term in block[group]:
            w = F(term['w'])
            h = list(map(F,term['p']))
            need(w>0 and 0<len(h)<=12,"square summand")
            for j,x in enumerate(mul(mul(h,h),factor)):
                v[j] += w*x
    match(v,target)

def gaussian():
    p = parse((ROOT/'gaussian.json').read_bytes())
    t = fourier(p)
    count = reject(fourier,dict(p,s0='1'))
    for key,lhs,shift,sign in [('Q_sos','Q',0,1),('minus_P_sos','P',t,-1)]:
        target = [F(v)*sign for v in p[lhs]]
        block = p[key]
        square_ray(block,shift,target)
        count += reject(square_ray,block,shift+1,target)
        for terms in block.values():
            for term in terms:
                old = term['w']
                term['w'] = str(F(old)+1)
                count += reject(square_ray,block,shift,target)
                term['w'] = old
    print("dimension 8 degree 23 Fourier signs and both ray identities")
    return count

PINS = {
    'witnesses.json':'76ac3645fdee51064f09ee99ed760842039e8052c9f928a932ae02a88aa8fba9',
    'coefficients.json':'5c2a5830694555e73dfb1cf3a46b12a614d9f8eda237788e274207f6b7821622',
    'gaussian.json':'727b5425bd34e95764cd858e0b82f164b625074dbd54f7ec67a75f3efba5986e'
}

def pin(raw,digest):
    need(hashlib.sha256(raw).hexdigest()==digest,"integrity")

def wire_tests(path):
    raw = (ROOT/path).read_bytes()
    pin(raw,PINS[path])
    parse(raw)
    # Exercise every scalar token, including field names. Digest rejections
    # are reported separately from the mathematical tests.
    text = raw.decode('ascii')
    decoder = json.JSONDecoder(parse_constant=bad,parse_float=bad)
    pos = edits = 0
    while pos<len(text):
        if text[pos] in ' \n\t\r,:[]{}':
            pos += 1
            continue
        value,end = decoder.raw_decode(text,pos)
        if type(value) is int:
            replacement = str(value+1)
        elif value is None:
            replacement = '0'
        else:
            replacement = json.dumps(value+'!')
        edits += reject(pin,raw[:pos]+replacement.encode()+raw[end:],PINS[path])
        pos = end
    return edits

def main():
    data = parse((ROOT/'witnesses.json').read_bytes())
    t = data['targets']
    wire = sum(wire_tests(path) for path in PINS)
    faults = sum(reject(parse,s) for s in (b'{"x":2,"x":1}',b'[false]',b'[NaN]',b'[1.1]',b'[Infinity]'))
    faults += subspaces(data,t)
    faults += landau(data,t)
    orbits()
    faults += sphere(t)
    faults += gaussian()
    linear_codes()
    faults += binary_transfer(data,t)
    match([row['bound'] for row in data['cover']],[380750,2737,35031])
    faults += sum(cover(row) for row in data['cover'])
    print("exact covering floors 380750 2737 35031")
    print("rejections: proof, comparison and parsing",faults,"wire",wire)
    print("exact audit passed")

if __name__=='__main__':
    main()
