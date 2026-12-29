from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations
from math import isqrt, lcm

T = 10**12
OLD = {
    22: [83333321211, 83333330851, 83333333330, 83333333333, 83333333334],
    23: [90831494318, 90895083541, 90905600462, 90908501782, 90908933437,
         90909075073, 90909084227, 90909090908, 90909090909] + [90909090910]*7
}
IDS = {
    22: [0,3,1,6,9,19,11,20,13,65,14,33,15,61,16,37,30,56,31,60],
    23: [0,1,24,29,25,60,26,73,32,69,34,80,36,88,38,47,54,64,56,95,58,79]
}

def need(ok):
    if not ok:
        raise ValueError("certificate rejected")

def blocks():
    out = []
    for ix in combinations(range(22), 6):
        b = sum(1 << k for k in ix)
        w = 2*b + 1
        while w.bit_length() >= 12:
            w ^= 0b101011100011 << (w.bit_length()-12)
        if not w:
            out.append(b)
    need(len(out) == 77)
    return sorted(out)

def base(d, B):
    U = [tuple(11*((b >> k) & 1)-3 for k in range(22)) for b in B]
    if d == 22:
        return [(0,) + v for v in U]
    V = [(11,) + (0,)*22]
    V += [(-4,) + tuple(1-22*(i == k) for k in range(22)) for i in range(22)]
    return V + [(1,) + v for v in U]

def nums(s):
    return list(map(F, s.split()))

def recipe(m):
    if m == 76:
        h = nums("3.42 4/3 .38 .16 .047 .02 .00585 .00238 .0005")
        w = [121,130,135,135,135,130,113]
        b = [-w[i]*h[i]**2/24000 for i in range(7)]
        return h, b + nums("1e-9 9.7e-9"), F("2.1e-9"), [1]
    if m == 87:
        return nums(".33 .72 .03455 .09165"), nums("-.01452 -.0725 .001114 .000445"), F(".000199"), [0]
    if m == 88:
        return nums(".33 .33 .0416 .0416"), nums("-.01572 -.01572 .00041 .00041"), F(".000094"), [0,1]
    if m == 102:
        s = nums(".32 .044 .0061 .00085 .000118 .0000134")
        h = [v for v in s for _ in range(2)][:-1]
        w = [150]*2 + [154]*6 + [142,0,-600]
        return h, [-w[i]*v*v/1000 for i,v in enumerate(h)], s[-1]**2/10, [0,1]
    if m < 80:
        s = nums({75: "4/3 .16 .02 .00225", 77: "3.42 .38 .047 .00585 .000655",
                  79: "4/3 .16 .02 .0025 .00028125"}[m])
        poles = [] if m == 77 else [0,1]
        w = [130 if poles else 121] + [135]*(len(s)-3) + [127,-184]
        den, k = 24000, 49
    else:
        poles = [0,1] if m % 4 == 0 else []
        t = (m-78-len(poles))//4
        s = nums(".32 .044 .0061 .00085" if poles else ".71 .093 .013 .00182")[:t-1]
        s.append(s[-1]*F(".126"))
        w = [150 if poles else 143] + [154]*(t-3)
        w += [144 if poles else 146, -235]
        den, k = 1000, 54
    return ([v for v in s for _ in range(2)],
            [-v*v*j/den for v,j in zip(s,w,strict=True) for _ in range(2)],
            k*s[-1]**2/den, poles)

def dot(x, y):
    return sum(i*j for i,j in zip(x,y,strict=True))

def add(x, y, k=1):
    return tuple(a+k*b for a,b in zip(x,y,strict=True))

def clear(x):
    f = lcm(*(v.denominator for v in x))
    return tuple(int(v*f) for v in x)

def build(d, n, B):
    V, ids = base(d,B), IDS[d]
    p = [add(V[i],V[j]) for i,j in zip(ids[::2],ids[1::2],strict=True)]
    z = tuple(map(sum,zip(*p)))
    if d == 22:
        low = [v for v in V if dot(v,z) == -1540]
        need(len(low) == 6)
        for v in low:
            z = add(z,v,-1)
    m = n+1 if n == 78 or (d == 23 and n > 87 and n%2) else n
    h,b,a,poles = recipe(m)
    out = [clear(add(v,z,a)+(0,)) for i,v in enumerate(V) if i not in ids]
    for j,r in enumerate(h):
        q = p[j+2] if j+2 < len(h) else z
        for i in ids[2*j:2*j+2]:
            out.append(clear(add(V[i],q,b[j])+((-1)**j*r,)))
    for j in poles:
        k,t = (-2,33) if d == 22 else ((-9,25) if m in (87,88) else (-7,20))
        out.append(tuple(k*i for i in p[j]) + (t*(-1)**j,))
    need(len(out) == m)
    e = 86*a*a-4*a/3 if d == 22 else 54*a*a-6*a/11
    return out[:n], (F(1,34-d)+e)/(1+e)

def inner(d, x, y):
    v = dot(x[1:-1],y[1:-1])
    t = x[-1]*y[-1]
    return v+22*t if d == 22 else 22*x[0]*y[0]+5*v+2662*t

def check(d, n, X, c):
    need(d in (22,23) and len(X) == n and type(c) is F and 0 < c < 1)
    norm = []
    for x in X:
        need(len(x) == 24 and all(type(i) is int for i in x))
        need(sum(x[1:-1]) == 0 and (d == 23 or x[0] == 0))
        norm.append(inner(d,x,x))
        need(norm[-1] > 0)
    tight = 0
    for i,j in combinations(range(n),2):
        v = inner(d,X[i],X[j])
        if v > 0:
            L = (v*c.denominator)**2
            R = c.numerator**2*norm[i]*norm[j]
            need(L <= R)
            tight += L == R
    need(tight == (1005 if d == 22 else 1650))

def rational(d, x):
    q = 10**24
    if d == 22:
        y = [q*(i+x[-1]) for i in x[1:-1]]
    else:
        y = [x[0]*isqrt(22*q*q)]
        y += [i*isqrt(5*q*q)+11*q*x[-1] for i in x[1:-1]]
    r = isqrt(dot(y,y))+abs(y[0])
    w = y[1:]
    b = dot(w,w)
    sign = 1 if y[0] >= 0 else -1
    return (sign*(r*r-b),) + tuple(2*r*i for i in w), r*r+b

def qmax(d, n, points):
    need(len(points) == n)
    for v,r in points:
        need(len(v) == d and type(r) is int and r > 0)
        need(all(type(i) is int for i in v) and dot(v,v) == r*r)
    return max(F(dot(x,y),r*s) for (x,r),(y,s) in combinations(points,2))

def ceiling(c):
    return -((-T*c.numerator)//c.denominator)

def must_fail(f, *args):
    try:
        f(*args)
    except ValueError:
        return
    raise RuntimeError("accepted corruption")

def main():
    B = blocks()
    digest = sha256()
    count = 0
    for d,start in [(22,75),(23,87)]:
        for n,old in enumerate(OLD[d],start):
            X,c = build(d,n,B)
            check(d,n,X,c)
            Y = [rational(d,x) for x in X]
            v = qmax(d,n,Y)
            need(abs(v-c) < F(1,10**20))
            need(ceiling(v) == ceiling(c) < old)
            digest.update((str((d,n,old,X,Y))+"\n").encode("ascii"))
            print(d,n,old,ceiling(c))
            count += n*(n-1)//2
    need(count == 85491)
    print("pairs per version",count)
    need(digest.hexdigest() == "2287a5b1b6a64fca4c3c33e0b7e88b0a8a95d8b133f9f19c84a290fe349ddb5b")
    print("data",digest.hexdigest())
    for bad in [X[:-1], [X[1]]+X[1:], [(0,)*24]+X[1:],
                [X[0][1:]]+X[1:], [X[0][:1]+(1,)*22+(0,)]+X[1:],
                X[:-1]+[X[-1][:-1]+(-X[-1][-1],)]]:
        must_fail(check,d,n,bad,c)
    for bad in [-c,c-F(1,T),c+F(1,T)]:
        must_fail(check,d,n,X,bad)
    must_fail(qmax,d,n,[(Y[0][0],Y[0][1]+1)]+Y[1:])
    print("PASS 21 cases, 10 corruptions rejected")

if __name__ == "__main__":
    main()
