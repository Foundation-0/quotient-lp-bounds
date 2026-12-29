from itertools import product
from math import comb

# n,k,d, (a,b,c,e,p,q), optional ordinary LP support and ratios
rows = [
 (193,8,125,(13956,1746,60,1,5670,0),(139,31831,3750,6950)),
 (233,8,152,(25134,2910,87,1,9234,0),(169,76895,5130,12844)),
 (242,8,158,(27594,3210,93,1,10260,0),(176,532180,88559,31284)),
 (242,9,156,(7416,1446,48,1,0,0),None),
 (192,8,124,(94920,12516,444,7,45792,5616),(138,418807,146506,19964)),
 (232,8,151,(29640,2988,87,1,10152,8208),(167,1090677,53907,252170)),
 (241,8,157,(31170,3042,87,1,10152,8208),(174,1791475,329700,154802)),
 (241,9,155,(9480,1440,42,1,5670,0),(169,540124,39525,293384))
]

def need(test, reason):
    if not test:
        raise ValueError(reason)

def K(n,j,x):
    return sum((-1)**i * 2**(j-i) * comb(x,i) * comb(n-x,j-i)
               for i in range(max(0,j-n+x), min(x,j)+1))

def dot(u,v):
    need(len(u)==len(v), "shape")
    return sum(i*j for i,j in zip(u,v))

def caps(n,k,d,done):
    M,r = 3**k,d%3
    if r==0:
        return M,M
    F = range(3)
    if (n+1,k,d+1) not in done:
        for s,a in product(F,repeat=2):
            need(sum((s+r*i*i+a*i)%3==r for i in F)<=2, "line")
        return 2*M//3,M
    for alpha in F:
        u = (r-2*r*alpha**2)%3
        need(u!=0, "norm")
        for s,a,b,c in product(F,repeat=4):
            z = [(s+r*(i*i+j*j+h*h)+2*alpha*h*(i-j)+a*i+b*j+c*h)%3
                 for i,j,h in product(F,repeat=3)]
            need(z.count(r)<=12 and z.count(0)>=6, "coset")
    return 4*M//9,7*M//9

def verify(n,k,d,y,done):
    need(len(y)==6 and all(type(v) is int and v>=0 for v in y), "sign")
    M = 3**k
    B,D = caps(n,k,d,done)
    def moments(x):
        t = 2*n-3*x
        h = t*(t-1)-2*n
        z = (t,h,(t-2)*h-4*(n-1)*t)
        need(z==(K(n,1,x),2*K(n,2,x),6*K(n,3,x)), "basis")
        return z
    rhs = dot(y,(1-M,*moments(0),B,D))
    need(rhs<0, "rhs")
    for x in range(d,n+1):
        t,h,j = moments(x)
        col = (-1,-t,-h,-j,int(x%3==d%3),int(x%3!=0))
        need(dot(y,col)>=0, "column")
    return rhs

def ordinary(n,k,d,data):
    w,u,v,z = data
    g = u+v+z
    need(d<w<n and min(u,v,z)>0, "support")
    for j in range(n+1):
        val = g*K(n,j,0)+(3**k-1)*dot((u,v,z),
              (K(n,j,d),K(n,j,w),K(n,j,w+1)))
        need(val>=0 and (j!=0 or val==g*3**k), "primal")

def reject(args,why):
    try:
        verify(*args)
    except ValueError as ex:
        need(str(ex)==why, "wrong failure")
        return
    raise RuntimeError("accepted corruption")

done = set()
for n,k,d,y,data in rows:
    rhs = verify(n,k,d,y,done)
    if data is not None:
        ordinary(n,k,d,data)
    a,b,c,e,p,q = y
    reject((n,k,d,(-1,b,c,e,p,q),done),"sign")
    reject((n,k,d,(0,b,c,e,p,q),done),"rhs")
    reject((n,k,d,(a+1,b,c,e,p,q),done),"column")
    print(n,k,d,n-d+1,rhs)
    done.add((n,k,d))
reject((192,8,124,rows[4][3],set()),"rhs")
print("8 duals, 7 ordinary LP witnesses, 25 rejections")
