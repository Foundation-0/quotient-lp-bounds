"""Classical adjacent-weight square duals at rational caps. No numerical roots."""
from fractions import Fraction as F
from math import gcd,lcm
import json,csv
from functools import cache
from pathlib import Path

@cache
def product(d,i,j):
    # Product t^i P_j in normalized Gegenbauers, evaluated backwards at P_0.
    if not i: return F(int(j==0))
    if i<j or (i-j)%2: return F(0)
    return ((j+d-2)*product(d,i-1,j+1)+(j*product(d,i-1,j-1) if j else 0))/(2*j+d-2)

def primitive(p):
    m=lcm(*(v.denominator for v in p))
    a=[int(v*m) for v in p]
    g=gcd(*a)
    return [v//g for v in a]

def null(rows):
    # Pin the leading term of q to 1.
    n=len(rows)
    for i in range(n):
        k=next((k for k in range(i,n) if rows[k][i]),None)
        if k is None: return None
        rows[k],rows[i]=rows[i],rows[k]
        x=rows[i][i]
        rows[i]=[y/x for y in rows[i]]
        for k in range(n):
            if k!=i:rows[k]=[a-rows[k][i]*b for a,b in zip(rows[k],rows[i])]
    return primitive([-r[-1] for r in rows]+[1])

def square(d,c,r,e):
    def weighted(i):
        return product(d,i+1,0)-c*product(d,i,0)
    w=[weighted(i)-weighted(i+1+e) for i in range(2*r)]
    q=null([w[i:i+r+1] for i in range(r)])
    if not q: return None
    coeff=[F(0)]*(2*r+1)
    for i,a in enumerate(q):
        for j,b in enumerate(q):
            coeff[i+j]+=a*b
    for t in [-c]+[1]*e:
        coeff=[t*a+b for a,b in zip(coeff+[0],[0]+coeff)]
    a=primitive([sum(b*product(d,i,k) for i,b in enumerate(coeff))/product(d,k,k)
                 for k in range(len(coeff))])
    # <P_k,P_k> is <t^k,P_k> times the leading coefficient of P_k.
    leading=F(1)
    corrected=[]
    for k,x in enumerate(a):
        if k>1:leading*=F(2*k+d-4,k+d-3)
        corrected.append(x/leading)
    a=primitive(corrected)
    if a[0]<=0 or min(a)<0: return None
    return dict(d=d,c=str(c),q=q,e=e,gegenbauer=a,bound=sum(a)//a[0])

def solve(d,c):
    best=None
    for deg in range(1,35):
        r,e=divmod(deg-1,2)
        p=square(d,c,r,e)
        if p:
            if best is None or p['bound']<best['bound']: best=p
            if deg>len(best['gegenbauer']):break
    if not best: raise ValueError((d,c))
    return best

def main():
    folder=Path('certificates')
    with (folder/'targets.csv').open() as f:
        targets={(int(r['d']),F(r['c'])) for r in csv.DictReader(f)}
    targets.update((d,c) for d in range(5,49) for c in [F(0),F(1,2)])
    targets.update([(6,F(1,4)),(48,F(1,12))])
    target=[solve(d,c) for d,c in sorted(targets)]
    (folder/'squares.json').write_text(json.dumps(target,indent=2)+'\n')
    print(len(target),'square certificates')
if __name__=='__main__':main()
