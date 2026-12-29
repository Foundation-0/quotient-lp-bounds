"""Build offline certificates from a frozen selection of directions. No optimizer required."""
import csv
from fractions import Fraction as Q
import json
from math import ceil, gcd, isqrt, sumprod
from pathlib import Path
from search.geometry import readrows, controls, cgs

T=10**12
PRIOR=Path('prior_art')
def snap(x):
    # Stereographic rounding as in the earlier search stages.
    g=10**18
    i=max(range(len(x)),key=lambda j:abs(x[j]))
    q=isqrt(sumprod(x,x)*g*g)+g*abs(x[i])
    a=[round(Q(j*g*g,q)) for j in x]
    a[i]=0
    s=sumprod(a,a)
    u=[2*g*j for j in a]
    u[i]=(g*g-s)*(1 if x[i]>0 else -1)
    v=[g*g+s]+u
    k=gcd(*v)
    return [j//k for j in v]

def maxima(rows,d,base):
    metric=[3]*5+[1] if d==6 and base==16 else [1]*d
    x=[v[1:] for v in rows]
    best,den=0,1
    energy=0
    for i,r in enumerate(x):
        w=[u*v for u,v in zip(r,metric)]
        a=rows[i][0]*base
        for j in range(i):
            b=a*rows[j][0]
            z=sumprod(w,x[j])
            energy+=(T*b-1)//(2*(b-z))+1
            if z>0 and z*den>best*b:
                best,den,pair=z,b,[j+1,i+1]
    return Q(best,den),pair,energy

def tables():
    for f in sorted(PRIOR.glob('*plain.txt')):
        rows={}
        for s in f.read_text().splitlines():
            d,n,t,*_=s.split(',')
            d,n=int(d),int(n)
            if d<=32:
                rows.setdefault(d,[]).append((int(Q(t)*T),n))
        yield rows

def incumbent(pins,d,n):
    # Direct sum with +/- coordinate axes in the remaining dimensions.
    return min((t,k,m) for p in pins for k in ([d] if d<=12 else range(3,33))
               for t,m in p[k] if m+2*(d-k)>=n)

def worse_pair(d,n,b):
    y=readrows(PRIOR/'seeds'/f'{d}-{n}.csv')
    sq=[sumprod(r,r) for r in y]
    for j,r in enumerate(y):
        for i in range(j):
            z=sumprod(r,y[i])
            if z>0 and (z*b.denominator)**2>sq[i]*sq[j]*b.numerator**2:
                return [i+1,j+1]
    return None

def cases():
    for d,v in controls():
        yield 'control',d,len(v),[[1]+a for a in v],{5:8,6:16,7:12,8:8}[d]
    d,v=list(cgs())[-1]
    yield 'tetrahedra',d,len(v),[[1]+a for a in v],48
    for folder,kind in [('out','refined'),('high','extended'),('projected','projected')]:
        for p in sorted(Path('search',folder).glob('*.csv')):
            d,n=map(int,p.stem.split('-'))
            yield kind,d,n,[snap(y) for y in readrows(p)],1

def build():
    pins=list(tables())
    rows=[]
    with (PRIOR/'literature/history.csv').open() as f:
        archive={(int(r['d']),int(r['n'])):Q(r['cosine']) for r in csv.DictReader(f)}
    for kind,d,n,v,base in cases():
        name=f'codes/d{d:02d}-n{n:04d}.json'
        old,k,m=incumbent(pins,d,n)
        b,pair,e=maxima(v,d,base)
        tick=ceil(b*T)
        oldpair=[]
        if kind!='control' and tick>=old:
            print('skip',d,n,'lost or superseded',flush=True)
            continue
        if kind=='refined':
            oldpair=worse_pair(d,m,b)
            if b>=archive[d,n] or oldpair is None or (m!=n and (d,n,m)!=(11,325,326)):
                print('skip',d,n,'changed source or no strict pair',flush=True)
                continue
        rec=dict(d=d,N=n,kind=kind,R=base,maximum=str(b),pair=pair,energy_ticks=e,
                 baseline=[k,m,old],seed_pair=oldpair,vectors=v)
        Path(name).write_text(json.dumps(rec,separators=(',',':'))+'\n')
        rows.append([d,n,kind,k,m,old,tick,old-tick,str(b),*pair,e,name])
        print(d,n,kind,old-tick,flush=True)
    with open('comparisons.csv','w') as f:
        w=csv.writer(f,lineterminator='\n')
        w.writerow('d,N,kind,baseline_d,baseline_N,old_ticks,new_ticks,drop,maximum,i,j,energy_ticks,file'.split(','))
        w.writerows(sorted(rows))
    with open('certificates/targets.csv','w') as f:
        w=csv.writer(f,lineterminator='\n')
        w.writerow(['d','c'])
        extra={(d,Q(1,k)) for d in range(5,49) for k in (3,5)}
        extra.update((d,Q(t,T)) for d,n,kind,k,m,old,t,*_ in rows if kind!='control')
        extra.add((48,Q(1,12)))
        for rec in json.loads(Path('lifts/binary.json').read_text()):
            d=rec['d']
            extra.add((d,Q(d-2*rec['distance'],d)))
        w.writerows(sorted(extra))

if __name__=='__main__':
    build()
