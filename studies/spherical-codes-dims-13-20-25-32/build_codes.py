"""Offline builder. Input decimals are exact directions. No optimizer required."""
import csv
from fractions import Fraction
from hashlib import sha256
from itertools import combinations
import json
from math import gcd, isqrt, lcm, ceil, sumprod
from pathlib import Path
import re
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED

ROOT=Path(__file__).resolve().parent
T=10**12

def read_rows(path, d, n):
    raw=[]
    for fields in csv.reader(path.read_text().splitlines()):
        row=list(map(Fraction,fields))
        if len(row)!=d or not any(row):
            raise ValueError(path)
        unit=lcm(*(x.denominator for x in row))
        raw.append([int(unit*x) for x in row])
    if len(raw)!=n:
        raise ValueError(path)
    return raw

def project(y, grid):
    pole=max(range(len(y)),key=lambda k:abs(y[k]))
    length=isqrt(sumprod(y,y)*grid**2)
    denominator=length+grid*abs(y[pole])
    p=[round(Fraction(x*grid**2,denominator)) for x in y]
    p[pole]=0
    q=sumprod(p,p)
    v=[2*x*grid for x in p]
    v[pole]=(1 if y[pole]>0 else -1)*(grid**2-q)
    nums=[grid**2+q,*v]
    common=gcd(*nums)
    return [x//common for x in nums]

def maximum(rows):
    best,base,count=0,1,0
    v=[r[1:] for r in rows]
    for i,j in combinations(range(len(v)),2):
        z=sumprod(v[i],v[j])
        if z<=0:
            continue
        den=rows[i][0]*rows[j][0]
        diff=z*base-best*den
        if diff>0:
            best,base,pair,count=z,den,[i+1,j+1],1
        elif diff==0:
            count+=1
    if not best:
        raise ValueError('nonpositive maximum')
    return Fraction(best,base),pair,count

def old_witness(path,d,n,bound):
    v=read_rows(path,d,n)
    norms=[sumprod(x,x) for x in v]
    for i,j in combinations(range(n),2):
        z=sumprod(v[i],v[j])
        if z>0 and (z*bound.denominator)**2>bound.numerator**2*norms[i]*norms[j]:
            return f'{i+1}-{j+1}'
    raise ValueError(('could not corroborate against original directions',path))

def decimal(t,places=12):
    return f'{t//10**places}.{t%10**places:0{places}d}'

def inputs():
    sources={p.name:p for p in (ROOT/'search/out').glob('*.csv')}
    sources.update({p.name:p for p in (ROOT/'search/from179').glob('*.csv')})
    for path in sources.values():
        d,n=map(int,path.stem.split('-'))
        yield d,n,'refinement',path
    for folder in ('designs','higher'):
        for path in (ROOT/folder/'wins').glob('*.csv'):
            d,n=map(int,re.fullmatch(r'd(\d+)_n(\d+)',path.stem).groups())
            yield d,n,'algebraic',path

def build():
    with (ROOT/'prior_art/benchmarks.csv').open() as f:
        table={(int(r['d']),int(r['N'])):r for r in csv.DictReader(f)}
    records={}
    for d,n,method,path in sorted(inputs()):
        prior=table[d,n]
        m=int(prior['source_N'])
        old=Fraction(prior['token'])*T
        if old.denominator!=1 or (d,n) in records:
            raise ValueError((d,n))
        grid=10**(30 if method=='algebraic' else 18)
        rows=[project(y,grid) for y in read_rows(path,d,n)]
        bound,pair,mult=maximum(rows)
        ticks=old.numerator-ceil(T*bound)
        if ticks<1:
            raise ValueError(('no full tick',path,bound))
        directions=path.relative_to(ROOT).as_posix()
        seed_url=seed_hash=witness=seed_n=credit=''
        if method=='refinement':
            seed_n=179 if path.parent.name=='from179' else m
            src=ROOT/f'prior_art/seeds/{d}-{seed_n}.csv'
            seed_url=f'https://spherical-codes.org/coordinates/{d}/{seed_n}'
            seed_hash=sha256(src.read_bytes()).hexdigest()
            credit=table[d,seed_n]['reference']
            witness=old_witness(ROOT/f'prior_art/seeds/{d}-{m}.csv',d,m,bound)
            note='same size' if seed_n==n else 'deletion and reoptimization'
        else:
            note={
                19:'RM(1,4) and quadratic coset. Ericson and Zinoviev (18,96), Cohn (19,102).',
                26:'Butson matrix. Garman (25,72), informed by Cohn (26,72) and Jay (26,74).',
                27:'Affine plane. Informed by Cohn (25,55), Cohn (26,57), Crawford (27,58).'
            }[d]
        name=f'codes/d{d}-n{n:04d}.json'
        cert=dict(d=d,N=n,method=method,source_N=m,cohn=prior['token'],
                  maximum=[bound.numerator,bound.denominator],pair=pair,multiplicity=mult,
                  vectors=rows)
        (ROOT/name).write_text(json.dumps(cert,separators=(',',':'))+'\n')
        records[d,n]=dict(d=d,N=n,method=method,source_N=m,
            prior='explicit' if n==m else 'inherited',cohn=decimal(int(old)),
            new_ceiling=decimal(ceil(T*bound)),ticks=ticks,
            lower_24=decimal(int(bound*10**24),24),upper_24=decimal(ceil(bound*10**24),24),
            max_num=bound.numerator,max_den=bound.denominator,pair='-'.join(map(str,pair)),
            multiplicity=mult,pairs=n*(n-1)//2,old_pair=witness,
            cohn_credit=prior['reference'],seed_N=seed_n,seed_credit=credit,
            seed_url=seed_url,seed_sha256=seed_hash,construction=note,
            directions=directions,certificate=name)
        print(d,n,method,ticks,flush=True)
    seen={}
    with ZipFile(ROOT/'review_integer_directions.zip','w') as archive:
        for (d,n),r in sorted(records.items(),reverse=True):
            t=r['new_ceiling']
            parent=seen.get(d)
            redundant=parent and parent[0]<=t
            r['covered_by_N']=parent[1] if redundant else ''
            if not redundant:
                seen[d]=(t,n)
                v=json.loads((ROOT/r['certificate']).read_text())['vectors']
                raw=''.join(','.join(map(str,row[1:]))+'\n' for row in v)
                archive.writestr(ZipInfo(f'{d}-{n}.csv'),raw,compress_type=ZIP_DEFLATED)
    with (ROOT/'comparisons.csv').open('w') as f:
        w=csv.DictWriter(f,fieldnames=next(iter(records.values())).keys(),lineterminator='\n')
        w.writeheader()
        w.writerows(records.values())
    files=sorted((ROOT/'codes').glob('*.json'))
    if len(files)!=len(records):
        raise ValueError('unexpected certificate files')
    (ROOT/'codes/SHA256SUMS').write_text(''.join(
        f'{sha256(p.read_bytes()).hexdigest()}  {p.name}\n' for p in files))

if __name__=='__main__':
    build()
