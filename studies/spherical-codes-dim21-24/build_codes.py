"""Build certificates with exact arithmetic. Run python -B build_codes.py.
The optional CPU searches supply decimal or integer directions only.
"""
import csv
import hashlib
import json
from fractions import Fraction as F
from math import gcd, isqrt, lcm
from operator import mul
from pathlib import Path
import families as fam

ROOT = Path(__file__).resolve().parent
ART = ROOT / 'prior_art'
OUT = ROOT / 'codes'
UNIT = 10**12


def fixed(a, digits):
    return f'{a//10**digits}.{a%10**digits:0{digits}d}'


def rationalize(raw, grid=10**18):
    """Exact inverse stereographic chart using a long integer norm."""
    x = list(map(F, raw))
    common = lcm(*(v.denominator for v in x))
    y = [int(common*v) for v in x]
    pivot = max(range(len(y)), key=lambda j: abs(y[j]))
    length = isqrt(sum(v*v for v in y)*grid**2)
    base = length+abs(y[pivot])*grid
    u = [round(F(v*grid**2, base)) for v in y]
    u[pivot] = 0
    w = sum(v*v for v in u)
    row = [2*grid*v for v in u]
    row[pivot] = (grid**2-w)*(1 if y[pivot] >= 0 else -1)
    g = gcd(*row)
    return [v//g for v in row]


def bench():
    direct = {}
    for line in (ART/'cohn.txt').read_text().splitlines():
        d, n, t, *poly = line.split(',')
        if 21 <= int(d) <= 24:
            direct[int(d),int(n)] = (t, ','.join(poly))
    result = {}
    with (ART/'benchmarks.csv').open('w',newline='') as f:
        out = csv.writer(f,lineterminator='\n')
        out.writerow(['dimension','size','source_size','cosine_12','source_token','source_polynomial'])
        for d in range(21,25):
            for n in list(range(2*d+1,1025)) + [k for i,k in direct if i==d and k>1024]:
                m = min(j for i,j in direct if i==d and j>=n)
                token, poly = direct[d,m]
                t = fixed(int(F(token)*UNIT),12)
                result[d,n] = (m,t)
                out.writerow([d,n,m,t,token,poly])
    return result


def examples():
    w, h = fam.witt(), fam.higman_sims()
    yield 'witt', w
    yield 'witt-delete-pole', fam.polar((w[0][1:],w[1]),1)
    yield 'witt-pole', fam.polar(w,1)
    yield 'witt-poles', fam.polar(w)
    yield 'witt-split', fam.witt80()
    yield 'hs', h
    yield 'hs-pole', fam.polar(h,1)
    yield 'hs-poles', fam.polar(h)
    yield 'hs-split', fam.hs103()
    yield 'hs-simplex', fam.hs106()
    yield 'lines', fam.lines276()
    yield 'signed-lines', fam.antipodal(fam.lines276())
    yield 'laminated-cap', fam.laminated_cap()
    yield 'shorter-cap', fam.leech_cap()
    retained = json.loads((ROOT/'design_search/hierarchical_100.json').read_text())
    yield 'hs-height', ([rationalize(r,10**36) for r in retained], [1]*23)
    for path in sorted((ROOT/'design_search').glob('rows_*.json')):
        d, n = map(int,path.stem[5:].split('-'))
        rows = [rationalize(r,10**36) for r in json.loads(path.read_text())]
        if (len(rows),len(rows[0])) != (n,d):
            raise ValueError(path)
        yield 'witt-lift' if d==22 else 'hs-lift', (rows, [1]*d)
    for path in sorted((ROOT/'search/out').glob('*.csv')):
        d,n = map(int,path.stem.split('-'))
        with path.open() as inp:
            rows = list(map(rationalize,csv.reader(inp)))
        if (len(rows),len(rows[0])) != (n,d):
            raise ValueError(path)
        yield 'refined', (rows,[1]*d)


def certificate(kind, rows, weights, table):
    d,n = len(weights),len(rows)
    m,cohn = table[d,n]
    norms = [sum(a*a*w for a,w in zip(r,weights)) for r in rows]
    p,q = 0,1
    hits = 0
    for i,r in enumerate(rows):
        left = list(map(mul,r,weights))
        for j in range(i+1,n):
            dot = sum(map(mul,left,rows[j]))
            if dot <= 0:
                continue
            top = dot*dot
            bottom = norms[i]*norms[j]
            if top*q > p*bottom:
                p,q,hits,pair = top,bottom,1,[i+1,j+1]
            elif top*q == p*bottom:
                hits+=1
    t2 = F(p,q)
    lower = isqrt((p*10**60)//q)
    upper = lower + (lower*lower*q != p*10**60)
    ceil = (upper+10**18-1)//10**18
    ticks = int(F(cohn)*UNIT)-ceil
    if kind=='refined' and ticks<=0:
        raise ValueError(f'non-improvement {d} {n}')
    result = dict(d=d,n=n,family=kind,cohn_n=m,cohn=cohn,
                  t2=[t2.numerator,t2.denominator],pair=pair,multiplicity=hits,
                  interval=[fixed(lower,30),fixed(upper,30)], ceiling=fixed(ceil,12),
                  ticks=ticks,below_decimal=t2<F(cohn)**2,
                  weights=weights,norm2=norms,rows=rows)
    return result


def main():
    OUT.mkdir(exist_ok=True)
    table = bench()
    hashes = []
    for kind,(rows,w) in examples():
        item = certificate(kind, rows, w, table)
        path = OUT/f"d{len(w)}-n{len(rows):04}-{kind}.json"
        body = '{\n'+',\n'.join('  '+json.dumps(k)+': '+json.dumps(v,separators=(',',':')).replace('],[','],\n    [') for k,v in item.items())+'\n}\n'
        path.write_text(body)
        hashes.append(f'{hashlib.sha256(path.read_bytes()).hexdigest()}  {path.name}\n')
        print(path.name,item['ceiling'],item['ticks'])
    (OUT/'SHA256SUMS').write_text(''.join(sorted(hashes,key=lambda x:x.split()[1])))


if __name__=='__main__':
    main()
