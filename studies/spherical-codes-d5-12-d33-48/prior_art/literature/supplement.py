"""Additional historical comparisons. Digest-pinned Sloane files can be replayed with --folder."""
import argparse
import csv
from fractions import Fraction
import gzip
from hashlib import sha256
import json
from math import lcm, gcd, isqrt
from pathlib import Path
from urllib.parse import urlparse
import re

ROOT = Path(__file__).resolve().parent
T = 10**12


def cohn():
    result = {}
    with (ROOT.parent / 'plain.txt').open(encoding='utf-8') as f:
        for row in f:
            d,n,v,*_ = row.strip().split(',')
            if 5<=int(d)<=12:
                result[int(d),int(n)] = Fraction(v)
    return result


def ceiling(d,n,lookup):
    return min(c for (dim,size),c in lookup.items() if d==dim and size>=n)


def read_file(name, file, digest, dim, n):
    data = file.read_bytes()
    if sha256(data).hexdigest() != digest:
        raise ValueError('unexpected digest at ' + name)
    rows = data.decode('ascii')
    if name.startswith('wds.'):
        rows = rows.split('\nVersion 1\n')[1]
    coords = list(map(Fraction,rows.split()[:dim*n]))
    if len(coords) != dim*n:
        raise ValueError('short file ' + name)
    ans = []
    for idx in range(0,dim*n,dim):
        point = coords[idx:idx+dim]
        den = lcm(*(x.denominator for x in point))
        vec = [int(den*x) for x in point]
        g = gcd(*vec)
        ans.append([v//g for v in vec])
    return ans


def dot(x,y):
    return sum(a*b for a,b in zip(x,y))


def witness(name,folder,digest,d,n,score):
    dim = 10 if d==9 else 14 if name.startswith('wds.') else d
    vecs = read_file(name,folder/name,digest,dim,n)
    norms = [dot(v,v) for v in vecs]
    for i,v in enumerate(vecs):
        for j in range(i):
            p = dot(v,vecs[j])
            if p>0 and p*p*score.denominator**2>norms[i]*norms[j]*score.numerator**2:
                return i+1,j+1,p,norms[i],norms[j]
    raise ValueError('no separating pair for ' + name)


def sloane(lookup,folder,write):
    if write and not folder:
        raise ValueError('supply the downloaded source directory')
    with (ROOT/'sloane_sources.csv').open(encoding='utf-8') as f:
        rows = list(csv.DictReader(f))
    computed = []
    path = ROOT/'sloane_pairs.csv'
    if not write:
        with path.open(encoding='ascii') as f:
            expected = list(csv.reader(f))[1:]
    for index,row in enumerate(rows):
        rel = urlparse(row['url']).path.split('/')
        d = int(rel[-2][3:])
        name = rel[-1]
        n = int(re.findall(r'\d+',name)[-1])
        # The whole-file score is inherited at smaller targets. A particular subset could do better.
        target = min(n,1024)
        cut = ceiling(d,target,lookup) - Fraction(1,T)
        if folder:
            q = witness(name,folder,row['sha256'],d,n,cut)
        else:
            q = tuple(map(int,expected[index][3:]))
        i,j,p,x,y = q
        if not (1<=j<i<=n and p>0 and x>0 and y>0 and cut**2 < Fraction(p*p,x*y)<=1):
            raise ValueError('pair mismatch for ' + name)
        computed.append([name,str(d),str(n),*map(str,q)])
    if write:
        with path.open('w',encoding='ascii',newline='') as f:
            w=csv.writer(f,lineterminator='\n')
            w.writerow(['file','d','m','i','j','dot','norm2_i','norm2_j'])
            w.writerows(computed)
    elif computed!=expected:
        raise ValueError('sloane_pairs inconsistency')
    print('Sloane file pair checks',len(computed),'coordinates reread' if folder else 'recorded dot products only')


    rows = []
    for _,d,n,i,j,p,x,y in computed:
        # A downward decimal enclosure, used only as a historical comparison token.
        lo = isqrt(int(p)**2 * 10**48 // (int(x)*int(y)))
        rows.append((int(d),int(n),'0.'+str(lo).zfill(24)))
    return rows


def supplemental_rows(sloane_rows):
    with gzip.open(ROOT/'crawford.json.gz','rt',encoding='utf-8') as f:
        data = json.load(f,parse_float=str)['records']
    yield 'Crawford', [(x['D'],x['N'],x['our_cos_12_up']) for x in data]
    with gzip.open(ROOT/'meadows.csv.gz','rt',encoding='utf-8',newline='') as f:
        rows = [(*map(int,x['cell'].split('-')), x['our_value']) for x in csv.DictReader(f) if x['table']=='spherical-codes']
    if len(rows)!=5107:
        raise ValueError('unexpected Meadows coverage')
    yield 'Meadows', rows
    with gzip.open(ROOT/'smolen.csv.gz','rt',encoding='utf-8',newline='') as f:
        rows = [(int(x['dim']),int(x['n']),x['new_cosine']) for x in csv.DictReader(f)]
    yield 'Smolen', rows
    with gzip.open(ROOT/'endres.json.gz','rt',encoding='utf-8') as f:
        data = json.load(f,parse_float=str)
    yield 'Endres', [(x['D'],x['N'],x['our_ceil12_str']) for x in data['kkt_upload_ready']+data['tier2_nonredundant']]
    with (ROOT/'nyam.csv').open(encoding='utf-8',newline='') as f:
        rows = [(int(x['dimension']),int(x['N']),x['our_max_cosine_truncated']) for x in csv.DictReader(f)]
    desc=json.loads((ROOT/'nyam-483.json').read_text(encoding='utf-8'),parse_float=str)['metadata']['title']
    rows.append((5,483,desc.split()[-1]))
    if {n for d,n,t in rows if d==5 and 483<=n<=495} != set(range(483,496)):
        raise ValueError('missing Nyam-Osor rows')
    yield 'Nyam-Osor', rows
    desc=json.loads((ROOT/'olivier.json').read_text(encoding='utf-8'),parse_float=str)['metadata']['description']
    stripped=' '.join(re.sub('<[^>]*>',' ',desc).split())
    found=re.findall(r'\((11|12), (\d+)\) 0[.]\d+ (0[.]\d+)',stripped)
    if len(found)!=3:
        raise ValueError('Olivier data mismatch')
    yield 'Olivier', [(int(d),int(n),t) for d,n,t in found]
    yield 'Sloane', sloane_rows


def compare(lookup,sloane_rows,write):
    best={}
    count=0
    for tag,rows in supplemental_rows(sloane_rows):
        part=[(d,n,t) for d,n,t in rows if 5<=d<=12 or 33<=d<=48]
        if any(d>12 or n<=2*d or n>1024 and tag!='Sloane' for d,n,t in part):
            raise ValueError('unexpected coverage for '+tag)
        count+=len(part)
        for d,n,t in part:
            val=(Fraction(t),tag,n,t)
            key=d,min(n,1024)
            best[key]=min(best.get(key,val),val)
        print(tag,len(part))
    red=[]
    csv_data = []
    for d in range(5,13):
        bound=incumbent=None
        for n in range(1024,2*d,-1):
            if (d,n) in lookup:
                value=lookup[d,n]
                bound=min(bound,value) if bound is not None else value
            if (d,n) in best:
                entry=best[d,n]
                incumbent=entry if incumbent is None else min(entry,incumbent)
            if incumbent is None:
                continue
            if incumbent[0]+Fraction(1,T)<=bound:
                red.append((d,n,*incumbent[1:]))
            csv_data.append([str(x) for x in (d,n,*incumbent[1:])])
    csv_data.sort(key=lambda row:(int(row[0]),int(row[1])))
    path=ROOT/'additional.csv'
    if write:
        with path.open('w',encoding='ascii',newline='') as f:
            writer=csv.writer(f,lineterminator='\n')
            writer.writerow(['d','n','source','m','cosine'])
            writer.writerows(csv_data)
    with path.open('r',encoding='ascii',newline='') as f:
        if list(csv.reader(f)) != [['d','n','source','m','cosine']]+csv_data:
            raise ValueError('additional.csv mismatch')
    print('Additional sources',count,'rows for',len(csv_data),'targets')
    print('Full tick gains against Cohn',len(red))
    for case in red:
        print('Review',*case)


if __name__ == '__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--folder',type=Path)
    ap.add_argument('--write',action='store_true')
    args=ap.parse_args()
    lookup=cohn()
    pairs = sloane(lookup,args.folder,args.write)
    compare(lookup,pairs,args.write)
