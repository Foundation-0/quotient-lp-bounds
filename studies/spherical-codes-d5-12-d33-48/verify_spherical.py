#!/usr/bin/env python3
"""Standalone exact verifier for the spherical code study."""
import argparse
from bisect import bisect_left
from collections import Counter
from copy import deepcopy
import csv
from fractions import Fraction as Q
from functools import cache
from hashlib import sha256
from itertools import combinations, product
import json
from math import comb, gcd, lcm
try:
    from math import sumprod
except ImportError:
    def sumprod(a,b):
        return sum(x*y for x,y in zip(a,b,strict=True))
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent
P = ROOT / 'prior_art'
C = ROOT / 'certificates'
T = 10**12
LOW = range(5,13)
HIGH = range(33,49)
ALL = range(5,49)
PIN = '8dd889ec66f6fc599825dc77cd22ed100e63f9184da131097d56b6a2bb0e1c17'
SITE = 'https://spherical-codes.org/'


class Invalid(ValueError):
    pass


def check(ok, msg):
    if not ok:
        raise Invalid(msg)


def number(_):
    raise Invalid('nonintegral number')


def unique(fields):
    obj = dict(fields)
    check(len(fields) == len(obj), 'duplicate key')
    return obj


def parse(data):
    obj = json.loads(data, parse_float=number, parse_constant=number, object_pairs_hook=unique)
    def strict(x):
        if isinstance(x, (dict,list)):
            for a in (x.values() if isinstance(x,dict) else x):
                strict(a)
        else:
            check(type(x) in (str,int), 'noncanonical JSON type')
    strict(obj)
    return obj


def read(file):
    return parse(file.read_bytes())


def rational(s):
    check(type(s) is str, 'rational must be a string')
    x = Q(s)
    check(str(x) == s, 'noncanonical fraction')
    return x


def ints(a):
    return type(a) is list and all(type(x) is int for x in a)


def digest(p):
    return sha256(p.read_bytes()).hexdigest()


def csv_rows(p):
    with p.open(encoding='utf-8',newline='') as f:
        return list(csv.DictReader(f))


def ceiling(v):
    return -(-v.numerator // v.denominator)


@cache
def basis(d,k):
    if k == 0:
        return [Q(1)]
    if k == 1:
        return [Q(0),Q(1)]
    row = [Q(0)] + [(2*k+d-4)*v for v in basis(d,k-1)]
    for j,v in enumerate(basis(d,k-2)):
        row[j] -= (k-1)*v
    return [v/(k+d-3) for v in row]


def multiply(p,q):
    out = [0]*(len(p)+len(q)-1)
    for i,x in enumerate(p):
        for j,y in enumerate(q):
            out[i+j] += x*y
    return out


def bernstein(p,left,right):
    # Substitute (left+right*y)/(1+y), clearing a factor (1+y)^n.
    n = len(p)-1
    z,den = [p[-1]],[1]
    for u in reversed(p[:-1]):
        den = multiply(den,[1,1])
        z = [x+u*y for x,y in zip(multiply(z,[left,right]),den)]
    b = [v/comb(n,j) for j,v in enumerate(z)]
    h = lcm(*(v.denominator for v in b))
    todo = [([int(v*h) for v in b],0)]
    while todo:
        v,depth = todo.pop()
        if max(v)<=0:
            continue
        check(depth<80 and v[0]<=0 and v[-1]<=0,'Bernstein interval sign')
        # de Casteljau split, clearing 2^n.
        a,r = [],[]
        for level in range(n+1):
            a.append(v[0] << (n-level))
            r.append(v[-1] << (n-level))
            v = [x+y for x,y in zip(v,v[1:])]
        todo.extend(((a,depth+1),(r[::-1],depth+1)))


def dual(obj,mode):
    keys = {'d','c','gegenbauer','bound'}
    if mode=='square':
        keys.update(('q','e'))
    elif mode=='extra' and 'atoms' in obj:
        keys.add('atoms')
    check(set(obj)==keys,'dual fields')
    d,c,a = obj['d'],rational(obj['c']),obj['gegenbauer']
    check(type(d) is int and d in ALL and 0<=c<1,'LP parameters')
    check(mode!='kiss' or c==Q(1,2),'kissing cap')
    check(ints(a) and 2<=len(a)<=64 and min(a)>=0 and a[-1]>0 and a[0]>0 and gcd(*a)==1,
          'Gegenbauer positivity or normalization')
    u = Q(sum(a),a[0])
    check(type(obj['bound']) is int and obj['bound']==int(u),'incorrect LP floor')
    p = [Q(0)]*len(a)
    for k,ak in enumerate(a):
        for j,x in enumerate(basis(d,k)):
            p[j] += ak*x
    check(sum(p)==sum(a),'normalization at 1')
    if mode=='square':
        q,e = obj['q'],obj['e']
        check(ints(q) and q and q[-1]>0 and gcd(*q)==1 and type(e) is int and e in (0,1),
              'invalid square')
        sq = multiply(multiply(q,q),[-c,Q(1)])
        if e:
            sq = multiply(sq,[1,1])
        check(len(p)==len(sq) and all(x*sq[-1]==p[-1]*y for x,y in zip(p,sq)),
              'square identity')
    else:
        cuts = [Q(-1),c]
        if mode=='kiss' and d in (8,24):
            cuts = [Q(i,4) for i in range(-4,3)]
        for lo,hi in zip(cuts,cuts[1:]):
            bernstein(p,lo,hi)
    return d,c,u


def measure(d,c,u,atoms,exceptional=False):
    check(type(atoms) is list and 0<len(atoms)<=100,'support size')
    v = {}
    last = Q(-2)
    for s,w in atoms:
        t,h = rational(s),rational(w)
        check(-1<=t<=c and last<t and h>0,'atom support or weight')
        v[t],last = h,t
    lower = 1+sum(v.values())
    check(int(u)<=lower<=u and u-lower<Q(1,10**18),'LP bracket')
    test = [Q(1) for _ in range(32)]
    for t,h in v.items():
        x,y = Q(1),t
        for k in range(1,32):
            test[k] += h*y
            x,y = y,((2*k+d-2)*t*y-k*x)/(k+d-2)
    check(min(test)>=0,'negative moment')
    budget = 1
    if exceptional:
        check(v.pop(-1,None)==1 and all(v.get(-t)==w for t,w in v.items()),
              'endpoint symmetry')
        budget = 2
    # Laplace integral, |t+i sqrt(1-t^2) Z|^32 majorizes every higher power.
    moments = [Q(1)]
    for j in range(16):
        moments.append(moments[-1]*(2*j+1)/(2*j+d-1))
    for t,h in v.items():
        budget -= h*sum(comb(16,j)*t**(32-2*j)*(1-t*t)**j*moments[j] for j in range(17))
    check(budget>=0,'all-degree tail')
    return lower


def sources():
    check(digest(P/'sources.csv')==PIN, 'source list digest')
    check(digest(P/'literature/history.csv')=='38a5715568da8f01286b9279d85f8868cbe6ac2c2fe0d2fe9a970c89aed2d469',
          'literature/history.csv digest')
    check(digest(P/'literature/additional.csv')=='a66450e12eab5eb25df4fa361b7dae12bcb3a622d097ba5e75969ed7940b0d5a',
          'literature/additional.csv digest')
    check(digest(P/'literature/kissing.csv')=='e9b6c596c6fb7692e15ce4b5bea5f975159efe5d39be3374f771238389158531',
          'literature/kissing.csv digest')
    check(digest(P/'seeds/sources.tsv')=='81749d4434c6f5ef0429b05404c99a75e2e368166d36f2d01b2186dcba6b44a2',
          'seeds/sources.tsv digest')
    stems = set()
    for r in csv_rows(P/'sources.csv'):
        p = P/r['file']
        check(p.parent==P and digest(p)==r['sha256'] and p.stat().st_size==int(r['bytes']),
              'pin length or digest')
        check(all(r[k].endswith('+00:00') for k in ('http_utc','saved_utc')), 'pin UTC')
        if p.name.endswith('plain.txt'):
            check(r['url']==SITE+'plain','plain URL')
            stems.add(p.name[:-9])
        elif p.name.endswith('index.html'):
            check(r['url']==SITE,'index URL')
    check(stems=={'','next-','third-','release-','closing-','post-','final-'},'snapshot inventory')
    best = {d:{} for d in range(3,33)}
    for stem in ('','next-','third-','release-','closing-','post-','final-'):
        plain = {}
        for s in (P/(stem+'plain.txt')).read_text().splitlines():
            i,j,t,*_ = s.split(',')
            d,n = int(i),int(j)
            check(d not in HIGH and (d,n) not in plain, 'table scope or duplicate')
            check(re.fullmatch(r'0\.[0-9]{1,12}',t), 'decimal token')
            plain[d,n] = t
            if d in best:
                ticks = int(t[2:].ljust(12,'0'))
                best[d][n] = min(ticks,best[d].get(n,T))
        # The HTML also displays the derived (3,11) row.
        html = (P/(stem+'index.html')).read_text()
        refs = {(int(d),int(n)):t for d,n,t in
                re.findall(r'<a href="/code/(\d+)/(\d+)">([\d.]+)</a></td>',html)}
        check({k:v for k,v in refs.items() if k[0]>=5}==
              {k:v for k,v in plain.items() if k[0]>=5},'HTML and plain pins differ')
        print('PIN',stem+'plain.txt','low rows',sum(d in LOW for d,n in plain),'high rows 0')
    # Suffix minima also cover a changing list of explicit source sizes.
    lookup = {}
    for d,data in best.items():
        sizes = sorted(data)
        suffix = []
        item = (T,d,0)
        for n in reversed(sizes):
            item = min(item,(data[n],d,n))
            suffix.append(item)
        lookup[d] = (sizes,list(reversed(suffix)))
    return lookup


def baseline(lookup,d,n):
    choices = []
    for k in ([d] if d in LOW else range(3,33)):
        sizes,values = lookup[k]
        i = bisect_left(sizes,n-2*(d-k))
        if i<len(sizes):
            choices.append(values[i])
    check(choices,'no baseline')
    t,k,m = min(choices)
    return [k,m,t]


def seed_inventory():
    base = P/'seeds'
    keys = set()
    for line in (base/'sources.tsv').read_text().splitlines():
        utc,http,h,name,url = line.split('\t')
        d,n = map(int,name[:-4].split('-'))
        check(d in LOW and name==f'{d}-{n}.csv' and url==f'{SITE}coordinates/{d}/{n}'
              and utc.endswith('+00:00') and http.endswith(' GMT'),'seed metadata')
        check((d,n) not in keys and digest(base/name)==h,'seed pin')
        keys.add((d,n))
    check(len(list(base.glob('*.csv')))==len(keys),'seed count')
    return keys


def old_pair(d,m,pair,b):
    check(ints(pair) and len(pair)==2 and 1<=pair[0]<pair[1]<=m,'old pair index')
    lines = (P/'seeds'/f'{d}-{m}.csv').read_text().splitlines()
    check(len(lines)==m,'old size')
    x,y = ([Q(v) for v in lines[i-1].split(',')] for i in pair)
    check(len(x)==len(y)==d,'old dimension')
    dot = sumprod(x,y)
    check(dot>0 and dot*dot>b*b*sumprod(x,x)*sumprod(y,y), 'seed comparison')


def geometry(rec):
    d,n,R = rec['d'],rec['N'],rec['R']
    check(ints([d,n,R]) and (d in LOW or d in HIGH) and 2*d<n<=1024 and R>0,'geometry scope')
    rows = rec['vectors']
    check(len(rows)==n and all(ints(r) and len(r)==d+1 for r in rows),'vector shape')
    pair = rec['pair']
    b = rational(rec['maximum'])
    check(ints(pair) and len(pair)==2 and 1<=pair[0]<pair[1]<=n and 0<b<1,'reported maximum')
    h = [r[0] for r in rows]
    x = [r[1:] for r in rows]
    check(len(set(map(tuple,rows)))==n,'duplicate point')
    y = [[3*u for u in v[:5]]+v[5:] for v in x] if (d,n,R)==(6,27,16) else x
    for i,row in enumerate(rows):
        check(h[i]>0 and sumprod(x[i],y[i])==R*h[i]*h[i],'squared length')
        if R==1:
            check(gcd(*row)==1,'nonprimitive rational vector')
        else:
            check(h[i]==1,'integer denominator')
    a,j = pair[0]-1,pair[1]-1
    check(Q(sumprod(x[a],y[j]),R*h[a]*h[j])==b,'attainment')
    top,bot = b.numerator,b.denominator
    energy = 0
    for i,v in enumerate(x):
        scale = R*h[i]
        for j in range(i+1,n):
            z,den = sumprod(v,y[j]),scale*h[j]
            if z>0 and z*bot>den*top:
                raise Invalid('pair above maximum')
            energy -= (-T*den)//(2*den-2*z)
    check(energy==rec['energy_ticks'],'inverse squared distance energy')
    return b


def history():
    past = {}
    for name,count in [('history',8056),('additional',7985)]:
        rows = csv_rows(P/'literature'/(name+'.csv'))
        check(len(rows)==count,'archive size')
        for r in rows:
            d,n,t = int(r['d']),int(r['n']),Q(r['cosine'])
            check(d in LOW and n<=int(r['m']) and 0<t<1,'archive scope')
            past[d,n] = min(t,past.get((d,n),1))
    check(len(past)==8056,'archive union')
    return past


def compare(rec,lookup,archive):
    check(set(rec)==set('d N kind R maximum pair energy_ticks baseline seed_pair vectors'.split()),
          'code fields')
    d,n,k = rec['d'],rec['N'],rec['kind']
    check(d in LOW or d in HIGH,'wrong dimension')
    source = baseline(lookup,d,n)
    check(rec['baseline']==source,'benchmark')
    b = geometry(rec)
    tick = ceiling(T*b)
    if k=='control':
        check((d,n,rec['R'],b) in [(5,40,8,Q(1,2)),(6,27,16,Q(1,4)),
              (7,56,12,Q(1,3)),(8,240,8,Q(1,2))] and tick==source[2],'control')
    else:
        check(tick<source[2],'no full tick')
        if d in LOW:
            check(k=='refined' and rec['R']==1 and b<archive[d,n],'archive or type')
            old_pair(d,source[1],rec['seed_pair'],b)
        else:
            check((k=='extended' and n-2*d in (16,34,64,96) and rec['R']==1)
                  or (k=='projected' and n==320 and rec['R']==1)
                  or (k=='tetrahedra' and (d,n,rec['R'],b)==(48,320,48,Q(1,12))),
                  'high-dimensional type')
    if k!='refined':
        check(rec['seed_pair']==[], 'spurious seed')
    return tick


def codes(lookup):
    archive,seeds = history(),seed_inventory()
    coords = {}
    inventory = csv_rows(ROOT/'comparisons.csv')
    counts = Counter()
    previous = {}
    for row in inventory:
        d,n = int(row['d']),int(row['N'])
        name = f'codes/d{d:02d}-n{n:04d}.json'
        r = read(ROOT/name)
        check((d,n)==(r['d'],r['N']) and (d,n) not in coords,'code identifier')
        tick = compare(r,lookup,archive)
        k,m,t = r['baseline']
        if r['kind']=='refined':
            check((d,m) in seeds,'unpinned seed')
        check(list(row.values())==list(map(str,[d,n,r['kind'],k,m,t,tick,t-tick,r['maximum'],
              *r['pair'],r['energy_ticks'],name])),'comparison ledger')
        check(previous.get(d,0)<tick,'redundant ceiling')
        previous[d] = tick
        coords[d,n] = (r['kind'],Q(tick,T),r['energy_ticks'])
        counts[r['kind']] += 1
    check(len(coords)==len(list((ROOT/'codes').glob('*.json'))),'extra codes')
    check(set(d for (d,n),(name,_,_) in coords.items() if name=='refined')==set(LOW)
          and set(d for (d,n) in coords if d in HIGH)==set(HIGH),'coverage')
    check(counts==Counter(control=4,refined=279,extended=63,projected=11,tetrahedra=1),
          'missing or unexpected code records')
    print('SEEDS',len(seeds),'CODES',len(coords),'VECTORS',sum(n for d,n in coords),
          'PAIRS',sum(comb(n,2) for d,n in coords))
    print('CATEGORIES',*('%s=%s'%i for i in sorted(counts.items())))
    return coords


def packing(r):
    check(set(r)=={'d','N','blocks'} and r['d'] in HIGH,'packing fields')
    used = set()
    for block in r['blocks']:
        check(ints(block) and len(block)==5 and block==sorted(set(block))
              and 0<=block[0]<=block[-1]<r['d'],'support')
        for edge in combinations(block,2):
            check(edge not in used,'support intersection')
            used.add(edge)
    # Across supports the dot is <=1 since there is at most one common coordinate.
    signs = [s for s in product([-1,1],repeat=5) if sum(x<0 for x in s)%2==0]
    check(len(signs)==16 and all(sumprod(s,s)==5 for s in signs)
          and max(sumprod(a,b) for a,b in combinations(signs,2))==1,'sign orbit')
    check(r['N']==16*len(r['blocks'])>0,'support count')
    return Q(1,5)


def binary(r):
    check(set(r)=={'d','N','distance','rows'} and r['d'] in HIGH,'binary fields')
    d,rows = r['d'],r['rows']
    check(ints(rows) and 0<len(rows)<=10 and all(0<x<1<<d for x in rows),'generator')
    span = {0}
    for a in rows:
        span |= {v^a for v in span}
    # Simultaneous sign flips by any codeword preserve all products and
    # take it to the all-positive vector. All squared norms equal d.
    check(len(span)==r['N']==1<<len(rows),'rank')
    h = min(v.bit_count() for v in span if v)
    check(h==r['distance'],'weight')
    return Q(d-2*h,d)


def splice(r,base):
    check(set(r)=={'d','N','words','tail'} and r['d'] in (45,46),'splice fields')
    check(base['d']==45 and ints(r['words']) and len(r['words'])==len(r['tail'])>0
          and r['N']==base['N']+len(r['words']),'shell count')
    dense = []
    for v,u in zip(r['words'],r['tail']):
        check(0<=v<1<<45 and ints(u) and len(u)==r['d']-45,'dense shape')
        check(all(sum((v>>j)&1 for j in B)%2==1 for B in base['blocks']),'block parity')
        dense.append([1-2*((v>>j)&1) for j in range(45)]+u)
    R = sumprod(dense[0],dense[0])
    check(all(sumprod(a,a)==R for a in dense) and R=={45:45,46:49}[r['d']],'shell norm')
    # Multiply the sparse orbit by sqrt(R/5). Odd disagreement on every
    # block bounds the unscaled mixed product by 3. Compare squares.
    check(25*9<=5*R,'mixed cosine')
    check(all(5*sumprod(a,b)<=R for a,b in combinations(dense,2)),'dense pairs')
    return Q(1,5)


def lifts(lookup):
    directory = ROOT/'lifts'
    base = {}
    entries = []
    for kind in ('packs','binary','splice'):
        for r in read(directory/(kind+'.json')):
            d,n = r['d'],r['N']
            if kind=='packs':
                c = packing(r)
                base[d] = r
            elif kind=='binary':
                c = binary(r)
            else:
                c = splice(r,base[45])
            size = min(n,1024)
            # All are below the direct d=32 embedded ceiling at size.
            m = lookup[32][1][bisect_left(lookup[32][0],size)]
            check(ceiling(c*T)<m[0],'32-dimensional embedding')
            k,j,old = baseline(lookup,d,size)
            entries.append((kind,d,n,c,size,m[0],k,j,old,int(ceiling(c*T)<old)))
    check(set(base)==set(HIGH) and len(entries)==39,'lift coverage')
    print('LIFTS',len(entries),'direct embedding wins',len(entries),'with poles',sum(e[-1] for e in entries))
    return entries


def lp():
    square,other,brackets = {},{},set()
    for r in read(C/'squares.json'):
        d,c,u = dual(r,'square')
        check((d,c) not in square,'duplicate square')
        square[d,c] = int(u)
    for r in read(C/'additional.json'):
        d,c,u = dual(r,'extra')
        check((d,c) not in other and (d,c) in square,'duplicate or unpaired dual')
        other[d,c] = int(u)
        if 'atoms' in r:
            measure(d,c,u,r['atoms'])
            brackets.add((d,c))
    targets = [(int(r['d']),rational(r['c'])) for r in csv_rows(C/'targets.csv')]
    check(targets==sorted(other),'LP target list')
    kiss = read(C/'kissing.json')
    atoms = read(C/'moments.json')
    public = csv_rows(P/'literature/kissing.csv')
    check(len(kiss)==len(atoms)==len(public)==len(ALL),'missing kissing row')
    for i,d in enumerate(ALL):
        dim,c,u = dual(kiss[i],'kiss')
        m = atoms[i]
        check(set(m)=={'d','atoms'} and dim==m['d']==d==int(public[i]['d']),'measure index')
        measure(d,c,u,m['atoms'],d in (8,24))
        check((d,c) not in other,'duplicate kissing')
        other[d,c] = int(u)
        brackets.add((d,c))
        check(int(public[i]['lower'])<=int(public[i]['upper'])<=int(u),'kissing comparison')
        check(all((d,Q(1,k)) in other for k in (2,3,5)) and square[d,Q(0)]==2*d,'LP coverage')
    fixed = {(6,Q(1,4)):27,(7,Q(1,3)):56,(8,Q(1,2)):240}
    check(set(square)==set(other)|{(6,Q(1,4))}|{(d,Q(0)) for d in ALL},'square coverage')
    bounds = {}
    ledger = csv_rows(C/'bounds.csv')
    check(len(ledger)==len(square),'LP ledger size')
    gains = 0
    for row,((d,c),a) in zip(ledger,sorted(square.items())):
        b = other.get((d,c))
        best = min(a,b) if b else a
        proof = (d,c) in brackets
        if proof:
            check(best==b,'contradictory all-degree floor')
        match = c==0 or (d,c) in fixed
        if match:
            check(best==fixed.get((d,c),2*d),'sharp example')
        check(list(row.values())==list(map(str,[d,c,a,b or '',best,int(proof),int(match)])),
              'LP result table')
        gains += best<a
        bounds[d,c] = best
    print('DUALS',len(square)+len(other),'SQUARE',len(square),'BERNSTEIN',len(other),
          'STRONGER FLOORS',gains)
    print('ALL-DEGREE BRACKETS',len(brackets),'KISSING 44 WIDTH < 1/10^18')
    print('KISSING FLOORS',*(bounds[d,Q(1,2)] for d in ALL))
    return bounds,public


def energy(coords,entries,bounds,public):
    check([list(map(str,t)) for t in entries]==
          [list(r.values()) for r in csv_rows(ROOT/'lifts/comparisons.csv')],'lifts ledger')
    keys = [(kind,d,n,c) for kind,d,n,c,*_ in entries]
    for (d,n),(kind,c,_) in coords.items():
        if (d,n)==(7,56):
            c = Q(1,3)
        elif (d,n)==(48,320):
            c = Q(1,12)
        keys.append(('code',d,n,c))
    for d,r in zip(ALL,public):
        keys.extend([('orthoplex',d,2*d,Q(0)),('kissing',d,int(r['lower']),Q(1,2))])
    table = csv_rows(C/'energy.csv')
    check(len(table)==len(keys),'energy count')
    for row,(kind,d,n,c) in zip(table,keys):
        check([kind,str(d),str(n),str(c)]==list(row.values())[:4],'energy identifier')
        check(d<n<=bounds[d,c],'code exceeds LP')
        a,w,u = (rational(row[s]) for s in ('shift','weight','Riesz2_upper'))
        check(0<=a<=c and 0<w<1,'shift or interpolation weight')
        # Shifted Gram matrix G-aJ has at most d positive eigenvalues.
        # Its trace is N(1-a). Apply Cauchy-Schwarz and the off-diagonal chord.
        off = Q(n*n,d)*(1-a)**2-n*(1-a)**2
        check(off==n*(n-1)*((c-a)**2+w*(1+c)*(1+2*a-c)),'shifted second moment')
        check(u==comb(n,2)*(w/4+(1-w)/(2-2*c)),'energy secant')
        if kind=='orthoplex':
            check(u==Q(n,8)+Q(n*(n-2),4),'orthoplex energy')
        if kind=='code':
            check(coords[d,n][2] <= T*u+comb(n,2),'energy contradiction')
    print('UNIVERSAL ENERGY',len(keys),'ORTHOPLEX EQUALITIES',len(ALL))


def mutations(lookup):
    passed = []
    def reject(name,fn,*args):
        try:
            fn(*args)
        except Invalid:
            passed.append(name)
        else:
            raise Invalid('mutation accepted '+name)

    base = read(ROOT/'codes/d06-n0027.json')
    for k,v in [('R',15),('N',26),('d',7),('pair',[1,1]),('maximum','1/5'),
                ('energy_ticks',0),('baseline',[6,27,250000000001])]:
        reject('code-'+k,compare,{**base,k:v},lookup,{})
    for name,i,j,v in [('norm',0,1,1),('denominator',0,0,0),('type',1,2,True)]:
        obj = deepcopy(base)
        obj['vectors'][i][j] = v
        reject(name,geometry,obj)
    obj = deepcopy(base)
    obj['vectors'][2] = obj['vectors'][3]
    reject('duplicate-vector',geometry,obj)
    obj = deepcopy(base)
    obj['vectors'][2] = [1]+[-x for x in obj['vectors'][2][1:]]
    reject('same-norm-overlap',geometry,obj)
    obj = read(ROOT/'lifts/packs.json')[0]
    obj['blocks'][1] = obj['blocks'][0]
    reject('overlapping-blocks',packing,obj)
    obj = read(ROOT/'lifts/binary.json')[0]
    reject('inflated-distance',binary,{**obj,'distance':obj['distance']+1})
    obj['rows'][0] = obj['rows'][1]
    reject('binary-dependence',binary,obj)
    sparse = next(i for i in read(ROOT/'lifts/packs.json') if i['d']==45)
    obj = read(ROOT/'lifts/splice.json')[0]
    obj['words'][0] ^= 1
    reject('splice-parity',splice,obj,sparse)
    k = read(C/'kissing.json')[0]
    for name,key,v in [('floor','bound',45),('cap','c','2/3'),('constant','gegenbauer',[0,1]),
                       ('negative','gegenbauer',[1,-1,2])]:
        reject('LP-'+name,dual,{**k,key:v},'kiss')
    # 1+10 P_3 is negative at both endpoints but positive at 0 in d=5.
    reject('interior-positive',dual,{**k,'gegenbauer':[1,0,0,10],'bound':11},'kiss')
    s = next(row for row in read(C/'squares.json') if len(row['q'])>=3)
    reject('wrong-endpoint',dual,{**s,'e':1-s['e']},'square')
    s['q'][0] += 1
    reject('false-square',dual,s,'square')
    d,c,u = dual(k,'kiss')
    a = read(C/'moments.json')[0]['atoms']
    for i,v in [(0,'-2'),(1,'0'),(1,'100')]:
        t = deepcopy(a)
        t[0][i] = v
        reject('atom-'+{'-2':'support','0':'weight','100':'mass'}[v],measure,d,c,u,t)
    reject('nonpositive-moment',measure,d,c,u,[['-1',str(u-1)]])
    for key,s in [('decimal','1.0'),('boolean','true'),('nan','NaN'),('repeated-key','{"x":3,"x":4}')]:
        reject('format-'+key,parse,s)
    print('REJECTED',len(passed),'mutations')
    print('TESTS',' '.join(passed))


def verify():
    lookup = sources()
    mutations(lookup)
    b,public = lp()
    entries = lifts(lookup)
    coords = codes(lookup)
    energy(coords,entries,b,public)
    check(len(b)==551,'incomplete LP coverage')
    print('PASS spherical codes')


def main():
    from contextlib import redirect_stdout
    from io import StringIO
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--expect',nargs='?',const='R4.txt',metavar='FILE',
                   help='require exact stdout matching R4.txt or FILE')
    p.add_argument('--tests-only',action='store_true')
    args = p.parse_args()
    if args.tests_only:
        check(args.expect is None,'cannot compare partial run')
        mutations(sources())
        return
    buffer = StringIO()
    with redirect_stdout(buffer):
        verify()
    data = buffer.getvalue()
    if args.expect is not None:
        check((ROOT/args.expect).read_bytes()==data.encode('ascii'),'unexpected receipt')
    print(data,end='')


if __name__=='__main__':
    main()
