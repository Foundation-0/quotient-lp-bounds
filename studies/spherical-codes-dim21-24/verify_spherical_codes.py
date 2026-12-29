#!/usr/bin/env python3
"""Independent, offline spherical code checker. No search or generator imports."""
import csv
import json
import re
from collections import Counter
from copy import deepcopy
from fractions import Fraction
from hashlib import sha256
from math import isqrt, lcm
from operator import mul
from pathlib import Path

HERE = Path(__file__).resolve().parent
PRIOR = HERE / 'prior_art'
CODES = HERE / 'codes'
PLAIN = 'b1b67edfdd481693add0f2032bdc5b085f7575ec9eef1a5449731250c3665b10'
HTML = '67ca501b25bce3a475f02e1409c602072de079b94e10021aa687ed339c7e6e01'
SOURCES = '983bc7d0bc2610148d5fd134eaa59d9c652be41331f43c5fda1b46371ceca6cc'
MANIFEST = '8b429f54748476181f5779486fb2a2bc53c17a12be3437cb17e71b46fc1c6414'
T = 10**12
FIELDS = set('d n family cohn_n cohn t2 pair multiplicity interval ceiling ticks below_decimal weights norm2 rows'.split())


class Invalid(ValueError):
    pass


def require(ok, why):
    if not ok:
        raise Invalid(why)


def checked(path, digest):
    data = path.read_bytes()
    require(sha256(data).hexdigest() == digest, 'digest mismatch: '+path.name)
    return data.decode('utf-8')


def illegal(token):
    raise Invalid('noninteger JSON number '+token)


def unique(pairs):
    require(len(dict(pairs)) == len(pairs), 'duplicate JSON key')
    return dict(pairs)


def decode(text):
    return json.loads(text, parse_float=illegal, parse_constant=illegal, object_pairs_hook=unique)


def decimal(x, places):
    require(type(x) is str and re.fullmatch(r'0\.[0-9]{'+str(places)+'}',x), 'decimal format')
    return Fraction(x)


def sources():
    html = checked(PRIOR/'cohn.html', HTML)
    txt = checked(PRIOR/'cohn.txt', PLAIN)
    raw = {}
    for line in txt.splitlines():
        a,b,t,*rest = line.split(',')
        d,n = int(a),int(b)
        if 21 <= d <= 24:
            require((d,n) not in raw, 'duplicate Cohn row')
            raw[d,n] = (t,','.join(rest))
    linked = re.findall(r'href="/code/(2[1-4])/(\d+)">([.0-9]+)</a>',html)
    require(len(linked)==len(raw)==1138, 'source coverage')
    require({(int(a),int(b)):t for a,b,t in linked} == {k:v[0] for k,v in raw.items()},
            'HTML and plain table disagree')
    expected = {}
    for d in range(21,25):
        ns = sorted(n for a,n in raw if a==d)
        require(all(Fraction(raw[d,i][0])<Fraction(raw[d,j][0]) for i,j in zip(ns,ns[1:])),
                'nonmonotone pin')
        for n in list(range(2*d+1,1025))+[m for m in ns if m>1024]:
            m = next(i for i in ns if i>=n)
            expected[d,n] = (m, *raw[d,m])
    with (PRIOR/'benchmarks.csv').open(newline='', encoding='utf-8') as inp:
        data = list(csv.reader(inp))[1:]
    require(len(data)==len(expected)==3918, 'derived table coverage')
    for row, ((d,n),(m,token,poly)) in zip(data, expected.items()):
        require(row==[str(d),str(n),str(m),token.ljust(14,'0'),token,poly], 'derived row')
    seeds = {}
    for line in checked(PRIOR/'seeds/sources.tsv', SOURCES).splitlines():
        utc, digest, name, url = line.split('\t')
        d,n = map(int,Path(name).stem.split('-'))
        require(name==f'{d}-{n}.csv' and (d,n) not in seeds and utc.endswith('+00:00')
                and url==f'https://spherical-codes.org/coordinates/{d}/{n}', 'seed manifest')
        seeds[d,n]=digest
    return expected,seeds


def integer_list(items, count):
    return type(items) is list and len(items)==count and all(type(k) is int for k in items)


def full_span(rows,d):
    # A full pivot set modulo one prime witnesses a nonzero integer minor.
    p = 1000000007
    basis = {}
    for row in rows:
        a = [x%p for x in row]
        for j in range(d):
            if a[j]==0:
                continue
            if j in basis:
                b = basis[j]
                c = a[j]
                for k in range(j,d):
                    a[k] = (a[k]-c*b[k])%p
            else:
                inv = pow(a[j],-1,p)
                basis[j] = [v*inv%p for v in a]
                break
        if len(basis)==d:
            return
    raise Invalid('no full rank witness')


def check(obj,name,table):
    require(type(obj) is dict and set(obj)==FIELDS, 'schema')
    d,n,kind = obj['d'],obj['n'],obj['family']
    require(all(type(obj[k]) is int for k in ('d','n','cohn_n','ticks','multiplicity'))
            and (d,n) in table and type(kind) is str, 'parameters')
    require(name==f'd{d}-n{n:04d}-{kind}.json','filename')
    m,token,_ = table[d,n]
    target = decimal(obj['cohn'],12)
    require(m==obj['cohn_n'] and target==Fraction(token), 'untrusted benchmark')
    w,rows,norms = obj['weights'],obj['rows'],obj['norm2']
    require(integer_list(w,d) and min(w)>0, 'metric')
    require(type(rows) is list and len(rows)==n and all(integer_list(row,d) for row in rows),
            'point count or dimension')
    require(integer_list(norms,n) and min(norms)>0,'norm format')
    require(integer_list(obj['t2'],2) and integer_list(obj['pair'],2),'claim format')
    require(type(obj['below_decimal']) is bool, 'comparison flag')
    require(len(set(map(tuple,rows)))==n,'duplicate rows')
    rational = kind in ('refined','witt-lift','hs-lift','hs-height')
    for row,r in zip(rows,norms):
        require(sum(k*u*u for k,u in zip(w,row))==r, 'norm mismatch')
        if rational:
            require(w==[1]*d and isqrt(r)**2==r,'unit denominator')
    full_span(rows,d)
    # With positive norms, z |z| is strictly increasing on the real line.
    # Track the maximum signed square as an unreduced integer ratio.
    a,b = -2,1
    hits = count = 0
    for j in range(1,n):
        right = tuple(u*k for u,k in zip(rows[j],w))
        for i in range(j):
            z = sum(map(mul,rows[i],right))
            c = z*abs(z)
            e = norms[i]*norms[j]
            require(-e<=c<e,'invalid cosine or repeated direction')
            delta = c*b-a*e
            if delta>0:
                a,b,first,hits = c,e,(i+1,j+1),1
            elif delta==0:
                first = min(first,(i+1,j+1))
                hits+=1
            count+=1
    require(count==n*(n-1)//2 and 0<a<b,'pair count or sign')
    sq = Fraction(a,b)
    require(obj['t2']==[sq.numerator,sq.denominator], 'incorrect exact maximum')
    require(obj['pair']==list(first) and obj['multiplicity']==hits,'contact data')
    bounds = obj['interval']
    require(type(bounds) is list and len(bounds)==2,'interval format')
    lo,hi = (decimal(v,30) for v in bounds)
    require(lo**2<=sq<=hi**2 and (lo==hi or (hi-lo==Fraction(1,10**30) and lo**2<sq<hi**2)),
            'rigorous interval')
    roof = decimal(obj['ceiling'],12)
    require(roof>=Fraction(1,T) and (roof-Fraction(1,T))**2<sq<=roof**2, 'incorrect upper rounding')
    below = a*target.denominator**2 < b*target.numerator**2
    require(obj['below_decimal']==below and (target-roof)*T==obj['ticks'], 'wrong comparison')
    if obj['ticks']>0:
        require(below and sq<=(target-Fraction(1,T))**2 and rational, 'no table improvement')
    if kind=='refined':
        require(obj['ticks']>=1 and m==n,'refinement missed table')
    if kind in ('hs-lift','witt-lift','hs-height'):
        require(below and sq<Fraction(1,(34-d)**2),'polar comparison')
    return count,sq


def seed_comparison(d,n,digest,sq):
    # One exact pair in the old public file above the NEW maximum suffices.
    # No claim that the published coordinate decimal strings are exact optima.
    lines = checked(PRIOR/'seeds'/f'{d}-{n}.csv',digest).splitlines()
    require(len(lines)==n, 'seed length')
    cache = []
    for j,line in enumerate(lines):
        vals = [Fraction(v) for v in line.split(',')]
        require(len(vals)==d, 'seed width')
        scale = lcm(*(v.denominator for v in vals))
        y = [int(scale*v) for v in vals]
        s = sum(v*v for v in y)
        require(s>0, 'empty seed direction')
        for i,(x,r) in enumerate(cache):
            dot = sum(u*v for u,v in zip(x,y))
            if dot>0 and dot*dot*sq.denominator > r*s*sq.numerator:
                return (i+1,j+1)
        cache.append((y,s))
    raise Invalid('old coordinates already as good')


def check_classical(obj,sq):
    kind = obj['family']
    known = {'witt':12,'witt-pole':12,'witt-poles':12,'witt-delete-pole':12,
             'hs':11,'hs-pole':11,'hs-poles':11,'signed-lines':5,'lines':5,
             'laminated-cap':5,'shorter-cap':5}
    if kind in known:
        require(sq==Fraction(1,known[kind]**2), 'control value')
    if kind in ('witt-split','hs-split','hs-simplex'):
        # These polynomials increase on the indicated short intervals
        # (negate the quadratic for N=103). A sign change brackets the incumbent.
        left,right,poly = {
            'witt-split':(Fraction(1,12),Fraction(1,11),lambda x:550*x**3-410*x*x+66*x-3),
            'hs-split':(Fraction(1,11),Fraction(1,10),lambda x:38*x-67*x*x-3),
            'hs-simplex':(Fraction(1,10),Fraction(1,9),lambda x:2175*x*x+210*x-49)
        }[kind]
        low = Fraction(obj['interval'][0])
        require(left<low<right and poly(left)<0<poly(low), 'algebraic incumbent')


def identify_root(n, polynomial, square):
    """Isolate the root selected by the pinned info page with rational Taylor bounds."""
    pins = {94:'8edaf4e41423ea6a2a56dd705885ac63ba03826b48c319e4a1528d6a2c80e037',
            95:'0a8481e0b82c339ae91b0dad36157ceb251da545254bffddf9928e624c3cbc2a'}
    html = checked(PRIOR/f'code-23-{n}.html',pins[n])
    digits = re.search(r'Root: (0\.[0-9]+)',html)[1]
    left = Fraction(digits)
    h = Fraction(1,10**(len(digits)-2))
    terms = re.findall(r'[+-]?[^+-]+',polynomial)
    degree = {94:36,95:18}[n]
    require(len(terms)==degree+1,'polynomial degree')
    shifted = [Fraction(0)]
    for k,term in enumerate(terms):
        power = degree-k
        suffix = '' if not power else ('*x' if power==1 else '*x^'+str(power))
        require(term.endswith(suffix),'polynomial token')
        coeff = int(term.removesuffix(suffix))
        # Multiply by left+y, then add coeff.
        shifted = [left*shifted[0]+coeff]+[left*shifted[j]+shifted[j-1]
                    for j in range(1,len(shifted))]+[shifted[-1]]
    right_value = sum(x*h**j for j,x in enumerate(shifted))
    err = sum(j*abs(shifted[j])*h**(j-1) for j in range(2,len(shifted)))
    require(shifted[0]<0<right_value and shifted[1]>err,'root isolation')
    require(square<left*left, 'algebraic comparison')
    print(f'Root d=23 n={n} degree={degree} isolated above new cosine')


def lp_check():
    # Convert successive powers of x to normalized Gegenbauer polynomials
    # using x P_k = ((d+k-2) P_{k+1} + k P_{k-1})/(d+2k-2).
    for d,s,limit in [(21,Fraction(1,12),86),(22,Fraction(1,12),93),
                      (22,Fraction(1,11),100),(23,Fraction(1,11),107),(23,Fraction(1,5),552)]:
        a = (1+s)/(1+d*s)
        roots = [-a,-a,s] if limit!=552 else [-1,-s,-s,s]
        coefs = [Fraction(1)]
        for root in roots:
            out = [Fraction(0)]*(len(coefs)+1)
            for k,c in enumerate(coefs):
                h = d+2*k-2
                out[k+1] += c*(d+k-2)/h
                out[k] -= c*root
                if k:
                    out[k-1] += c*k/h
            coefs = out
        require(min(coefs)>=0 and coefs[0]>0,'LP positivity')
        bound = sum(coefs)/coefs[0]
        require(bound//1==limit and (limit not in (100,552) or bound==limit),'LP quotient')
        print(f'LP d={d} s={s} quotient={bound} floor={limit}')


def corruptions(good,name,table):
    # Exercise the geometry directly, with the outer integrity layer bypassed.
    trials = []
    def mutate(label,change):
        bad = deepcopy(good)
        change(bad)
        trials.append((label,bad))
    def perturb(b):
        # Add exactly 1/10^6 to one Cartesian component of the *unit*
        # vector, clearing the new denominator before checking the norm.
        den = isqrt(b['norm2'][0])
        b['rows'][0] = [x*10**6 for x in b['rows'][0]]
        b['rows'][0][0] += den
        b['norm2'][0] *= 10**12
    def duplicate(b):
        b['rows'][1] = list(b['rows'][0])
        b['norm2'][1] = b['norm2'][0]
    def tighter(b):
        r = isqrt(b['t2'][0])
        s = isqrt(b['t2'][1])
        require(r*r==b['t2'][0] and s*s==b['t2'][1], 'test needs rational maximum')
        z = (Fraction(r,s)-Fraction(1,T))**2
        b['t2'] = [z.numerator,z.denominator]
    def scale_copy(b):
        b['rows'][1] = [2*k for k in b['rows'][0]]
        b['norm2'][1] = 4*b['norm2'][0]
    def flatten(b):
        for i,row in enumerate(b['rows']):
            # A rational unit vector with the last column identically zero.
            r = i+1
            b['rows'][i] = [1-r*r,2*r]+[0]*(b['d']-2)
            b['norm2'][i] = (1+r*r)**2
    mutate('coordinate+1e-6',perturb)
    mutate('duplicate',duplicate)
    mutate('drop-column',lambda b:[r.pop() for r in b['rows']])
    mutate('t-1e-12',tighter)
    mutate('false-norm',lambda b:b['norm2'].__setitem__(2,b['norm2'][2]+1))
    mutate('proportional-copy',scale_copy)
    mutate('zero-row',lambda b:b['rows'].__setitem__(0,[0]*b['d']))
    mutate('rank-loss',flatten)
    mutate('bad-metric',lambda b:b['weights'].__setitem__(0,-1))
    mutate('missing-point',lambda b:b['rows'].pop())
    mutate('bool-integer',lambda b:b['rows'][0].__setitem__(0,True))
    mutate('wrong-pair',lambda b:b.update(pair=[1,1]))
    mutate('wrong-count',lambda b:b.update(multiplicity=0))
    mutate('inflated-pin',lambda b:b.update(cohn='0.999999999999'))
    mutate('fake-ceiling',lambda b:b.update(ceiling='0.000000000001'))
    mutate('fake-interval',lambda b:b.update(interval=['0.'+'0'*30]*2))
    mutate('false-comparison',lambda b:b.update(below_decimal=False))
    for label,bad in trials:
        try:
            check(bad,name,table)
        except Invalid as exc:
            print(f'REJECT {label} ({exc})')
        else:
            raise Invalid('accepted corruption '+label)
    for raw in ('{"a":1,"a":2}', '{"a":1.0}', '[NaN]'):
        try:
            decode(raw)
        except Invalid:
            print('REJECT JSON '+raw)
        else:
            raise Invalid('parser accepted corruption')
    return len(trials)+3


def review_check(names,wins):
    expected = {}
    with (HERE/'comparisons.csv').open('r',encoding='utf-8',newline='') as f:
        report = list(csv.reader(f))[1:]
    require(len(report)==len(names),'comparison coverage')
    for line,name in zip(report,names):
        obj = decode((CODES/name).read_text())
        d,n = obj['d'],obj['n']
        export = obj['ticks']>0 and all(
            value>obj['ceiling'] for (e,k),value in wins.items() if d==e and k>n)
        if export:
            expected[f'{d}-{n}.csv'] = name
        values = [d,n,obj['family'],obj['cohn_n'],obj['cohn'],*obj['interval'],*obj['t2'],
                  obj['ceiling'],obj['ticks'],obj['below_decimal'],export,*obj['pair'],
                  obj['multiplicity'],name,f"https://spherical-codes.org/code/{d}/{obj['cohn_n']}"]
        require(line==list(map(str,values)),'comparison mismatch')
    return len(expected)


def main():
    table,seeds = sources()
    print(f'Cohn HTML/plain matched 1138 explicit rows, {len(table)} expanded comparisons')
    entries = checked(CODES/'SHA256SUMS',MANIFEST).splitlines()
    names = [line[66:] for line in entries]
    require(names==sorted(path.name for path in CODES.glob('*.json')) and len(names)==len(set(names)),
            'manifest coverage')
    lp_check()
    total = old = under = 0
    wins = {}
    test = None
    for entry,name in zip(entries,names):
        require(entry[64:66]=='  ' and re.fullmatch(r'd2[1-4]-n[0-9]{4}-[a-z-]+\.json',name),'path')
        data = decode(checked(CODES/name,entry[:64]))
        count,sq = check(data,name,table)
        check_classical(data,sq)
        total+=count
        under+=data['below_decimal']
        d,n = data['d'],data['n']
        if data['family']=='hs-lift' and n in (94,95):
            identify_root(n,table[d,n][2],sq)
        seed = ''
        if data['ticks']>0:
            require((d,n) not in wins,'duplicate win')
            wins[d,n] = data['ceiling']
            if (d,n) in seeds:
                i,j = seed_comparison(d,n,seeds[d,n],sq)
                old+=1
                seed = f' old-pair={i},{j}'
        if data['family']=='witt-lift' and n==79:
            test = data,name
        print(f"{name} rank={d} pairs={count} first={data['pair']} old[{data['cohn_n']}]={data['cohn']} "
              f"ceiling={data['ceiling']} delta={data['ticks']} below={data['below_decimal']}{seed}")
    require(test is not None and (22,79) in wins,'missing 79-point result')
    tests = corruptions(*test,table)
    by_dimension = Counter(d for d,n in wins)
    require(len(wins)>=25 and by_dimension[23]>=25,'dimension 23 target')
    effective = review_check(names,wins)
    print(f'PASS certificates={len(entries)} pairs={total} below-decimal-files={under} '
          f'lower-ceilings={len(wins)} nonredundant={effective} seed-witnesses={old} corruptions={tests}')
    print('Improved sizes '+', '.join(f'd={d} ({by_dimension[d]})' for d in range(21,25)))


if __name__=='__main__':
    main()
