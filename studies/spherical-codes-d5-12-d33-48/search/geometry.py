"""Generate integer rows or rows in one real quadratic field."""
from itertools import combinations, product
from pathlib import Path
from math import sumprod,lcm
from fractions import Fraction

def readrows(path):
    result=[]
    for s in path.read_text().splitlines():
        r=list(map(Fraction,s.split(',')))
        m=lcm(*(x.denominator for x in r))
        result.append([int(x*m) for x in r])
    return result

def cgs():
    # Recover the collinearity graph by sign. The proof only needs the output rows.
    a=readrows(Path('prior_art/52-325.csv'))
    col=[{i for i,y in enumerate(a) if sumprod(x,y)<0} for x in a]
    line={0}
    while len(line)<5:
        line.add(min(set.intersection(*(col[i] for i in line))))
    i=min(line)
    A=col[i]-line
    B=set(range(325))-line-A
    tetra=sorted({tuple(sorted((col[j]&A)|{j})) for j in A})
    signs=[list(u) for u in product([-1,1],repeat=3) if u[0]*u[1]*u[2]==1]
    dense=[]
    for j in sorted(B):
        v=[]
        for block in tetra:
            k,=[k for k,u in enumerate(block) if j in col[u]]
            v.extend(-u for u in signs[k])
        dense.append(v)
    if len(tetra)!=16 or len(dense)!=256:
        raise ValueError('unexpected subconstituent')
    for d in range(42,49):
        pts=[row[:d] for row in dense]
        for b in range(d//3):
            for row in signs:
                pts.append([0]*(3*b)+[4*x for x in row]+[0]*(d-3*b-3))
        yield d,pts

def controls():
    for d in (5,8):
        rows=[]
        for i,j in combinations(range(d),2):
            for a,b in product((-2,2),repeat=2):
                v=[0]*d
                v[i],v[j]=a,b
                rows.append(v)
        if d==8:
            rows.extend(list(r) for r in product((-1,1),repeat=8) if sum(r)%4==0)
        yield d,rows
    # Walsh transform of +/- (e_i+e_j), dropping the constant direction
    v=[[(-1)**((i&j).bit_count()) for j in range(1,8)] for i in range(8)]
    yield 7,[[s*(x+y) for x,y in zip(a,b)] for a,b in combinations(v,2) for s in (-1,1)]
    # Schlaefli: scale first five coordinates by sqrt(3).
    pts=[[0]*5+[4]]
    pts.extend([*r,1] for r in product((-1,1),repeat=5) if sum(r)%4==1)
    for j in range(5):
        for a in [-2,2]:
            row=[0]*5+[-2]
            row[j]=a
            pts.append(row)
    yield 6,pts
