#!/usr/bin/env python3
"""Integer and rational MUB certificates. Run with --mutations to test rejections."""
import argparse
import csv
from hashlib import sha256
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from io import StringIO
from itertools import combinations, combinations_with_replacement, permutations, product
import json
from math import gcd, isqrt
from pathlib import Path

ROOT = Path(__file__).resolve().parent / "results"


class Invalid(ValueError):
    """Certificate rejected."""


def require(cond, message):
    if not cond:
        raise Invalid(message)


def encode(obj):
    return json.dumps(obj, indent=2, sort_keys=True, allow_nan=False) + "\n"


# Best and Kharaghani, arXiv:1209.4315, Table 2.
# The letters i,j represent the two primitive fourth roots and - represents -1.
T36=('''
111111111111111111
1-jjijijjjjiiijiii
1j-jiiiijijijjiijj
1jj-iijiijiijijjji
1iii-jiijjiiijjjjj
1jiij-iiijjjjjjiii
1iijii-jjjijjjijii
1jiiiij-jijjiijjij
1jjijijj-jiiijiiij
1jijjjjij-ijiiiiji
1jjiijijii-jijijji
1iiiijjjijj-jiiijj
1ijjijjiiiij-jjiij
1ijijjjijijij-ijii
1jijjjijiiiiji-jij
1iijjijjiijiijj-ji
1ijjjiiiijjjiiij-j
1ijijiijjiijjijij-
''','''
1iijjjjiij-1j11j1-
1iijijij-ii11-1ij1
1iiiii11j-jij1j1-i
1jiii1jii111ij-ij-
1ji-jj1jj11-ij1jii
1ij--ijj1ijj1ji11j
1ij11ii-iji-ijj11i
j-1ij1ii1iiijj1iij
i11ji1iijjjj1jj-ij
1j1jji-1j1-iiij1jj
i-ji1jjijiij11jjj1
1j11-iii-i1jjiij1i
j1jji-jij1ii11iiii
1j-1-1jj1jijjijii1
11jijji-jjj1-1iij1
11jiij-1i-1iii1jij
ij11i-1j1jiijjijjj
jiii1i11jjijiii-1j
''')


def realify(m):
    # [[1,1],[1,-1]] times the real part plus [[-1,1],[1,1]] times
    # the imaginary part. Rows are vectors here, as in Table 2.
    rows = m.split()
    return [[1 if c in ('1j','1i','1i','i-')[2*i+j] else -1
             for j in range(2) for c in row] for i in range(2) for row in rows]


def paley(q):
    if q == 27:
        # F_3[t] / (t^3 - t - 1). The cubic has no root in F_3.
        field = list(product(range(3), repeat=3))

        def square(x):
            a, b, c = x
            return ((a*a+2*b*c) % 3, (2*a*b+2*b*c+c*c) % 3, (2*a*c+b*b+c*c) % 3)

        def diff(x,y):
            return tuple((a-b) % 3 for a,b in zip(x,y))
    else:
        field = list(range(q))

        def square(x):
            return x*x % q

        def diff(x,y):
            return (x-y) % q

    residues = set(map(square, field[1:]))
    return [[1]*(q+1)] + [[1] + [1 if diff(x,y) in residues else -1 for y in field]
                          for x in field]


def walsh(d):
    return [[(-1)**((a & b).bit_count()) for b in range(d)] for a in range(d)]


def bent_set(d):
    # Pairwise bent quadratic forms, selected by a clique search on Walsh spectra.
    pairs = list(combinations(range(d.bit_length()-1), 2))
    W = walsh(d)
    polynomials = []
    for mask in range(2**len(pairs)):
        edges = [ij for k, ij in enumerate(pairs) if (mask >> k) & 1]
        polynomials.append([(-1)**sum((x>>i) & (x>>j) & 1 for i,j in edges)
                            for x in range(d)])
    bent = [k for k,v in enumerate(polynomials)
            if all(sum(a*b for a,b in zip(v,w))**2 == d for w in W)]

    def clique(chosen, candidates):
        if len(chosen) == d//2:
            return chosen
        for i,u in enumerate(candidates):
            later = [v for v in candidates[i+1:] if (v^u) in bent]
            if len(chosen)+1+len(later) >= d//2:
                ans = clique(chosen+[u], later)
                if ans:
                    return ans
        return None

    masks = clique([0], bent)
    require(masks is not None, "quadratic form search failed")
    return [[[a*b for a,b in zip(polynomials[m],w)] for w in W] for m in masks]


def real_bases(d):
    if d in (4,16):
        return bent_set(d)
    if d == 36:
        return list(map(realify, T36))
    if d in (8,32):
        return [walsh(d)]
    if d in (24,40,48):
        return [[[a*b for a in u for b in v] for u in walsh(2) for v in paley(d//2-1)]]
    return [paley(d-1)]


def real_bound(d):
    # Fix one basis to I. Two more require an integer dot product squaring to d.
    r = isqrt(d)
    if r*r < d:
        require(r*r < d < (r+1)**2, "square gap")
        return 2, "square gap"
    if r % 4 == 2:
        # Three more require d + x.y + y.z + z.x = (x+y).(x+z) = 0 mod 4.
        require(all((d+r*sum(s)) % 4 for s in product((-1,1),repeat=3)), "parity")
        return 3, "modulo four"
    # Each basis gives d-1 independent traceless symmetric projectors
    # (Gram I-J/d), and distinct bases give orthogonal subspaces.
    return (d*(d+1)//2-1)//(d-1), "traceless symmetric dimension"


def check_real(d, bases):
    cap, reason = real_bound(d)
    require(len(bases)+1 == cap, "wrong basis count")
    for rows in bases:
        require(len(rows) == d and all(len(v) == d and set(v) <= {-1,1} for v in rows),
                "invalid sign matrix")
        for u,v in combinations(rows,2):
            require(sum(a*b for a,b in zip(u,v)) == 0, "real orthogonality")
    for U,V in combinations(bases,2):
        for u,v in product(U,V):
            require(sum(a*b for a,b in zip(u,v))**2 == d, "real unbiasedness")
    return cap, reason


def real_data():
    table = StringIO()
    csvout = csv.writer(table,lineterminator="\n")
    csvout.writerow(["dimension","lower_N0","upper_OBSTRUCTION","upper_proof"])
    obj = {"format":"Each string is a row vector divided by sqrt(d). Adjoin I.", "bases":{}}
    for d in range(4,49,4):
        bases = real_bases(d)
        cap, reason = check_real(d,bases)
        obj["bases"][str(d)] = [["".join("+" if x == 1 else "-" for x in v) for v in U]
                                for U in bases]
        csvout.writerow([d,cap,cap,reason])
    return obj, table.getvalue()


# Q(w,z), w=exp(2*pi*i/12), w^4-w^2+1=0, z+1/z=sqrt(3)-1.
# The quadratic in z is irreducible over Q(sqrt(3),i) as its discriminant
# -2 sqrt(3) has opposite signs at the two real embeddings of Q(sqrt(3)).
# Tuples use 1,w,w^2,w^3,z,wz,w^2z,w^3z. Only integral coefficients are needed.
one = (1,)+(0,)*7
nil = (0,)*8


def add(a,b):
    return tuple(x+y for x,y in zip(a,b))


def neg(v):
    return tuple(-x for x in v)


@cache
def power(i,j):
    if i < 0 or i >= 12:
        return power(i % 12,j)
    if j < 0:
        return add(add(power(i+1,j+1),power(i-1,j+1)),
                   neg(add(power(i,j+1),power(i,j+2))))
    if j > 1:
        return add(add(power(i+1,j-1),power(i-1,j-1)),
                   neg(add(power(i,j-1),power(i,j-2))))
    if i >= 4:
        return add(power(i-2,j),neg(power(i-4,j)))
    return tuple(int(k == i+4*j) for k in range(8))


def mul(a,b):
    c = [0]*8
    for i,u in enumerate(a):
        for j,v in enumerate(b):
            if u*v:
                for k,r in enumerate(power(i%4+j%4,i//4+j//4)):
                    c[k] += u*v*r
    return tuple(c)


def poly_mul(a,b):
    c = [nil]*(len(a)+len(b)-1)
    for i,u in enumerate(a):
        for j,v in enumerate(b):
            c[i+j] = add(c[i+j],mul(u,v))
    return c


def check_resultant():
    # Eliminate P from P^2-1=0 and A(X)+B(X)P=0 via the 3 by 3 Sylvester determinant.
    h = add(power(1,0),power(-1,0))
    require(mul(h,h) == (3,)+(0,)*7, "sqrt(3)")
    a,b = [nil,nil,neg(h),one], [neg(one),h]
    det = poly_mul(a,a)
    for i,x in enumerate(poly_mul(b,b)):
        det[i] = add(det[i],neg(x))
    factors = [add(h,neg(one)), add(h,one)]
    parts = []
    for p,t in zip((one,neg(one)),factors):
        parts.append(poly_mul([neg(p),one],[one,neg(t),one]))
    require(poly_mul(*parts) == det, "cubic resultant factorization")
    # P=-1 requires X+1/X=1+sqrt(3)>2 for two of the three unit roots.
    require(1 < 3 < 3**2, "root interval")
    return [list(v[:4]) for v in det]


def fourier_candidates():
    # Vectors are rows. Pairs (i,j) stand for w^i z^j, with the common phase ignored.
    for slope,twist,sign in product(range(3),(1,2),(3,-3)):
        yield tuple(((4*(slope*k+twist*k*k)+sign*r)%12,0)
                    for r in range(2) for k in range(3))
    for slope,perm,sign in product(range(3),permutations((-1,0,1)),(3,-3)):
        yield tuple(((4*slope*k+sign*r)%12,(-1)**r*perm[k])
                    for r in range(2) for k in range(3))


def overlap_sq(u,v):
    s = t = nil
    for (a,b),(c,d) in zip(u,v):
        s = add(s,power(c-a,d-b))
        t = add(t,power(a-c,b-d))
    return mul(s,t)


def check_F6_family():
    # Columns of the two-parameter Fourier family up to permutations.
    # At (r,k),(s,l) use w^(4kl+6rs) a^[r=1,l=1] b^[r=1,l=2].
    # Laurent coefficients in a,b vanish separately in all off-diagonal Grams.
    F = [[(4*k*l+6*r*s,r*int(l==1),r*int(l==2)) for r in range(2) for k in range(3)]
         for s in range(2) for l in range(3)]
    for u,v in combinations(F,2):
        acc = {}
        for (a,b,c),(x,y,z) in zip(u,v):
            acc[y-b,z-c] = add(acc.get((y-b,z-c),nil), power(x-a,0))
        require(all(t == nil for t in acc.values()), "F6 family identity")
    return F


def check_fourier(candidates, F):
    target = (6,)+(0,)*7
    fixed = [[(a,0) for a,_,_ in v] for v in F]
    require(len(candidates) == 48, "Fourier list size")
    for u in candidates:
        require(len(u) == 6 and all(overlap_sq(u,v) == target for v in fixed),
                "common unbiasedness")
    adj = [set() for _ in candidates]
    mu = [set() for _ in candidates]
    for i,j in combinations(range(len(candidates)),2):
        val = overlap_sq(candidates[i], candidates[j])
        require(val != (36,)+(0,)*7, "duplicate projective vector")
        if val == target:
            mu[i].add(j)
            mu[j].add(i)
        if val == nil:
            adj[i].add(j)
            adj[j].add(i)

    def cliques(chosen, avail):
        if len(chosen)==6:
            yield chosen
            return
        for i in sorted(avail):
            yield from cliques(chosen+[i],{j for j in avail & adj[i] if j > i})

    triples = list(cliques([],set(range(len(candidates)))))
    require(len(triples)==16, "Fourier triple count")
    require(sum(map(len,mu)) == 288, "unbiased graph edge count")
    for triple in triples:
        require(not set.intersection(*(mu[i] for i in triple)), "unbiased extension")
    return triples


def fourier_data():
    F = check_F6_family()
    v = list(fourier_candidates())
    triples = check_fourier(v,F)
    return {"status":"OBSTRUCTION", "pair":"I, F6(1,1)", "projective_candidates":v,
            "bases_as_zero_based_indices":triples, "unbiased_edges":144, "common_neighbors_per_basis":0,
            "coefficient_basis":["1","w","w^2","w^3"], "w_polynomial":[1,0,-1,0,1],
            "z_relation":"z + 1/z = w + 1/w - 1",
            "resultant_ascending":check_resultant(), "F6_columns_w_a_b":F}


def torus_relaxation():
    # After fixing basis zero, H_0,H_1,H_2 have entries z_j on the unit circle.
    # Laurent polynomials encode conjugation as inversion. Number variables 1..108.
    def var(t,r,c):
        return 1+36*t+6*r+c

    def cancel(word):
        d = Counter()
        for j in word:
            d[abs(j)] += 1 if j>0 else -1
        return tuple((i,k) for i,k in sorted(d.items()) if k)

    def evaluate(word):
        # Independent uniform row phases times a fixed Fourier matrix in each basis.
        phase = 0
        rows = []
        for j in word:
            h,c = divmod(abs(j)-1,6)
            sign = 1 if j>0 else -1
            phase += 2*sign*(h%6)*c
            rows.append(sign*(h+1))
        return cancel(rows), phase % 12

    H = []
    for t in range(3):
        for a,b in combinations(range(6),2):
            H.append([[-var(t,r,a),var(t,r,b)] for r in range(6)])
    for eq in H:
        total = nil
        for w in eq:
            charge,phase = evaluate(w)
            require(not charge,"orthogonality phase")
            total = add(total,power(phase,0))
        require(total == nil, "orthogonality ideal")
    B = []
    for t,u in combinations(range(3),2):
        for a,b in product(range(6), repeat=2):
            v = [[-var(t,r,a),var(u,r,b)] for r in range(6)]
            # |sum v|^2-6, with the six unit diagonal terms cancelled.
            B.append([v[i]+[-j for j in v[k]] for i in range(6) for k in range(6) if i!=k])
    for eq in B:
        require(all(evaluate(w)[0] for w in eq),"nonzero expected unbiasedness residual")
    # Characters of independent row phases are orthonormal. Equal row charges
    # produce rank-one Gram blocks with factors w^phase. Enumerate all blocks.
    letters = list(range(-108,0))+list(range(1,109))
    blocks = Counter()
    for degree in range(3):
        for w in combinations_with_replacement(letters,degree):
            if len(w)==2 and sum(w)==0:
                continue
            charge,phase = evaluate(w)
            require(mul(power(phase,0),power(-phase,0)) == one,"PSD factor")
            blocks[charge] += 1
    return {"status":"OBSTRUCTION", "scope":"Degree-four relaxation feasible, unfixed C6 quartet",
            "matrix_size":sum(blocks.values()), "rank":len(blocks),
            "block_histogram":{str(k):v for k,v in sorted(Counter(blocks.values()).items())},
            "encoding":"Each word is a product. Negative indices mean conjugation. Sum words to zero.",
            "indexing":"1 + 36*t + 6*r + c, zero-based t,r,c. Unit circle constraints implicit.",
            "orthogonal":H,"unbiased":B}


# An integer SOS for the unrestricted exclusion of seven bases in C^6.
# Mixed character moments as in arXiv:2611.19809. The certificate here uses
# eight auxiliary equations of order at most six. No seven-row relations.
ZERO = (0,)*6
CONST = ((),())
IND = tuple(range(6))


def order(a):
    return sum(x for x in a if x>0)


def add_scaled(dst, src, scale):
    for k,z in src.items():
        v = dst.get(k,0) + z*scale
        if v:
            dst[k] = v
        else:
            dst.pop(k,None)


@cache
def injective_key(A):
    # Ordered reference and other basis sampled uniformly without replacement.
    # The real part is invariant under transpose, inversion and row/column relabeling.
    if not A:
        return ()
    B = tuple(t for t in zip(*A) if any(t))
    if not B:
        return ()
    if len(A)<len(B) or any(not any(t) for t in A):
        return injective_key(B)
    options = []
    for source in (B,A) if len(B)==len(A) else (B,):
        for p in permutations(source):
            rows = tuple(sorted(zip(*p)))
            options.extend((rows,tuple(map(neg,reversed(rows)))))
    return min(options)


@cache
def injective(A):
    # Distinct row and column indices. Sum a degree-one row over six
    # choices. The total vanishes, so subtract already occupied choices.
    for T in [A,tuple(zip(*A))]:
        require(len(T)<=6 and all(sum(v)==0 for v in T), "injective balance")
    for T in [A,tuple(zip(*A))]:
        for i,v in enumerate(T):
            if order(v)!=1:
                continue
            out = {}
            for j,w in enumerate(T):
                if j==i:
                    continue
                b = list(T)
                b[j] = add(v,w)
                del b[i]
                add_scaled(out,injective(injective_key(tuple(b))),Q(-1,7-len(T)))
            return out
    return {((),A):Q(1)}


def expand_single(A):
    # Independent column indices. Split by equality pattern then use injections.
    n = len(A[0])
    require(n in (2,3), "single-label arity")
    out = {}
    if n==2:
        cases = [(A,Q(5,6)),((),Q(1,6))]
    else:
        cases = [(A,Q(20,36)),((),Q(1,36))]
        for v in zip(*A):
            cases.append((tuple((x,-x) for x in v),Q(5,36)))
    for T,q in cases:
        add_scaled(out,injective(injective_key(T)),q)
    return out


@cache
def mixed_key(labels,*cols):
    # M is the real expected product of normalized character sums g_s(a).
    # Columns with zero charge contribute one. Row permutations are random.
    active = [i for i,a in enumerate(cols) if any(a)]
    if not active:
        return CONST
    choices = []
    for idx in permutations(active):
        s = [labels[i] for i in idx]
        pattern = tuple(s.index(x) for x in s)
        T = tuple(zip(*(cols[i] for i in idx)))
        choices.append((pattern,min(tuple(sorted(T)),tuple(sorted(map(neg,T))))))
    return min(choices)


@cache
def reduced(key):
    t,A = key
    cols = tuple(zip(*A))
    require(all(sum(a)==0 for a in cols+A), "mixed balance")
    if any(order(v)==1 for v in cols):
        return {}
    if t and not any(t):
        return expand_single(A)
    # Completeness gives sum_s g_s(v)=0 at order two. Average an unused
    # label among 6-(number of other labels) choices.
    for i,v in enumerate(cols):
        if order(v)==2 and t.count(t[i])==1:
            out = {}
            for j in sorted(set(t)-{t[i]}):
                alt = t[:i]+(j,)+t[i+1:]
                add_scaled(out,reduced(mixed_key(alt,*cols)),Q(-1,7-len(set(t))))
            return out
    return {key:Q(1)}


def priority(k):
    return len(set(k[0])), sum(order(v) for v in zip(*k[1])), k


def equations():
    # Shifts of charges a,b by e_i-e_j and e_j-e_i.
    # Fixed i gives column orthogonality within one matrix. Summing over
    # i != j gives the unbiasedness equation between different matrices.
    seeds = [
        ((-3,0,0,0,0,3), ZERO,0), ((-3,0,0,0,1,2),ZERO,0),
        ((-2,-1,0,0,1,2),ZERO,0), ((-2,0,0,0,0,2),(0,0,0,0,2,-2),0),
        ((1,0,0,0,-1,0),(1,0,0,0,1,-2),5),
        ((-2,0,0,0,0,2),ZERO,-1), ((-2,0,0,0,1,1),ZERO,-1),
        ((-1,-1,0,0,1,1),ZERO,-1)]
    pivots = {}
    for a,c,fixed in seeds:
        b = neg(add(a,c))
        eq = {}
        if fixed >= 0:
            s = (0,0,1)
            add_scaled(eq,reduced(mixed_key(s,ZERO,neg(c),c)),-1)
            pairs = [(fixed,j) for j in IND]
        else:
            s = (0,1,0)
            pairs = permutations(IND,2)
        for i,j in pairs:
            u = tuple(int(k==i)-int(k==j) for k in IND)
            T = (add(a,u),add(b,neg(u)),c)
            require(sum(map(order,T))<=6, "auxiliary order")
            add_scaled(eq,reduced(mixed_key(s,*T)),1)
        while eq:
            k = max(eq,key=priority)
            if k in pivots:
                add_scaled(eq,pivots[k],-eq[k])
            else:
                pivots[k] = {key:z/eq[k] for key,z in eq.items()}
                break
    require(len(pivots)==8 and CONST not in pivots, "auxiliary rank")
    return pivots


def positive(triangle,n):
    # Fraction-free symmetric elimination. Consecutive leading minors
    # certify the signs of all LDL^T pivots.
    require(len(triangle)*2 == n*(n+1) and all(type(k) is int for k in triangle),
            "SOS triangle")
    def index(i,j):
        return max(i,j)*(max(i,j)+1)//2 + min(i,j)
    B = [[triangle[index(i,j)] for j in range(n)] for i in range(n)]
    prev = 1
    for k in range(n):
        u = B[k][k]
        require(u>0, "nonpositive SOS pivot")
        for i in range(k+1,n):
            for j in range(k+1,n):
                v = B[i][j]*u - B[i][k]*B[k][j]
                q,r = divmod(v,prev)
                require(r==0, "fraction-free division")
                B[i][j] = q
        prev = u


@cache
def group(cells):
    moves = []
    for blocks in product(*(permutations(row) for row in cells)):
        p = [0]*6
        for src,dst in zip(cells,blocks):
            for i,j in zip(src,dst):
                p[i] = j
        parity = sum(p[i]>p[j] for i,j in combinations(IND,2))
        moves.append((tuple(p),(-1)**parity))
    return moves


@cache
def test_poly(rows,sign,v):
    # Young symmetrization and charge reversal. Any such linear
    # combinations of the test functions are legitimate Gram vectors.
    columns = tuple(tuple(r[j] for r in rows if len(r)>j) for j in range(len(rows[0])))
    h = Counter()
    for p,s in group(columns):
        a = tuple(v[i] for i in p)
        for q,_ in group(rows):
            b = tuple(a[i] for i in q)
            h[b] += s
            h[neg(b)] += sign*s
    d = gcd(*h.values())
    require(d>0, "empty test polynomial")
    return {k:w//d for k,w in h.items() if w}


@cache
def pattern(a):
    return tuple(tuple(i for i in IND if a[i]==t) for t in sorted(set(a)))


@cache
def canonical_right(cells,b):
    return tuple(z for cell in cells for z in sorted(b[i] for i in cell))


@cache
def gram_key(s,t,a,b):
    # For test t=0 take g_0(a) z^(-a), for t=1 replace g_0 by
    # the mean of g_1,...,g_5. Here z is a uniform column of H_0.
    cols = (a,neg(b),add(b,neg(a)))
    if s*t:
        return ((mixed_key((1,1,0),*cols),1),(mixed_key((1,2,0),*cols),4))
    return ((mixed_key((s,t,0),*cols),5),)


def accumulate(total,block):
    shape,sign,L,z = block
    require(all(type(x) is int and x>0 for x in shape) and sum(shape)==6
            and shape==sorted(shape,reverse=True) and sign in (-1,1), "SOS shape")
    n = len(L)
    positive(z,n)
    rows = tuple(tuple(range(sum(shape[:i]),sum(shape[:i+1]))) for i in range(len(shape)))
    basis = []
    for i,(s,v) in enumerate(L):
        require(s in (0,1) and len(v)==6 and all(type(x) is int for x in v)
                and sum(v)==0 and order(v)<=3, "test charge")
        poly = test_poly(rows,sign,tuple(v))
        basis.append((s,poly))
        # The right factor is invariant under all permutations within
        # tableau rows. Group left coefficients by these orbits.
        folded = Counter()
        for a,u in poly.items():
            reduced_a = tuple(x for r in rows for x in sorted(a[k] for k in r))
            folded[reduced_a] += u
        for j,(t,right) in enumerate(basis):
            factor = z[i*(i+1)//2+j]*(1+(i!=j))
            if not factor:
                continue
            for a,u in folded.items():
                cells = pattern(a)
                av = tuple(sorted(a))
                for b,w in right.items():
                    keys = gram_key(s,t,av,canonical_right(cells,b))
                    for key,mult in keys:
                        total[key] += factor*u*w*mult


def check_sos(cert):
    require(set(cert)=={"blocks","f","l1","upper"}, "SOS schema")
    total = Counter()
    for block in cert["blocks"]:
        accumulate(total,block)
    expr = {}
    for k,x in total.items():
        add_scaled(expr,reduced(k),x)
    for k,row in sorted(equations().items(),key=lambda kv:priority(kv[0]),reverse=True):
        if k in expr:
            add_scaled(expr,row,-expr[k])
    f = expr.pop(CONST,Q(0))
    l1 = sum(abs(v) for v in expr.values())
    require(f + l1 < 0, "no strict SOS contradiction")
    require((str(f),str(l1),str(f+l1)) == (cert["f"],cert["l1"],cert["upper"]),
            "SOS exact residual")
    return {"status":"OBSTRUCTION", "scope":"No seven complex MUBs in dimension six",
            "blocks":len(cert["blocks"]), "positive_pivots":sum(len(b[2]) for b in cert["blocks"]),
            "auxiliary_equations":8, "max_auxiliary_order":6, "remaining_moments":len(expr),
            "constant":str(f),"absolute_sum":str(l1),"upper":str(f+l1)}


# The matrix data are input witnesses. Pin the distributed file in addition to
# checking the mathematical proof. Every other artifact is regenerated in full.
SOS_HASH = "24ffea25c98af9710ad9de968a45c9afe1fbb6c57a6310da609d2ddf85f002c3"


def load_sos(raw):
    require(sha256(raw).hexdigest()==SOS_HASH, "modified SOS witness")
    return json.loads(raw)


def compare(actual,expected):
    require(actual==expected, "modified MUB artifact")


def reject(f,*args):
    try:
        f(*args)
    except Invalid:
        return 1
    raise RuntimeError("negative test accepted")


def mutations(cert, files):
    n = 0
    for d in range(4,49,4):
        bases = real_bases(d)
        bases[0][0][0] *= -1
        n += reject(check_real,d,bases)
        if len(bases)>1:
            bases = real_bases(d)
            bases[1] = bases[0]
            n += reject(check_real,d,bases)
    F = check_F6_family()
    for i in range(48):
        C = list(fourier_candidates())
        a,b = C[i][0]
        C[i] = ((a+1,b),)+C[i][1:]
        n += reject(check_fourier,C,F)
    for _,_,L,z in cert["blocks"]:
        for k in range(len(L)):
            wrong = z[:]
            wrong[k*(k+1)//2+k] = -1
            n += reject(positive,wrong,len(L))
    broken = cert.copy()
    broken["blocks"] = []
    n += reject(check_sos,broken)
    raw = (ROOT/"mub_sos.json").read_bytes()
    n += reject(load_sos,raw.replace(b'"f"',b'"x"',1))
    for expected in files.values():
        k = next(i for i,x in enumerate(expected) if chr(x).isdigit())
        n += reject(compare,expected[:k]+bytes([expected[k]^1])+expected[k+1:],expected)
    return n


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mutations",action="store_true")
    parser.add_argument("--generate",action="store_true",help="refresh tables from the SOS witness")
    args = parser.parse_args()
    cert = load_sos((ROOT/"mub_sos.json").read_bytes())
    summary = check_sos(cert)
    bases,table = real_data()
    files = {"mub_real.json":encode(bases), "mub_real.csv":table,
             "mub_fourier.json":encode(fourier_data()),
             "mub_relaxation.json":json.dumps(torus_relaxation(),separators=(",",":"))+"\n",
             "mub_bounds.json":encode(summary)}
    files = {k:s.encode("utf-8") for k,s in files.items()}
    for name,expected in files.items():
        if args.generate:
            (ROOT/name).write_bytes(expected)
        compare((ROOT/name).read_bytes(),expected)
    print("MUB PASS | 12 sharp real dimensions | 48 Fourier vectors | 16 unextendible triples"
          " | C6 order-6 auxiliary equations exclude seven bases")
    if args.mutations:
        print("MUB mutations rejected",mutations(cert,files))


if __name__=="__main__":
    main()
