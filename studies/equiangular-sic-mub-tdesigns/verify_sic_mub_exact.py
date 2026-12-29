#!/usr/bin/env python3
"""Exact WH certificates in integral towers. All coefficient arrays are ascending.
Uses only the standard library. See the companion report for the norm argument.
"""
import argparse
import copy
import hashlib
import json
import math
import os
from pathlib import Path
import subprocess
import sys
from fractions import Fraction as Q
from functools import cache

os.environ["CUDA_VISIBLE_DEVICES"] = ""
BASE = Path(__file__).resolve().parent
DATA = BASE / "results"
DIMS = (*range(2, 17), 19, 24, 28, 35, 48)


def check(ok, why):
    if not ok:
        raise ValueError(why)


@cache
def prime(p):
    return p >= 2 and all(p % j for j in range(2, math.isqrt(p)+1))


def remainder(a, b, p):
    a = [x % p for x in a]
    inv = pow(b[-1], -1, p)
    while len(a) >= len(b):
        r = a[-1]*inv
        for i in range(1, len(b)+1):
            a[-i] = (a[-i]-r*b[-i]) % p
        a.pop()
    while a and not a[-1]:
        a.pop()
    return a


def irreducible(f, p):
    """No factor of degree at most floor(n/2) in the residue field."""
    def product(a, b):
        v = [0]*(len(a)+len(b))
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                v[i+j] += x*y
        return remainder(v, f, p)
    t = [0, 1]
    for _ in range((len(f)-1)//2):
        r = [1]
        for bit in bin(p)[2:]:
            r = product(r, r)
            if bit == '1':
                r = product(r, t)
        t = r
        b = t + [0]*max(0, 2-len(t))
        b[1] -= 1
        a, b = f, remainder(b, f, p)
        while b:
            a, b = b, remainder(a, b, p)
        check(len(a) == 1, "reducible residue")


def term(row, basis):
    return sum(c*basis[k] for k, c in row)


def extend(base, x, m, mod):
    out = base[:]
    width = len(base)
    for _ in range(m-1):
        out.extend([a*x % mod for a in out[-width:]])
    return out


def evaluate(f, x):
    y, dy = 1, 0
    for a in reversed(f):
        y, dy = y*x-a, dy*x+y
    return y, dy


def prove_tower(c):
    R, D = c['relations'], c['degree']
    check(len(R) == len(c['irreducible']) == len(c['names']) == len(c['conjugation']), "tower length")
    houses, signs, radii = [1], [1], []
    for i, (f, (p, path), s) in enumerate(zip(R, c['irreducible'], c['conjugation'])):
        m = len(f)
        check(m >= 2 and s in (-1, 1) and prime(p) and len(path) == i, "extension")
        base = [1]
        for r, x in zip(R, path):
            val, der = evaluate([term(row, base) for row in r], x)
            check(val % p == 0 and der % p, "simple residue root")
            base = extend(base, x, len(r), p)
        irreducible([(-term(row, base)) % p for row in f]+[1], p)
        for j, row in enumerate(f):
            check(all(0 <= k < len(houses) and signs[k]*s**j == s**m for k, a in row), "involution")
        coeff = [sum(abs(a)*houses[k] for k, a in row) for row in f]
        B = 1
        while B**m < sum(b*B**j for j, b in enumerate(coeff)):
            B += 1
        radii.append(B)
        houses = [x*B**j for j in range(m) for x in houses]
        signs = [x*s**j for j in range(m) for x in signs]
    check(len(houses) == D, "absolute degree")
    p, paths = c['split'], c['branches']
    check(prime(p) and len(paths) == D and len({tuple(x) for x in paths}) == D, "split prime")
    check(all(len(x) == len(R) and all(0 <= a < p for a in x) for x in paths), "split embeddings")
    return houses, radii


def power_above(p, B):
    m = p
    while m <= B:
        m *= p
    return m


def lift(c, M, branches=None):
    """All embeddings modulo M = p^k. Cache repeated triangular equations."""
    R, p = c['relations'], c['split']
    strides = [math.prod(map(len, R[:i])) for i in range(len(R))]
    def factors(k):
        return tuple((i, k//s % len(r)) for i, (s, r) in enumerate(zip(strides, R)) if k//s % len(r))
    polys = [[[(factors(k), a) for k, a in row] for row in r] for r in R]
    @cache
    def root(i, x, params):
        j = iter(params)
        f = [sum(a*math.prod(next(j)**e for _, e in h) for h, a in row) % M for row in polys[i]]
        y, dy = evaluate(f, x)
        check(y % p == 0 and dy % p, "bad branch")
        m = p
        while m < M:
            m = min(m*m, M)
            y, dy = evaluate([a % m for a in f], x)
            x = (x-y*pow(dy, -1, m)) % m
        return x
    deps = [[i for row in r for h, _ in row for i, e in h] for r in polys]
    out = []
    for path in c['branches'] if branches is None else branches:
        vals = []
        for i, x in enumerate(path):
            vals.append(root(i, x, tuple(vals[k] for k in deps[i])))
        out.append(tuple(vals))
    return out


def monomials(c, point, M):
    base = [1]
    for r, x in zip(c['relations'], point):
        base = extend(base, x, len(r), M)
    return base


def product_tree(xs, M):
    """Multiply linear factors over Z/M. Pack unsigned convolutions without carry."""
    if len(xs) == 1:
        return [(-xs[0]) % M, 1]
    h = len(xs)//2
    a, b = product_tree(xs[:h], M), product_tree(xs[h:], M)
    width = ((h+1).bit_length() + 2*M.bit_length()+7)//8
    def pack(t):
        return int.from_bytes(b''.join(x.to_bytes(width, 'little') for x in t), 'little')
    raw = (pack(a)*pack(b)).to_bytes(width*(len(xs)+1), 'little')
    return [int.from_bytes(raw[i:i+width], 'little') % M for i in range(0, len(raw), width)]


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def minpoly(c, radii):
    """An absolute primitive element, via exact Vieta bounds and split lifting."""
    w, D, p = c['primitive'], c['degree'], c['split']
    check(len(w) == len(radii), "primitive element")
    B = dot(list(map(abs, w)), radii)
    M = power_above(p, 2*(B+1)**D)
    roots = [dot(w, pt) % M for pt in lift(c, M)]
    check(len(set(roots)) == D, "primitive element separation")
    return [x if x <= M//2 else x-M for x in product_tree(roots, M)]


def interval_product(x, y):
    v = [a*b for a in x for b in y]
    return min(v), max(v)


def real_place(c):
    """IVT, one equation at a time. Imaginary generators equal i times a real root."""
    scale, boxes = c['real_place']
    check(scale > 0 and len(boxes) == len(c['names']), "place dimensions")
    mon = [((Q(1), Q(1)), 0)]
    for r, s, (l, h) in zip(c['relations'], c['conjugation'], boxes):
        check(0 < l < h, "positive branch")
        lo, hi = Q(l, scale), Q(h, scale)
        j = int(s < 0)
        def interval(x):
            m = len(r)
            L = U = x**m
            for n, row in enumerate(r):
                for k, a in row:
                    z, e = mon[k]
                    e += (n-m)*j
                    check(e % 2 == 0, "complex coefficient at real place")
                    q = (-a if e % 4 == 0 else a)*x**n
                    L += min(q*z[0], q*z[1])
                    U += max(q*z[0], q*z[1])
            return L, U
        u, v = interval(lo), interval(hi)
        check(u[1] < 0 < v[0] or v[1] < 0 < u[0], "root brackets")
        mon = [(interval_product(z, (lo**n, hi**n)), e+n*j)
               for n in range(len(r)) for z, e in mon]


def sparse(row):
    return [(j, a) for j, a in enumerate(row) if a]


def polynomial_bound(c, H):
    """Sufficient common modulus for automorphisms and the WH equalities."""
    d = c['d']
    B = max(dot(list(map(abs, v)), H) for v in c['vector'][1])
    bound = (d+2)*(d*B*B)**2
    for g in c['generators']:
        den = math.lcm(*(q for q, row in g))
        check(den % c['split'] != 0, "automorphism denominator")
        height = [sum(abs(a)*H[k] for k, a in row)*(den//q) for q, row in g]
        mon = [(1, 0)]
        for r, h in zip(c['relations'], height):
            m = len(r)
            e = max([m]+[mon[k][1]+j for j, row in enumerate(r) for k, a in row])
            bound = max(bound, h**m*den**(e-m)+sum(
                abs(a)*mon[k][0]*h**j*den**(e-mon[k][1]-j)
                for j, row in enumerate(r) for k, a in row))
            mon = [(z*h**j, t+j) for j in range(m) for z, t in mon]
    return bound


def sparse_value(c, row, point, M):
    stride = 1
    powers = []
    for r, x in zip(c['relations'], point):
        powers.append((stride, len(r), x))
        stride *= len(r)
    return sum(a*math.prod(pow(x, k//s % m, M) for s, m, x in powers)
               for k, a in row) % M


def check_phase(c, H):
    d, p = c['d'], c['split']
    q, (vec,) = c['tau']
    order = d if d % 2 else 2*d
    B = dot(list(map(abs, vec)), H)
    M = power_above(p, max(B**order + q**order, B*B+q*q))
    row = sparse(vec)
    inv = pow(q, -1, M)
    values = {tuple(x % p for x in pt): sparse_value(c, row, pt, M)*inv % M for pt in lift(c, M)}
    for path, z in values.items():
        other = tuple(s*x % p for x, s in zip(path, c['conjugation']))
        check(pow(z, order, M) == 1 and z*values[other] % M == 1, "phase equation")
        check(len({pow(z, j, p) for j in range(order)}) == order, "phase order")


def automorphisms(c, points, bases, M):
    """Evaluate the proposed generator maps on every branch, proving all relations."""
    p, D, d = c['split'], c['degree'], c['d']
    index = {pt:i for i, pt in enumerate(points)}
    perms = []
    for g in c['generators']:
        rows = [(pow(q, -1, M), row) for q, row in g]
        perm = tuple(index.get(tuple(term(row, b)*u % M for u, row in rows)) for b in bases)
        check(set(perm) == set(range(D)), "invalid field automorphism")
        if d > 3:
            check(points[0][0] == points[perm[0]][0], "quadratic base")
        elif d == 2:
            check((math.prod(points[0])-math.prod(points[perm[0]])) % M == 0, "imaginary base")
        for f in perms:
            check(all(f[perm[i]] == perm[f[i]] for i in range(D)), "noncommuting")
        perms.append(perm)
    # A single embedding determines a field map. Transitivity on the fiber proves fullness.
    group = {0:tuple(range(D))}
    todo = [0]
    while todo:
        h = group[todo.pop()]
        for g in perms:
            x = g[h[0]]
            if x not in group:
                group[x] = tuple(g[i] for i in h)
                todo.append(x)
    check(len(group)*(1 if d == 3 else 2) == D, "relative Galois group size")
    return group


def cyclic_factors(group, kernel):
    """Recover elementary prime-power factors of an abelian quotient by torsion counts."""
    N = len(group)//len(kernel)
    result = []
    for p in range(2, N+1):
        if N % p or not prime(p):
            continue
        reps = list(group)
        ranks = []
        while True:
            reps = [iterate(group[x], p) for x in reps]
            n = sum(x in kernel for x in reps)//len(kernel)
            e = 0
            while n % p == 0:
                n //= p
                e += 1
            rank = e-sum(ranks)
            if rank == 0:
                break
            ranks.append(rank)
        for j, (a, b) in enumerate(zip(ranks, ranks[1:]+[0])):
            result.extend([p**(j+1)]*(a-b))
    check(math.prod(result) == N, "abelian invariants")
    return result


def iterate(g, n):
    i = 0
    for _ in range(n):
        i = g[i]
    return i


def orbit_checks(c, bases, points, M, group):
    d, p = c['d'], c['split']
    L = d if d % 2 else 2*d
    a, b, g, u, v = c['zauner']
    check((a*(a+1)+b*g+1) % L == 0 and (a%d,b%d,g%d) != (1,0,0), "Zauner matrix")
    # D_(x,y) = tau^(xy) X^x Z^y. Use unreduced labels in the phase.
    indices = [(x, y) for x in range(d) for y in range(d)]
    links = []
    for x, y in indices:
        r, s = a*x+b*y, g*x-(1+a)*y
        links.append((r%d*d+s%d, (r*s-x*y-2*(u*x+v*y)) % L,
                      (-x)%d*d+(-y)%d, (2*x*y) % L))
    q, (tr,) = c['tau']
    inv = pow(q, -1, M)
    phase_row = sparse(tr)
    vectors = [sparse(w) for w in c['vector'][1]]
    rows = [tuple(term(w, base) % M for w in vectors) for base in bases]
    relabel = {pt:i for i, pt in enumerate(points)}
    @cache
    def characters(tau):
        powers = [pow(tau, k, M) for k in range(L)]
        dft = [[powers[(2*j*y) % L] for j in range(d)] for y in range(d)]
        return powers, dft
    # The value at each branch is a full ordered list, in units of the squared norm.
    values, taus, triples = [], [], []
    for pt, base, z in zip(points, bases, rows):
        star = tuple(x*s % M for x, s in zip(pt, c['conjugation']))
        w = rows[relabel[star]]
        tau = term(phase_row, base)*inv % M
        powers, dft = characters(tau)
        U = []
        for x in range(d):
            coeff = [(t*r) % M for t, r in zip(z, w[x:]+w[:x])]
            U.extend(dot(row, coeff) % M for row in dft)
        norm = U[0]
        check(norm % p != 0, "vanishing norm")
        target = norm**2 % M
        for t, (j, e, k, f) in enumerate(links):
            check((U[j]*powers[e]-U[t]) % M == 0, "order-three symmetry")
            if t:
                check(((d+1)*U[t]*U[k]*powers[f]-target) % M == 0, "WH modulus")
        invnorm = pow(norm, -1, M)
        overlaps = tuple(x*invnorm % M * powers[i*j % L] % M for x, (i,j) in zip(U, indices))
        values.append(overlaps)
        taus.append(tau)
        # Tr(P_0 P_(1,0) P_(0,1)) = A_(1,0) A_(-1,1) A_(0,-1) tau.
        triples.append(U[d]*U[d*(d-1)+1]*U[d-1]*invnorm**3 % M)
    kernel = {x for x, perm in group.items() if values[x] == values[0]
              and all(values[i] == values[j] for i, j in enumerate(perm))}
    with_tau = {x for x in kernel if taus[x] == taus[0]}
    check(len(with_tau) == (2 if d == 7 and a == 2 else 1), "field including tau")
    return cyclic_factors(group, {0}), cyclic_factors(group, kernel), triples


def compute(c):
    H, radii = prove_tower(c)
    real_place(c)
    check_phase(c, H)
    d, D = c['d'], c['degree']
    q, V = c['vector']
    check(q > 0 and len(V) == d and all(len(r) == D for r in V) and len(c['tau'][1][0]) == D, "vector shape")
    # Include the scaled triple-product witness in the common norm bound.
    B = max(dot(list(map(abs, v)), H) for v in V)
    den, trip = c.get('triple', [1, []])
    T = (den+sum(abs(a)*H[k] for k, a in trip))*(d*B*B)**3
    M = power_above(c['split'], max(polynomial_bound(c,H), T))
    points = lift(c, M)
    bases = [monomials(c, pt, M) for pt in points]
    group = automorphisms(c, points, bases, M)
    E, A, triples = orbit_checks(c, bases, points, M, group)
    if 'triple' in c:
        check(den > 0 and all((den*t-term(trip, base)) % M == 0 for t, base in zip(triples, bases)), "Bargmann invariant")
    return E, A, triples, M, points


def lll_first(rows):
    """Small exact LLL, with full Gram-Schmidt recomputation in dimension three."""
    def gs():
        orth, norms, mus = [], [], []
        for r in rows:
            v, mu = list(map(Q, r)), []
            for b, h in zip(orth, norms):
                z = dot(r, b)/h
                mu.append(z)
                v = [x-z*y for x, y in zip(v, b)]
            orth.append(v)
            norms.append(dot(v, v))
            mus.append(mu)
        return norms, mus
    k = 1
    while k < len(rows):
        for j in reversed(range(k)):
            z = round(gs()[1][k][j])
            rows[k] = [x-z*y for x, y in zip(rows[k], rows[j])]
        norm, mu = gs()
        if norm[k] >= (Q(3,4)-mu[k][k-1]**2)*norm[k-1]:
            k += 1
        else:
            rows[k], rows[k-1] = rows[k-1], rows[k]
            k = max(1,k-1)
    return rows[0]


def quartic_check(c, s, X, h):
    """Independent arithmetic in Z[b]/(b^4 + 2b^2 + 1 - 4s) for the two flat SICs."""
    d = c['d']
    f = c['coordinate_minpoly']
    check(f == [1-4*s,0,2,0,1], "coordinate quartic")
    def mul(v,w):
        out = [0]*7
        for i,x in enumerate(v):
            for j,y in enumerate(w):
                out[i+j] += x*y
        for i in (6,5,4):
            out[i-2] -= 2*out[i]
            out[i-4] -= f[0]*out[i]
        return tuple(out[:4])
    def add(rows):
        return tuple(map(sum,zip(*rows)))
    def star(v):
        return v[0],-v[1],v[2],-v[3]
    def times(z,v):
        return tuple(z*x for x in v)
    # a=-(1+b²)/2, v_j = 16(x + Legendre(j) b h), v_0=16.
    def row(sign):
        coeff = [16*X[0]-8*X[1],sign*(16*h[0]-8*h[1]),-8*X[1],-8*sign*h[1]]
        check(all(x.denominator == 1 for x in coeff), "integral scaling")
        return tuple(map(int,coeff))
    vec = [(16,0,0,0)]+[row(1 if pow(j,(d-1)//2,d) == 1 else -1) for j in range(1,d)]
    z = vec[1]
    # U=-z/conj(z) is a root of the reciprocal unit polynomial.
    accum = []
    for k, coeff in enumerate(c['unit_minpoly']):
        v = (coeff,0,0,0)
        for j in range(4):
            v = mul(v,times(-1,z) if j < k else star(z))
        accum.append(v)
    check(add(accum) == (0,0,0,0), "phase-unit equation")
    norm = add(mul(z,star(z)) for z in vec)
    sq = mul(norm,norm)
    for a in range(d):
        row_a = [mul(z,star(vec[(j+a)%d])) for j,z in enumerate(vec)]
        for k in range(d):
            corr = add(mul(star(r),row_a[(j+k)%d]) for j,r in enumerate(row_a))
            check(times(d+1,corr) == times((a==0)+(k==0),sq), "quartic ambiguity identity")


def reconstruction(c):
    """Newton and LLL propose x and y². The tower checks decide correctness."""
    d = c['d']
    s = {7:2, 19:5}[d]
    scale = 10**250
    a = Q(math.isqrt(s*scale**2), scale)
    R = 1/(2+2*a)
    x = {7:Q(-35,100), 19:Q(16,100)}[d]
    for _ in range(12):
        t = 2*x+(d-1)*x*x-R
        f = t*t+4*(1-x)**2*(R-x*x)-(1-R)**2
        df = 4*t*(1+(d-1)*x)-8*(1-x)*(R-x*x)-8*x*(1-x)**2
        x = Q(round(scale*(x-f/df)), scale)
    def guess(z):
        rows = [[int(i==j) for j in range(3)]+[round(y*10**220)]
                for i, y in enumerate([1, a, z])]
        b, e, q, _ = lll_first(rows)
        check(q != 0, "integer relation")
        return (-Q(b,q), -Q(e,q))
    X, Y = guess(x), guess(R-x*x)
    # Check y² = (2a+1)h² and U+1/U = 2-4x²/R in Q(a).
    def mul(v, w):
        b, e = v
        r, t = w
        return b*r+s*e*t, b*t+e*r
    h = (Q(1,2), -Q(1,4)) if d == 7 else (-Q(1,8), Q(1,8))
    quartic_check(c, s, X, h)
    check(Y == mul((1,2),mul(h,h)), "imaginary reconstruction")
    u = mul((8,8),mul(X,X))
    b, e = 2-u[0], -u[1]
    P = [1,-2*b,2+b*b-s*e*e,-2*b,1]
    check(e and P == c['unit_minpoly'], "quartic unit")
    D = c['degree']
    k = math.prod(map(len,c['relations'][:-2]))
    rows = [[0]*D for _ in range(d)]
    rows[0][0] = 8
    for j in range(1,d):
        sign = 1 if pow(j,(d-1)//2,d) == 1 else -1
        rows[j][0:2] = [8*z for z in X]
        rows[j][k:k+2] = [sign*8*z for z in h]
    check(c['vector'] == [8,rows], "reconstructed vector")
    check(c['relations'][-2] == [[[1,-2],[0,-1]],[]] or
          c['relations'][-2] == [[[0,-1],[1,-2]],[]], "imaginary generator")


def verify(c, d, flat=False):
    check(c['tag'] == 'N0' and c['d'] == d, "dimension")
    delta = (d+1)*(d-3)
    if d >= 4:
        ((idx, s),) = c['relations'][0][0]
        check(idx == 0 and c['relations'][0][1:] == [[]] and s > 1 and
              delta % s == 0 and math.isqrt(delta//s)**2 == delta//s, "quadratic base")
    if d == 2:
        check(c['relations'] == [[[[0,3]],[]],[[[0,-1]],[]]], "small base")
    if flat:
        reconstruction(c)
    else:
        _, radii = prove_tower(c)
        check(c['minpoly'] == minpoly(c, radii), "primitive polynomial")
    E, A, _, _, _ = compute(c)
    check(c['galois'] == E and c['overlap_galois'] == A, "Galois factors")


def scalar_fail(x):
    raise ValueError("expected integer, got " + x)


def encode(c):
    return (json.dumps(c, separators=(',',':'))+'\n').encode('ascii')


def load_raw(raw, name):
    check(hashlib.sha256(raw).hexdigest() == PINS[name], "changed certificate " + name)
    c = json.loads(raw, parse_float=scalar_fail, parse_constant=scalar_fail)
    check(encode(c) == raw, "noncanonical JSON")
    return c


PINS = {
    "sic_02.json": "ce2df727d343d90dea4756ef86e5d3da1ef882383004c84fdb521fbdc4bb11b6",
    "sic_03.json": "10bc0be38f89bf6a1059ea2d39e59b4a9adac4aa9cb4ffb8b570e61adca78392",
    "sic_04.json": "ca426c7e3b7ae673d63e510b294487e34926fbe7c72551a55a87779a9126f306",
    "sic_05.json": "db47f3c636e476f65680b09ac17e5b12cd6a0cb808a7945bae0c1915d012bffa",
    "sic_06.json": "2451266f8a88b943395791edc7afaf1b593aef82bfa9390b0c664c03294ebb38",
    "sic_07.json": "05bf626c9ea88c17023ee1687235916a71c40492d7fb0a51338c7d4561435b88",
    "sic_08.json": "4d352a5978d3a26673feea8b82d548b671ae0a87e4424b8cff84b54e08df5dcd",
    "sic_09.json": "2219f7db64865aaba146b6b813520dd172d4315dee630b9688ecb5b0f6dd9d81",
    "sic_10.json": "993f794946f6c857e07d09530ca44b8a2234b2d64c7606622d1cf054883604be",
    "sic_11.json": "a9fec4a7f31c4636956f1b3593ea6216964cbd0ad7da17c534d91db812897114",
    "sic_12.json": "6b7af634a5950900373aceae570bf499091231144735a014d0c3840fb44fd234",
    "sic_13.json": "120b6065ea02930a1b737de9ab4315af60e5e39b20d4784a8868d68d7f899c43",
    "sic_14.json": "f06e54e5a6c81293afaa3cc33b9e86e803a9d1bcc8dfe283d0025c138a6cf84e",
    "sic_15.json": "dbf76b65db60f46e0f1a85932b0dcd0c56b882393166656ba03b85533b56f959",
    "sic_16.json": "f30d9b777fd29453d5776aa4c0baf6c64139fc2a696a3a246f2f1d0d24f5f77c",
    "sic_19.json": "b8e28203cc7bfd889cbfcb247917d4b85585258cf8de015541ed151a36ed70c5",
    "sic_24.json": "578e50259e9c245d37bec71ea7fd11bd5b5221ad627e25dff08d68b9248c94cb",
    "sic_28.json": "06c8eac807fffd1a514308fae8919e1e21d197cfa7d96f291bbd35f902b1a337",
    "sic_35.json": "3573409e4a328d9ee0025caea6b73b7265b073052e3201e641885d3b009d833d",
    "sic_48.json": "7c87a05273edc1826cb74b75064623409bac7d87cd243bd35a45674ab0e562e7",
    "sic_flat_07.json": "1c224bcecddc7289d214738e418a3d121c9779a302380ac5b5cceb169a5ad045",
    "sic_flat_19.json": "b18b304efc22c2a37ed8be213ac8e97ae502895d09267d2e657b14f625df3905",
}


def mutations(records):
    count = 0
    def reject(fn, *args):
        nonlocal count
        try:
            fn(*args)
        except ValueError:
            count += 1
            return
        raise RuntimeError("accepted SIC mutation")
    # Mutate every top-level field of every distributed object, including metadata.
    for name, rec in records.items():
        for field in rec:
            reject(load_raw, encode({**rec, field:None}), name)
    # Bypass byte pins here. Challenge the mathematics with plausible local changes.
    for d in (2, 3, 4, 7, 8, 19):
        original = records[f'sic_{d:02}.json']
        for path in (('minpoly',0), ('degree',), ('conjugation',-1), ('irreducible',0,0),
                     ('branches',0,0), ('real_place',1,0,0), ('tau',1,0,0),
                     ('vector',1,1,0), ('generators',0,0,1,0,1),
                     ('zauner',3), ('triple',1,0,1), ('galois',0)):
            test = copy.deepcopy(original)
            entry = test
            for i in path[:-1]:
                entry = entry[i]
            if path[0] == 'real_place':
                entry[path[-1]] = -1
            else:
                entry[path[-1]] += 1
            reject(verify, test, d)
    for d in (7, 19):
        c = {**records[f'sic_{d:02}.json'], **records[f'sic_flat_{d:02}.json']}
        for field in ('unit_minpoly', 'coordinate_minpoly'):
            test = copy.deepcopy(c)
            test[field][1] -= 1
            reject(verify, test, d, True)
    reject(compare_table, catalog(records).replace(b"N0",b"N1",1), records)
    return count


def catalog(records):
    lines = ['tag,orbit,base_radicand,ambient_degree,split_prime,ambient_group_over_base,overlap_degree_over_base,overlap_group_over_base,symmetry_order,file']
    def factors(v):
        return 'x'.join(map(str,v)) or '1'
    for d in DIMS:
        name = f'sic_{d:02}.json'
        c = records[name]
        s = {2:-3, 3:0}.get(d, c['relations'][0][0][0][1])
        for flat in range(2 if d in (7,19) else 1):
            if flat:
                name = f'sic_flat_{d:02}.json'
            label = str(d)+'-flat' if flat else c['orbit']
            A = records[name]['overlap_galois']
            lines.append(','.join(map(str, ['N0', label, s, c['degree'], c['split'],
                         factors(c['galois']), math.prod(A), factors(A), 3, name])))
    return ('\n'.join(lines)+'\n').encode('ascii')


def compare_table(raw, records):
    check(raw == catalog(records), "SIC table")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--mutations', action='store_true')
    parser.add_argument('--sic-only', action='store_true')
    args = parser.parse_args()
    records = {name:load_raw((DATA/name).read_bytes(),name) for name in PINS}
    for d in DIMS:
        c = records[f'sic_{d:02}.json']
        verify(c, d)
        if d in (7,19):
            verify({**c, **records[f'sic_flat_{d:02}.json']}, d, True)
    compare_table((DATA/"sic_catalogue.csv").read_bytes(),records)
    print("SIC PASS | 20 dimensions | 22 fiducials | 2 Newton/LLL recoveries | "
          "all WH displacements, order-three actions, field degrees and Galois groups", flush=True)
    if args.mutations:
        print("SIC mutations rejected", mutations(records), flush=True)
    if not args.sic_only:
        flags = ['-I', '-B']
        if sys.flags.optimize:
            flags.append('-O')
        if 'error' in sys.warnoptions:
            flags += ['-W', 'error']
        subprocess.run([sys.executable, *flags, str(BASE/'verify_mub_exact.py'),
                        *(['--mutations'] if args.mutations else [])], check=True)


if __name__ == '__main__':
    main()
