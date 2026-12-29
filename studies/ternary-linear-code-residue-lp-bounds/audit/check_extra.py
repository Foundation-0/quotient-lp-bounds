"""Extra audit. Uses only pinned inputs and the finite PG(4,3) cap lemma.

This is an independent cross-check of all residual and primal proof
edges, including the few rank-one cases that require *longer* lengths.
The finite cap lemma is separately checked by the main verifier.
"""
import gzip
import hashlib
import json
import re
from fractions import Fraction
from functools import lru_cache
from math import comb
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DIR = ROOT/'certificates'


def check(ok, why):
    if not ok:
        raise ValueError(why)


def load(name):
    return json.loads((DIR/(name+'.json')).read_bytes())


@lru_cache(4)
def K(n):
    # [z^i] (1+2z)^(n-j) (1-z)^j. Increase j by clearing 1+2z.
    rows = [[comb(n, i)*2**i for i in range(n+1)]]
    for j in range(n):
        prev, curr = rows[-1], [1]
        for i in range(1, n+1):
            curr.append(prev[i]-prev[i-1]-2*curr[-1])
        rows.append(curr)
    return rows


def distributions(m):
    # Include every diagonal form even when the ambient space might
    # exclude a radical of that dimension.
    hists = {(1, 0, 0)}
    for r in range(m+1):
        for h in hists:
            yield r, tuple(3**(m-r)*t for t in h)
        hists = {tuple(h[t] + 2*h[t-b] for t in range(3))
                 for h in hists for b in (1, 2)}


def packing(n, i, d):
    # For a fixed Ge, weight-i errors form a distance-d code. Count
    # pairs (error, signed nonzero position) and delete that position.
    if 2*i < d:
        return 1
    return (2*n*packing(n-1, i-1, d))//i


def cap(n, i, d, r, johnson):
    check(1 <= i < d and (johnson or 2*i < d), 'twist order')
    s = min(comb(n, i)*2**i, (3**r-1)*packing(n, i, d))
    if (r+1)*i < d:
        # Errors with Ge in im H span dimension at most r. Respectively
        # use the support of a basis or its systematic coordinates.
        via_support = comb(r*i, i)*2**i
        via_systematic = sum(comb(r, j)*2**j for j in range(1, i+1))
        s = min(s, via_systematic if johnson else via_support)
    return s


def twist(n, k, d, rays, johnson=False):
    # For the underlying dot-product counting argument see check_fourier.py.
    for p, w, extra, val in rays:
        check(len(p) == 3 and len(w) == d-1 and val > 0, 'ray dimensions')
        for i, a, u, c in extra:
            check(0 < i < d and 0 <= a < 3 and abs(u) == 1 and c > 0, 'twist sign')
        for j, row in enumerate(K(n)):
            poly = p[j%3] + sum(z*b for z, b in zip(w, row[1:]))
            poly += sum(c*u*(3*(j%3 == a)-1)*row[i] for i, a, u, c in extra)
            check(poly == val if not j else poly >= 0, ('twist polynomial', n, k, d, j))
    sep = []
    for r, R in distributions(n-k):
        def gap(ray):
            p, w, extra, val = ray
            upper = sum(a*b for a, b in zip(p, R))
            for i, a, u, c in extra:
                upper += c*cap(n, i, d, r, johnson)*max(u*(3*t-sum(R)) for t in R)
            return Fraction(val-upper, val)
        sep.append(max(map(gap, rays)))
    check(min(sep) > 0, ('twisted moment gap', n, k, d))
    return min(sep)


def residual(n, k, d, ex, completed):
    check(len(set(ex)) == len(ex), 'duplicate exclusion')
    for w in ex:
        check(d <= w <= n and 2*w < 3*d and k >= 2, 'invalid residual')
        m, h, f = n-w, k-1, (3*d-2*w+2)//3
        if m < sum((f-1)//(3**j)+1 for j in range(h)):
            continue
        if 3**h * sum(comb(m, j)*2**j for j in range((f-1)//2+1)) > 3**m:
            continue
        if m >= 21 and m-h <= 5 and f >= 4:
            continue  # PG(4,3) cap lemma
        check((m, h, f) in completed, ('missing edge', n, k, d, w, m, h, f))


def lp(n, k, d, ex, sol):
    total, den, a, ad, v = sol
    check(den > 0 and ad > 0 and all(t >= 0 for t in v.values()), 'ordinary dual sign')
    check(all(1 <= int(i) <= n for i in v), 'ordinary degree')
    check(all(d <= int(i) <= n and t >= 0 and (not t or int(i) not in ex)
              for i, t in a.items()), 'ordinary primal support')
    for j, row in enumerate(K(n)):
        value = den + sum(t*row[int(i)] for i, t in v.items())
        if j == 0:
            check(value == total, 'ordinary zero')
        if j >= d and j not in ex:
            check(value <= 0, ('ordinary sign', n, k, d, j))
        check(ad*K(n)[0][j] + sum(t*K(n)[int(i)][j] for i, t in a.items()) >= 0,
              'ordinary transform')
    check(ad*total == den*(ad + sum(a.values())), 'ordinary LP equality')
    return Fraction(3**k*den-total, den)


def primal(n, k, d, ex, b, how, rays, completed):
    residual(n, k, d, ex, completed)
    check(b == 0 and how in {'primal', 'extend'}, 'primal mode')
    for p, w, val in rays:
        check(len(p) == 3 and all(t <= 0 and 1 <= int(i) <= n for i, t in w.items()),
              'primal signs')
        for j, row in enumerate(K(n)):
            v = p[j%3] + sum(t*row[int(i)] for i, t in w.items())
            if j == 0:
                check(v == val, 'primal P(0)')
            elif j >= d and j not in ex:
                check(v >= 0, ('primal value', n, k, d, j))
    exceptional = []
    for r, R in distributions(k):
        if any(val > sum(t*x for t, x in zip(R, p)) for p, w, val in rays):
            continue
        # A rank-one form with nonzero value d mod 3 is d*l^2. Every
        # weight-d word has l != 0. Appending l gives distance >=d+1.
        check(how == 'extend' and r == 1 and d%3 != 0 and R[d%3] == 2*3**(k-1)
              and (n+1, k, d+1) in completed, ('uncovered', n, k, d, r, R))
        exceptional.append((n+1, k, d+1))
    check(len(exceptional) == int(how == 'extend'), 'extension count')
    return exceptional


def main():
    completed = set()
    for n, k, d, kind, ex, z in load('dependencies'):
        residual(n, k, d, ex, completed)
        if kind == 'lp':
            check(lp(n, k, d, ex, z) > 0, 'dependency strictness')
        else:
            check(kind == 'four' and not ex, 'dependency type')
            g = twist(n, k, d, z)
            if (n, k, d) == (31, 24, 5):
                print('Auxiliary', n, k, d, 'normalized margin', g)
        completed.add((n, k, d))
    print(len(completed), 'ordered nonexistence dependencies checked')
    residuals = load('residual')
    wanted = {(n, k, d) for n, k, d, ex, z in residuals if z is None}
    reused = {}
    with gzip.open(DIR/'frontier.jsonl.gz') as f:
        for line in f:
            n, k, d, z = json.loads(line)
            if (n, k, d) in wanted:
                reused[n, k, d] = z
    strict = 0
    for n, k, d, ex, z in residuals:
        residual(n, k, d, ex, completed)
        strict += lp(n, k, d, ex, z or reused[n, k, d]) > 0
    print(len(residuals), 'residual LP optima checked,', strict, 'strict')
    raw = (ROOT/'prior_art/grassl/gf3.html').read_bytes()
    check(hashlib.sha256(raw).hexdigest() ==
          '1e7bdb0dff6e02516a19c7800ce9001aa1425b48e91ee9b29af8661089568dd5', 'table')
    table = {}
    for n, k, v in re.findall(rb'title="n=(\d+), k=(\d+)"[^>]*>([\d-]+)</A>', raw):
        table[int(n), int(k)] = [int(v.split(b'-')[i]) for i in (0, -1)]
    extensions = 0
    for n, k, d, ex, b, how, rays in load('primal'):
        edges = primal(n, k, d, ex, b, how, rays, completed)
        extensions += len(edges)
        lo, hi = [max(i for i in range(1, n+1) if table[n, i][j] >= d) for j in (0, 1)]
        check(lo < k <= hi, 'Grassl comparison')
        print('Primal', n, k, d, 'extension', edges, 'table', lo, hi, 'upper', k-1,
              'matches lower' if k-1 == lo else '')
    for row in load('johnson'):
        n, k, d = row['n'], row['k'], row['d']
        g = twist(n, k, d, row['rays'], johnson=True)
        print('Johnson', n, k, d, 'normalized margin', g)
    print('PASS', len(load('primal')), 'primal,', extensions, 'extensions,',
          len(load('johnson')), 'Johnson. Uses the separately checked PG(4,3) cap lemma.')


if __name__ == '__main__':
    main()
