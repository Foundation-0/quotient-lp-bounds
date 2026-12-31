"""Integer-only audit of twisted moments, independent of the search.

Take G with rows a basis of D=C^perp, H=GG^t, Q(x)=x^t Hx. For fixed
x, write j=wt(x^t G) and consider e of weight i. N_b counts those with
x^t Ge=b. Then N_1=N_2, N_0-N_1=K_i(j), obtained below by convolution.
The sum over e of 3[Q(x)+x^t Ge=a]-1 is (3[Q(x)=a]-1)*K_i(j).
Instead summing over x first, for Ge outside im H, translation by a
radical vector cycles the three residues with equal frequencies. If
Ge=2Hz, completing the square gives 3R_{a+Q(z)}-3^dim(D), where R is
the histogram of Q. The maximum over residues after multiplying by the
sign u is nonnegative. Hence multiplying this maximum by a bound on the
number of contributing e is valid.

For i<d no nonzero e of weight i satisfies Ge=0, so x^t Ge is uniform
in x. This proves the vanishing of untwisted moments of orders 1..d-1.
"""
import hashlib
import json
import re
from fractions import Fraction
from math import comb
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
TABLE = '1e7bdb0dff6e02516a19c7800ce9001aa1425b48e91ee9b29af8661089568dd5'


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def prior():
    page = (ROOT/'prior_art/grassl/gf3.html').read_bytes()
    require(hashlib.sha256(page).hexdigest() == TABLE, 'table mismatch')
    table = {}
    for n, k, v in re.findall(rb'title="n=(\d+), k=(\d+)"[^>]*>([\d-]+)</A>', page):
        ends = v.split(b'-')
        table[int(n), int(k)] = (int(ends[0]), int(ends[-1]))
    require(len(table) == 243*244//2, 'missing cell')
    return table


def norms(m, k):
    # Diagonal entries of a symmetric form in odd characteristic are
    # 1 or 2 off the radical. Nullity is at most k since rad(D) <= C.
    dist = {(1, 0, 0)}
    for rank in range(m+1):
        for counts in sorted(dist):
            if m-rank <= k:
                R = tuple(x*3**(m-rank) for x in counts)
                require(sum(R) == 3**m, 'norm histogram sum')
                yield rank, R
        dist = {tuple(h[b]+2*h[(b-s)%3] for b in range(3))
                for h in dist for s in (1, 2)}


def difference_rows(n, d):
    # On j nonzero coordinates maintain dot-product counts of 0 and 1
    # at each weight, with the count of 2 equal to the count of 1.
    zero, one = [1] + [0]*(d-1), [0]*d
    for j in range(n+1):
        outside = [comb(n-j, i)*2**i for i in range(d)]
        # Convolve with unrestricted choices in the other n-j places.
        yield [sum((zero[t]-one[t])*outside[i-t] for t in range(i+1))
               for i in range(d)]
        for i in range(d-1, 0, -1):
            zero[i] += 2*one[i-1]
            one[i] += zero[i-1]+one[i-1]


def hits(n, r, i, d):
    # Distinct sphere vectors give distinct nonzero Ge when 2i<d.
    # If (r+1)i<d, r+1 independent contributing errors cannot exist.
    # A dependence of their images would lift to a nonzero C-word
    # of weight <d. A basis therefore covers at most r*i positions.
    require(0 < 2*i < d, 'distance test for injection')
    coordinates = min(n, r*i) if (r+1)*i < d else n
    return min(3**r - 1, 2**i*comb(coordinates, i))


def audit(row, table):
    n, k, d = row['n'], row['k'], row['d']
    m = n-k
    require(0 < d-1 <= m < n, 'invalid dimensions')
    lower, old = [max(t for t in range(1, n+1) if table[n, t][a] >= d)
                  for a in (0, 1)]
    require(lower < k <= old, 'no strict improvement')
    K = list(difference_rows(n, d))
    require(row['rays'], 'missing rays')
    for p, w, extra, val in row['rays']:
        require(all(type(z) is int for z in [*p, *w, val]), 'non-integral ray')
        require(len(p) == 3 and len(w) == d-1 and val > 0, 'invalid ray shape')
        for i, a, u, c in extra:
            require(all(type(z) is int for z in [i, a, u, c]), 'non-integral twist')
            require(0 < 2*i < d and 0 <= a < 3 and abs(u) == 1 and c > 0,
                    'invalid twist')
        for j, vals in enumerate(K):
            P = p[j % 3] + sum(t*b for t, b in zip(w, vals[1:]))
            for i, a, u, c in extra:
                P += (2 if j % 3 == a else -1)*c*u*vals[i]
            require(P == val if j == 0 else P >= 0, f'column violation {n,k,d,j}')
    gaps = []
    for r, R in norms(m, k):
        best = Fraction(0)
        for p, w, extra, val in row['rays']:
            rhs = sum(z*h for z, h in zip(p, R))
            for i, a, u, c in extra:
                sup = max(u*(3*h-3**m) for h in R)
                require(sup >= 0, 'negative maximum')
                rhs += c*hits(n, r, i, d)*sup
            best = max(best, Fraction(val-rhs, val))
        require(best > 0, f'non-strict separation at {n,k,d,r,R}')
        gaps.append(best)
    print(n, k, d, lower, old, k-1, len(gaps), len(row['rays']), min(gaps))
    return len(gaps)


def main():
    table = prior()
    raw = (ROOT/'certificates/fourier.json').read_bytes()
    rows = json.loads(raw)
    require(rows and len({(r['n'], r['d']) for r in rows}) == len(rows), 'case list')
    print('fourier.json sha256', hashlib.sha256(raw).hexdigest())
    print('n k d Grassl_lo Grassl_hi proved_hi histograms rays min_best_normalized_margin')
    total = sum(audit(row, table) for row in rows)
    nr = sum(len(row['rays']) for row in rows)
    print(f'PASS {len(rows)} cases, {total} ranked norm histograms, {nr} rays')


if __name__ == '__main__':
    main()
