"""Independent integer checker for Johnson scheme dual rays and orbit packings."""
from collections import Counter
from functools import cache
from itertools import product, combinations
from math import comb, factorial, prod
from pathlib import Path
import hashlib
import json
import re

HERE = Path(__file__).resolve().parent
DATA = HERE / 'johnson'


def require(cond, msg):
    if not cond:
        raise ValueError(msg)


def integral_tree(obj):
    if isinstance(obj, dict):
        for v in obj.values():
            integral_tree(v)
    elif isinstance(obj, list):
        for v in obj:
            integral_tree(v)
    else:
        require(type(obj) is int, 'nonintegral certificate field')


def read_prior(n, d, w):
    page = (HERE / 'sources' / 'Andw.html').read_bytes()
    require(hashlib.sha256(page).hexdigest() ==
            'cef981d8ded2d2444e625c9f0a1cbc010db4782a8d43f75e1d7debe6ba07cd55',
            'Brouwer snapshot')
    text = re.sub(r'<!--.*?-->|<sup>.*?</sup>', '', page.decode(), flags=re.S)
    if n <= (28 if d == 8 else 32):
        tab = text.split(f'name="d{d}"', 1)[1].split('</table>', 1)[0]
        row = tab.split('<th>' + str(n) + '</th>')[-1].split('</tr>')[0]
        cells = re.findall(r'<td>(.*?)</td>', row, re.S)
        cell = cells[w - d // 2 - 1]
    else:
        tab = text.split(f'Values of A(n,{d},{w})</h3>', 1)[1].split('</table>', 1)[0]
        rows = re.findall(r'<tr>(.*?)</tr>', tab, re.S)
        for idx, row in enumerate(rows):
            cells = re.findall(r'<td>(.*?)</td>', row, re.S)
            if str(n) in cells:
                cell = re.findall(r'<td>(.*?)</td>', rows[idx + 1], re.S)[cells.index(str(n))]
                break
        else:
            raise ValueError('absent length')
    clean = re.sub(r'<[^>]*>|\s', '', cell).rstrip('.')
    return tuple(int(t) for t in clean.split('-'))


@cache
def product_bound(layers, r):
    # All layers are oriented so the less frequent bit is 1.
    if sum(k for m, k in layers) < r:
        return 1
    limit = prod(comb(m, k) for m, k in layers)
    for idx, (m, k) in enumerate(layers):
        for bit, count in [(1, k), (0, m - k)]:
            shorter = list(layers)
            shorter[idx] = (m - 1, k - bit)
            smaller = canonical(shorter)
            limit = min(limit, m * product_bound(smaller, r) // count)
    # The fewest intersections of pairs of rows result from balanced columns.
    for length in range(limit, 0, -1):
        total = 0
        for m, k in layers:
            q, rem = divmod(length * k, m)
            total += m * comb(q, 2) + q * rem
        if total <= (sum(k for m, k in layers) - r) * comb(length, 2):
            return length
    raise ValueError('empty packing estimate')


def canonical(layers):
    return tuple(sorted((m, min(k, m - k)) for m, k in layers if k not in (0, m)))


@cache
def kernel(m, degree, u, v, both):
    # Count injections of degree ordered pairs with positive and negative signs.
    p, q, r, s = both, u - both, v - both, m - u - v + both
    require(min(p, q, r, s) >= 0, 'anchor cell')
    return sum((-1)**b * comb(degree, b) * comb(p, degree-b) * comb(s, degree-b)
               * comb(q, b) * comb(r, b) * (factorial(b) * factorial(degree-b))**2
               for b in range(degree + 1))


def check_psd(A, determinants, m):
    require(m > 0 and len(A) == len(determinants) == m and
            all(len(row) == m for row in A), 'PSD dimension')
    require(A == [list(x) for x in zip(*A)], 'symmetric dual')
    # Fraction-free elimination. Each successive leading determinant is positive.
    t = [row[:] for row in A]
    prev = 1
    for h, stated in enumerate(determinants):
        pivot = t[h][h]
        require(pivot == stated and pivot > 0, 'LDL pivot')
        for j in range(h+1, m):
            for k in range(j, m):
                t[j][k], rem = divmod(pivot*t[j][k] - t[h][j]*t[h][k], prev)
                require(rem == 0, 'nonintegral minor')
        prev = pivot


def check_upper(cert):
    integral_tree(cert)
    require(set(cert) == {'size', 'dual_eq', 'nonnegative', 'global_harmonics',
                           'splits', 'psd', 'margin', 'prior'}, 'dual schema')
    n, d, w, M = cert['size']
    require(0 < d <= 2*w <= n and d % 2 == 0, 'distance parameters')
    lower, old = read_prior(n, d, w)
    require(old == cert['prior'] and lower < M <= old, 'comparison to table')
    shells = [0] + list(range(d//2, w+1))
    # Generate all ordered orientations. There is one indeterminate per orbit
    # under permutations of the three word positions, with no orbit-size factor.
    oriented = []
    for i, j, k in product(shells, repeat=3):
        for t in range(w+1):
            if min(w-i-t, w-j-t, w-k-t, t+i+j-w, t+j+k-w,
                   t+k+i-w, n-i-j-k-t) >= 0:
                oriented.append((i, j, k, t, tuple(sorted((i, j, k))) + (t,)))
    keys = sorted(set(row[-1] for row in oriented))
    require(len(cert['nonnegative']) == len(keys)-1 and
            len(cert['global_harmonics']) == w and
            len(cert['dual_eq']) == len(shells), 'multiplier dimension')
    require(min(cert['nonnegative'] + cert['global_harmonics']) >= 0, 'dual sign')
    c = dict(zip(keys, [0] + cert['nonnegative']))
    pair = {i: (0, i, i, w-i) for i in shells}
    eq = dict(zip(shells, cert['dual_eq']))
    for i in shells:
        c[pair[i]] += eq[0] - M*eq[i]
        for deg, coeff in enumerate(cert['global_harmonics'], 1):
            c[pair[i]] += coeff * kernel(n, deg, w, w, w-i)
    for i, j, k, t, label in oriented:
        if i:
            c[label] += eq[i]
    for a, b, matrix, determinants in cert['psd']:
        require(0 <= 2*a <= w and 0 <= 2*b <= n-w, 'harmonic degree')
        rows = [i for i in shells if min(i,w-i) >= a and min(i,n-w-i) >= b]
        check_psd(matrix, determinants, len(rows))
        ind = {i: h for h, i in enumerate(rows)}
        for i, j, k, t, label in oriented:
            if i in ind and j in ind:
                c[label] += (matrix[ind[i]][ind[j]] * kernel(w, a, i, j, i+j+t-w)
                             * kernel(n-w, b, i, j, w-k-t))
    grouped = {}
    for (i, partition, weights, cap), coeff in cert['splits']:
        require(coeff >= 0 and i in shells[1:], 'split multiplier')
        require(sorted(sum(partition, [])) == [0, 1, 2, 3] and all(partition) and
                len(weights) == len(partition), 'partition')
        def merge(values):
            return tuple(sum(values[t] for t in indices) for indices in partition)
        lengths = merge((w-i, i, i, n-w-i))
        require(all(0 <= k <= m for m, k in zip(lengths, weights)), 'split weight')
        require(cap == product_bound(canonical(zip(lengths, weights)), d//2),
                'recursive product bound')
        key = (i, tuple(tuple(L) for L in partition))
        if key not in grouped:
            g = {}
            for h, j, k, t, label in oriented:
                if h == i and j and k:
                    g.setdefault(merge((t, w-j-t, w-k-t, j+k+t-w)), []).append(label)
            grouped[key] = g
        require(tuple(weights) in grouped[key], 'split class')
        c[pair[i]] += cap*coeff
        for label in grouped[key][tuple(weights)]:
            c[label] -= coeff
    require(-c.pop(pair[0]) == cert['margin'] > 0 and max(c.values()) <= 0,
            'dual residual')
    return [n, d, w, old, M-1]


def rejected(function, original, path, value):
    changed = json.loads(json.dumps(original))
    where = changed
    for k in path[:-1]:
        where = where[k]
    where[path[-1]] = value
    try:
        function(changed)
    except ValueError:
        return 1
    raise ValueError('mutation escaped ' + repr(path))


def run():
    upper = []
    mutations = 0
    for f in sorted(DATA.glob('A*.json')):
        cert = json.loads(f.read_bytes())
        row = check_upper(cert)
        require(f.stem == 'A%d_%d_%d' % tuple(row[:3]), 'row identity')
        upper.append(row)
    cert = json.loads((DATA / 'A25_12_10.json').read_bytes())
    for path, value in [
        (['psd', 0, 3, 0], -1), (['psd', 1, 2, 0, 0], -1),
        (['splits', 0, 0, 3], 0), (['splits', 1, 1], -1),
        (['nonnegative', 0], -1), (['global_harmonics', 0], -1),
        (['dual_eq', 0], 10**60), (['margin'], 1), (['size', 3], 35),
        (['prior'], 37)
    ]:
        mutations += rejected(check_upper, cert, path, value)
    return {'upper': upper, 'lower': [], 'mutations': mutations}


if __name__ == '__main__':
    print(json.dumps(run(), sort_keys=True))
