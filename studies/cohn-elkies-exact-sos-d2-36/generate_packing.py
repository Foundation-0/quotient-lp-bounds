#!/usr/bin/env python3
"""Generate rational Cohn–Elkies witnesses. Only the independent checker is trusted.

Requires python-flint. Newton seeds are scaled and rounded from the AJ et al.
dataset (2020), https://dspace.mit.edu/handle/1721.1/125646 . Pass the path
of dataminusone.txt to --extract to reconstruct seeds.json.
"""
import argparse
import json
from math import factorial
from pathlib import Path
import re
from flint import acb_poly, arb, arb_mat, ctx, fmpq, fmpq_poly

ROOT = Path(__file__).resolve().parent
DIMS = (*range(2, 13), 16, 20, 24, 32, 36)
PRIMARY = {d: (33 if d == 2 else 32 if d == 3 else 64) for d in DIMS}
STEPS = {2: (6, 14, 24), 8: (6, 14, 32), 24: (6, 14, 32)}
JOBS = [(d, n) for d in STEPS for n in STEPS[d]] + list(PRIMARY.items())
SEEDS = ROOT / 'seeds.json'


def rounded(x, den):
    return fmpq((x * den + arb('0.5')).mid().floor().fmpz(), den)


def scale(d):
    # The plane has nearly degenerate interpolation conditions.
    return 10**(44 if d == 2 else 3)


def extract(source):
    ctx.dps = 100
    found = {}
    with open(source) as raw:
        for line in raw:
            if not line.startswith('Scaling dimensions'):
                continue
            match = re.match(r'Scaling dimensions for c_total=(\d+), N=(\d+):', line)
            if match:
                d, n = map(int, match.groups())
                if (d, n) in JOBS:
                    found[f'{d}_{n}'] = [
                        int(rounded(4 * arb.pi() * arb(next(raw).strip()) * scale(d), 1))
                        for _ in range(n)]
    if len(found) != len(JOBS):
        raise ValueError('missing starting values')
    SEEDS.write_text(json.dumps(found, sort_keys=True, indent=2) + '\n')


def rows(x, d, n):
    """Ordinary and differentiated Laguerre recurrences through 4n-1."""
    a = arb(d) / 2
    values, deriv = [arb(1), a-x], [arb(0), arb(-1)]
    for k in range(1, 4*n-1):
        u, v = 2*k+a-x, k+a-1
        values.append((u*values[k] - v*values[k-1])/(k+1))
        deriv.append((u*deriv[k] - values[k] - v*deriv[k-1])/(k+1))
    return values, deriv


def optimize(d, seeds):
    """Eliminate dual masses in the linearized odd Laguerre moment equations."""
    n = len(seeds)
    nodes = [arb(t)/scale(d) for t in seeds]
    rhs = arb_mat([rows(0, d, n)[0][1::2]]).transpose()
    for _ in range(25):
        columns = []
        for x in nodes:
            val, der = rows(x, d, n)
            columns.extend([val[1::2], [b-a/2 for a, b in zip(val[1::2], der[1::2])]])
        sol = (-arb_mat(columns).transpose().solve(rhs, algorithm='approx')).entries()
        delta = [(v/u).mid() for u, v in zip(sol[::2], sol[1::2])]
        nodes = [(x+v).mid() for x, v in zip(nodes, delta)]
        if all(abs(v) < arb('1e-175') for v in delta):
            if not all(w > 0 for w in sol[::2]) or not all(
                    x < y for x, y in zip([0]+nodes, nodes)):
                raise ValueError('unexpected dual solution')
            return nodes
    raise ValueError('Newton iteration did not converge')


def candidate(d, nodes, digits, lift_digits):
    n = len(nodes)
    N = 4*n-1
    l0 = rows(0, d, n)[0]
    matrix, rhs = [l0, [v*(-1)**j for j, v in enumerate(l0)]], [1, 1]
    for i, x in enumerate(nodes):
        val, der = rows(x, d, n)
        lift = (x/2).exp()/10**lift_digits
        if i:
            matrix.extend([val, der])
            rhs.extend([-lift, 0])
        matrix.extend([[v*(-1)**j for j, v in enumerate(row)] for row in (val, der)])
        rhs.extend([lift, 0])
    solution = arb_mat(matrix).solve(arb_mat([[a] for a in rhs]), algorithm='approx')
    c = [rounded(x, 10**(lift_digits+75)) for x in solution.entries()]
    s, a = fmpq_poly([0, 1]), fmpq(d, 2)
    basis = [fmpq_poly([1]), a-s]
    for k in range(1, N):
        basis.append(((2*k+a-s)*basis[k] - (k+a-1)*basis[k-1])/(k+1))
    # Restore both normalizations exactly after rounding.
    c[0] = 1-sum(c[k]*basis[k][0] for k in range(2, N+1, 2))
    c[1] = -sum(c[k]*basis[k][0] for k in range(3, N+1, 2))/a
    p = sum(v*poly for v, poly in zip(c, basis))
    q = sum((-1)**i*v*poly for i, (v, poly) in enumerate(zip(c, basis)))
    h = rounded(nodes[0], 10**digits) + fmpq(2, 10**digits)
    return c, p, q, h


def positive_squares(poly, h, lift_digits):
    """Spectral factorization with a reserved strictly positive remainder."""
    n = poly.degree()
    reserve = fmpq_poly([fmpq(1, 10**(lift_digits+20)*factorial(k)*2**k)
                         for k in range(n+1)])
    target = poly - reserve
    if target(h) <= 0 or target[n] <= 0:
        raise ValueError('endpoint or leading coefficient')
    roots = target.complex_roots()
    if any(z.imag == 0 and z.real >= h for z, _ in roots):
        raise ValueError('nonpositive on ray')
    # U(i sqrt(s-h)) U(-i sqrt(s-h)) = target(s).
    factors = [-(h-z).sqrt() for z, m in roots for _ in range(m)]
    u = acb_poly.from_roots(factors)*arb(target[n]).sqrt()
    ab = []
    for parity in (0, 1):
        v = [(-1)**(k//2)*u[k].real for k in range(parity, n+1, 2)]
        # Translate from s-h to s before rounding.
        for j in range(len(v)-1):
            for k in range(len(v)-1, j, -1):
                v[k-1] -= h*v[k]
        ab.append(fmpq_poly([rounded(x, 10**(lift_digits+n+25)*factorial(k))
                             for k, x in enumerate(v)]))
    r = poly - ab[0]**2 - fmpq_poly([-h, 1])*ab[1]**2
    if any(r[k] <= 0 for k in range(n+1)):
        raise ValueError('rounding exhausted the reserve')
    sos = {}
    for parity, key in enumerate(('plain', 'shifted')):
        terms = [{'w': '1', 'p': list(map(str, ab[parity].coeffs()))}]
        for k in range(0, n, 2):
            w = r[k+1] if parity else r[k] + h*r[k+1]
            terms.append({'w': str(w), 'p': ['0']*(k//2)+['1']})
        sos[key] = terms
    return sos


def density(d, h):
    if d % 2 == 0:
        return {'exact': str((h/8)**(d//2)/factorial(d//2))}
    # These decimal endpoints are independently tested by rational inequalities.
    x = (arb(h)/8)**(arb(d)/2)/(arb(d)/2+1).gamma()
    u = (x * 10**100).floor().fmpz()
    return {'lo': str(fmpq(u, 10**100)), 'hi': str(fmpq(u+1, 10**100))}


def generate(d, n, seeds):
    ctx.dps = 560 if n > 40 else 490 if d == 2 else 400
    digits, lift = (80, 115) if d == 2 else (34, 76)
    nodes = optimize(d, seeds[f'{d}_{n}'])
    c, p, q, h = candidate(d, nodes, digits, lift)
    data = {'d': d, 'degree': 4*n-1, 's0': str(h),
            'c': list(map(str, c)), 'P': list(map(str, p.coeffs())),
            'Q': list(map(str, q.coeffs())), 'density': density(d, h),
            'Q_sos': positive_squares(q, fmpq(0), lift),
            'minus_P_sos': positive_squares(-p, h, lift)}
    path = ROOT / 'certificates'
    if n != PRIMARY[d]:
        path /= 'convergence'
    path.mkdir(parents=True, exist_ok=True)
    path /= f'd{d:02d}.json' if n == PRIMARY[d] else f'd{d:02d}_deg{4*n-1}.json'
    path.write_text(json.dumps(data, separators=(',', ':'))+'\n')
    print(path.relative_to(ROOT), 's0 =', h, flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--extract', type=Path, help='rebuild seeds only')
    parser.add_argument('--dimensions', type=int, nargs='+', choices=DIMS, default=DIMS)
    args = parser.parse_args()
    ctx.threads = 1
    if args.extract:
        extract(args.extract)
    else:
        starting = json.loads(SEEDS.read_text())
        for dim, order in JOBS:
            if dim in args.dimensions:
                generate(dim, order, starting)
