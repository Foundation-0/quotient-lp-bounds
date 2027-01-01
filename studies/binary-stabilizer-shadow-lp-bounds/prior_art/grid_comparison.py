"""Compare to Theorem 2.2 of arXiv:2610.30088 using exact positive quadrature.

The Lloyd polynomial only suggests nodes. The final signs are proved by
interpolation and checked at all nodes and all integer grid points.
"""
from fractions import Fraction
from math import comb, prod


def initial_roots(n, d):
    m = n - int(d % 2 == 0)
    t = (d - 1) // 2
    v = [
        sum((-1)**i * 3**(t-i) * comb(x-1, i) * comb(m-x, t-i)
            for i in range(t+1))
        for x in range(1, m+1)
    ]
    roots = [b for j in range(1, m) if (v[j-1] > 0) != (v[j] > 0)
             for b in (j, j+1)]
    if len(roots) != 2*t or len(set(roots)) != len(roots):
        roots = list(range(1, 2*t+1))
    if d % 2 == 0:
        roots.append(n)
    return roots


def grid(n, r, d):
    roots = initial_roots(n, d)
    weights = [comb(n, x) * 3**x for x in range(n+1)]

    def coefficient(y):
        # Binomial expectation of the Lagrange basis polynomial at y.
        other = [x for x in [0, *roots] if x != y]
        denom = prod(y-z for z in other)
        value = sum(w * prod(x-z for z in other) for x, w in enumerate(weights))
        return Fraction(value, denom * 4**n)

    for _ in range(n*d):
        # Replace a root with a negative quadrature weight by the other
        # endpoint that restores paired roots and thus grid positivity.
        negative = next((y for y in roots if coefficient(y) < 0), None)
        if negative is None:
            if len({0, *roots}) != d or not 1 <= min(roots) <= max(roots) <= n:
                raise ValueError("invalid interpolation nodes")
            if any(prod(z-x for z in roots) < 0 for x in range(n+1)):
                raise ValueError("trial polynomial has the wrong sign")
            ratio = (1 << r) * coefficient(0)
            return (ratio > 1) - (ratio < 1), ratio
        shortened = [v for v in roots if v != negative]
        for b in range(1, n+1):
            if b in roots:
                continue
            trial = sorted(shortened + [b])
            if d % 2 == 0 and trial[-1] != n:
                continue
            if any(trial[2*i]+1 != trial[2*i+1] for i in range((d-1)//2)):
                continue
            roots = trial
            break
        else:
            raise ValueError("no alternative roots")
    raise ValueError("no exact quadrature found")
