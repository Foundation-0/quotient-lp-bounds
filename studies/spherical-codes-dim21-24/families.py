"""Exact code generators. A pair (rows, weights) means x_ij = rows[i][j] sqrt(weights[j])."""
from fractions import Fraction as F
from itertools import combinations, product
from math import lcm


def _golay():
    # Binary cyclic [23,12,7] code with one even parity extension.
    g = sum(1 << k for k in (11, 9, 7, 6, 5, 1, 0))
    for bits in range(1 << 12):
        word = 0
        for i in range(12):
            if bits & (1 << i):
                word ^= g << i
        yield word | ((word.bit_count() % 2) << 23)


def _heptads():
    return [[(m >> i) & 1 for i in range(23)] for m in _golay()
            if m.bit_count() == 8 and m >> 23]


def _blocks():
    return [b[:22] for b in _heptads() if b[22]]


def _contrast(row):
    return [sum(row[:k]) - k*row[k] for k in range(1, len(row))]


def _weights(n):
    scale = lcm(*range(1, n+1))
    return [scale // (i*(i+1)) for i in range(1, n)], scale


def witt():
    """Centered hexads in the hyperplane perpendicular to the all-ones vector."""
    weights, _ = _weights(22)
    return [_contrast([11*x for x in b]) for b in _blocks()], weights


def higman_sims():
    """The 77 hexads, 22 letters, and a distinguished vertex."""
    weights, scale = _weights(22)
    rows = [r + [1] for r in witt()[0]]
    rows += [_contrast([-22*int(i == j) for j in range(22)]) + [-4] for i in range(22)]
    rows += [[0]*21 + [11]]
    return rows, weights + [22*scale//5]


def lines276():
    """253 heptads and 23 letters. The absolute cosine is 1/5."""
    weights, scale = _weights(23)
    rows = [_contrast(b) + [1] for b in _heptads()]
    rows += [_contrast([2*int(i == j) for j in range(23)]) + [-3] for i in range(23)]
    return rows, weights + [3*scale//23]


def polar(code, count=2):
    """Extend an equal-norm code by one pole or a pair of opposite poles."""
    if type(count) is not int or count not in (1, 2):
        raise ValueError("expected one or two poles")
    rows, weights = code
    norm = sum(w*x*x for w, x in zip(weights, rows[0]))
    return ([r + [0] for r in rows] + [[0]*len(weights) + [s] for s in (1, -1)[:count]],
            weights + [norm])


def antipodal(code):
    rows, weights = code
    return rows + [[-x for x in r] for r in rows], list(weights)


def leech_section():
    """Generate 4600 vectors of squared norm 24, projecting the first two coordinates."""
    rows = []
    def take(x):
        if x[0]+x[1] == 4:
            rows.append([x[0]-2] + x[2:])
    # Leech minimal vectors in the integer model with squared norm 32.
    for i, j in combinations(range(24), 2):
        for a, b in product((4, -4), repeat=2):
            x = [0]*24
            x[i], x[j] = a, b
            take(x)
    for m in _golay():
        if m.bit_count() == 8 and (m & 3) == 3:
            # (2,2) forced, the remaining six entries have even minus parity.
            rest = [i for i in range(2, 24) if m & (1 << i)]
            for signs in product((2, -2), repeat=6):
                if signs.count(-2) % 2 == 0:
                    x = [2, 2] + [0]*22
                    for i, s in zip(rest, signs):
                        x[i] = s
                    take(x)
        # Negate the coordinates of (-3,1,...,1) indexed by the codeword.
        for i, j in ((0, 1), (1, 0)):
            if (m >> i) & 1 and not ((m >> j) & 1):
                x = [1-2*((m >> k) & 1) for k in range(24)]
                x[i] = 3
                take(x)
    return rows, [2] + [1]*22


def leech_cap():
    """Translate the 296-point cap x3+x4+x5+x6 >= 4 onto two radii."""
    rows, weights = leech_section()
    cap = [[r[0]]+[x-1 for x in r[1:5]]+r[5:] for r in rows if sum(r[1:5]) >= 4]
    return cap, weights


def _search_slope(test, right, bits):
    # Largest feasible numerator of a dyadic slope on a monotone interval.
    den = 1 << bits
    lo, hi = 0, int(right*den)
    if not test(F(0)) or test(F(hi, den)):
        raise ValueError("bad initial bisection interval")
    while hi - lo > 1:
        m = (lo + hi) // 2
        if test(F(m, den)):
            lo = m
        else:
            hi = m
    return F(lo, den)


def _latitude(base, direction, target, bits=64):
    # Scale the base to unit norm in the weighted metric. Use an orthogonal unit
    # direction as the last coordinate, and opposite transverse directions in
    # two extra rows. The other extra point is at the south pole.
    rows, weights = base
    def dot(x, y):
        return sum(a*b*w for a, b, w in zip(x, y, weights))
    R = dot(rows[0], rows[0])
    V = F(dot(direction, direction), R)
    t0 = max(F(dot(rows[0], r), R) for r in rows[1:])
    def lat(u):
        return (1-u*u)/(1+u*u), -2*u/(1+u*u)
    def split(v):
        return 2*v/(1+V*v*v), (1-V*v*v)/(1+V*v*v)
    def base_ok(u):
        c, h = lat(u)
        return c*c*t0 + h*h < target
    u = _search_slope(base_ok, F(1, 4), bits)
    c, h = lat(u)
    if -h >= target:
        raise ValueError("pole collision")
    new = [[c*x for x in r] + [h] for r in rows]
    new += [[0]*len(weights) + [-1]]
    for sign in (1, -1):
        p = max(F(sign*dot(direction, r), R) for r in rows)
        def cross_ok(v):
            a, b = split(v)
            return a*c*p + b*h < target
        v = _search_slope(cross_ok, F(1, 4) if V > 1 else 1, bits)
        a, b = split(v)
        new.append([sign*a*x for x in direction] + [b])
    weights = weights + [R]
    if dot(*new[-2:]) >= R*target:
        raise ValueError("mutual contact too large")
    # Clear denominators independently on the three latitudes.
    result = []
    for r in new:
        d = lcm(*(x.denominator for x in r))
        result.append([int(d*x) for x in r])
    return result, weights


def _target(lo, hi, poly):
    # Bracket the algebraic incumbent using only rational polynomial signs.
    # Leave 10^-17 of slack for the subsequent dyadic slope search.
    if not (poly(lo) < 0 < poly(hi)):
        raise ValueError("the chosen root is not bracketed")
    for _ in range(60):
        m = (lo+hi)/2
        if poly(m) > 0:
            hi = m
        else:
            lo = m
    return hi + F(1, 10**17)


def witt80():
    direction = _contrast([22]+[0]*21)
    target = _target(F(1, 12), F(1, 11), lambda x: 550*x**3 - 410*x*x + 66*x - 3)
    return _latitude(witt(), direction, target)


def hs103():
    heptad = next(b[:22] for b in _heptads() if not b[22])
    direction = _contrast([-11*(2*x-1) for x in heptad]) + [5]
    target = _target(F(1, 11), F(1, 10), lambda x: -67*x*x + 38*x - 3)
    return _latitude(higman_sims(), direction, target)


def _laminated_shell():
    """Stream the 93150 norm-32 vectors in the central section x1+x2=0."""
    for i, j in combinations(range(24), 2):
        for a, b in product((4, -4), repeat=2):
            x = [0]*24
            x[i], x[j] = a, b
            if x[0]+x[1] == 0:
                yield [x[0]] + x[2:]
    for m in _golay():
        if m.bit_count() == 8 and (m & 3) in (0, 3):
            support = [i for i in range(24) if m & (1 << i)]
            for signs in product((2, -2), repeat=8):
                if signs.count(-2) % 2 == 0:
                    x = [0]*24
                    for k, s in zip(support, signs):
                        x[k] = s
                    if x[0]+x[1] == 0:
                        yield [x[0]] + x[2:]
        if (m & 3) in (1, 2):
            # The exceptional coordinate cannot be in the first pair.
            r = [1-2*((m >> i) & 1) for i in range(24)]
            for i in range(2, 24):
                x = r[:]
                x[i] *= -3
                yield [x[0]] + x[2:]


def laminated_cap():
    """Translate the 203-point cap x3+x4+x5 >= 6 from the central section."""
    cap = [[r[0]] + [x-2 for x in r[1:4]] + r[4:]
           for r in _laminated_shell() if sum(r[1:4]) >= 6]
    return cap, [2] + [1]*22


def hs106():
    """A two-latitude lift using six signed heptads forming a regular simplex."""
    target = _target(F(1, 10), F(1, 9), lambda x: 2175*x*x + 210*x - 49)
    rows, weights = higman_sims()
    R = sum(w*x*x for x,w in zip(rows[0], weights))
    heptads = [b[:22] for b in _heptads() if not b[22]]
    simplex = [(0, 1), (1, -1), (4, 1), (7, -1), (75, -1), (79, 1)]
    directions = [_contrast([-11*s*(2*x-1) for x in heptads[i]]) + [5*s]
                  for i, s in simplex]
    V = F(50, 11)
    u = _search_slope(lambda z: (1+10*(2*z/(1+z*z))**2)/11 < target, F(1, 4), 64)
    c, h = (1-u*u)/(1+u*u), 2*u/(1+u*u)
    v = _search_slope(lambda z: (c*2*z*F(5, 11)-h*(1-V*z*z))/(1+V*z*z) < target,
                      F(1, 3), 64)
    a, b = 2*v/(1+V*v*v), (1-V*v*v)/(1+V*v*v)
    if b*b - V*a*a/5 >= target:
        raise ValueError("simplex contact too large")
    D, E = lcm(c.denominator, h.denominator), lcm(a.denominator, b.denominator)
    base = [[int(c*D)*x for x in r] + [-int(h*D)] for r in rows]
    extras = [[int(a*E)*x for x in r] + [int(b*E)] for r in directions]
    return base + extras, weights + [R]
