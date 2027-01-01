"""Projected SwapArrayLowerBound certificates, using only integers and Q.

The epigraph is an LP at *fixed* t. For a nonrational optimum the proof
uses polynomial identities, a rational isolating interval, and rational
primal/dual enclosures. No numerical LP solver or algebraic library.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import combinations, product
from math import gcd, lcm


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def exact(v):
    require(type(v) in (int, Q), "non-rational coefficient")
    return Q(v)


@dataclass(frozen=True)
class Poly:
    """Ascending rational coefficients, canonical zero ()."""
    c: tuple[Q, ...]

    def __init__(self, *values):
        a = list(map(exact, values))
        while a and not a[-1]:
            a.pop()
        object.__setattr__(self, "c", tuple(a))

    def __neg__(self):
        return Poly(*(-x for x in self.c))

    def __add__(self, other):
        b = as_poly(other).c
        n = max(len(self.c), len(b))
        return Poly(*(x+y for x, y in zip(self.c+(0,)*(n-len(self.c)), b+(0,)*(n-len(b)))))

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-as_poly(other))

    def __rsub__(self, other):
        return as_poly(other) + (-self)

    def __mul__(self, other):
        if type(other) is not Poly:
            k = exact(other)
            return Poly(*(k*v for v in self.c))
        out = [Q(0)]*(len(self.c)+len(other.c))
        for i, a in enumerate(self.c):
            for j, b in enumerate(other.c):
                out[i+j] += a*b
        return Poly(*out)

    __rmul__ = __mul__

    def __truediv__(self, scalar):
        return self * (Q(1)/exact(scalar))

    def __call__(self, t):
        t = exact(t)
        value = Q(0)
        for a in reversed(self.c):
            value = value*t+a
        return value

    def mod(self, f):
        r = self
        while len(r.c) >= len(f.c):
            shifted = Poly(*([0]*(len(r.c)-len(f.c))), r.c[-1]/f.c[-1])
            r = r-shifted*f
        return r

    def primitive(self):
        den = lcm(*(a.denominator for a in self.c))
        coeff = tuple(int(a*den) for a in self.c)
        g = gcd(*coeff)
        return tuple(v//g for v in coeff)

    def bounds(self, lo, hi):
        # On nonnegative t, bound each monomial separately.
        low = high = Q(0)
        for i, a in enumerate(self.c):
            x, y = a*lo**i, a*hi**i
            low += min(x, y)
            high += max(x, y)
        return low, high


def as_poly(v):
    return v if type(v) is Poly else Poly(v)


ZERO, ONE, T = Poly(), Poly(1), Poly(0, 1)
HALF = Q(1, 2)
GAMMAS = (HALF, Q(3, 4), Q(1))


class Root:
    """Unique root on [0,1/2], including a rational-root exclusion proof."""
    def __init__(self, f):
        self.f = Poly(*f.primitive())
        f = self.f
        lo, hi = Q(0), HALF
        deriv = Poly(*(k*a for k, a in enumerate(f.c) if k))
        require(f(lo) < 0 < f(hi) and deriv.bounds(lo, hi)[0] > 0, "isolation")
        if len(f.c) == 2:
            lo = hi = -f.c[0]/f.c[1]
        else:
            # A positive rational root p/q in lowest terms must have
            # p | constant and q | leading coefficient.
            first, last = abs(int(f.c[0])), abs(int(f.c[-1]))
            for p in range(1, first+1):
                for q in range(1, last+1):
                    if first % p == last % q == 0 and Q(p, q) <= hi:
                        require(f(Q(p, q)) != 0, "unexpected rational root")
            for _ in range(80):
                mid = (lo+hi)/2
                if f(mid) < 0:
                    lo = mid
                else:
                    hi = mid
            require(f(lo) < 0 < f(hi), "lost bracket")
        self.lo, self.hi = lo, hi
        self.cache = {}

    def sign(self, p):
        p = as_poly(p)
        if p not in self.cache:
            r = p.mod(self.f)
            a, b = r.bounds(self.lo, self.hi)
            require(not r.c or a > 0 or b < 0, "ambiguous algebraic sign")
            self.cache[p] = int(a > 0)-int(b < 0)
        return self.cache[p]


def cells(n):
    return tuple(product(range(n), repeat=2))


def selected(n, i, j):
    r = int(i+j >= n)
    return i+r, j+r


def system(n):
    """Full n^2 by n^2 affine majorant b + L M on averaged cross prices.

    Each entry uses the average of four images of a basis cell. The dual
    verifier below expands a separate proof on the raw pair coordinates.
    """
    def margin(k, p):
        if k == 0:
            return Q(0)
        if k == n:
            return HALF
        return Q(2*int(p < k)-1, 4)

    b, matrix = [], []
    for i, j in cells(n):
        a, d = selected(n, i, j)
        b.append(HALF+Q(int(0 < a < n)+int(0 < d < n), 4))
        row = []
        for p, q in cells(n):
            u, v = n-1-p, n-1-q
            images = ((p, q), (q, p), (u, v), (v, u))
            row.append(sum(margin(a, r)+margin(d, s)-int(r < a and s < d)
                           for r, s in images)/4)
        matrix.append(row)
    return b, matrix


def series(matrix, seed, den):
    """Recover a short polynomial numerator, checking the entire recurrence."""
    v = [Q(0)]*len(seed)
    numerators = [[] for _ in seed]
    for degree in range(len(seed)+1):
        scale = den.c[degree] if degree < len(den.c) else Q(0)
        v = [sum(a*x for a, x in zip(row, v))+scale*y
             for row, y in zip(matrix, seed)]
        for col, x in zip(numerators, v):
            col.append(x)
        if degree >= len(den.c) and not any(v):
            break
    else:
        raise ValueError("denominator failed to terminate the series")
    return [Poly(*a) for a in numerators]


def construct(n, gamma):
    """Candidate active rows and short denominators are hypotheses only."""
    require(n in (2, 3, 4) and exact(gamma) in GAMMAS, "unsupported grid")
    b, matrix = system(n)
    den = {2: ONE, 3: ONE+T, 4: ONE+2*T-T*T/2}[n]
    mass = [T*p for p in series(matrix, b, den)]
    y = series(list(zip(*matrix)), [Q(1)]*(n*n), den)
    equation = sum(mass, ZERO)-gamma*den
    root = Root(equation)
    require(root.sign(den) > 0 and all(root.sign(p) > 0 for p in mass+y),
            "nonpositive solution")
    return root, den, mass, y



def edge(u, v):
    return (min(u, v), max(u, v))


def dual_weights(n, den, y):
    """Return polynomial multipliers indexed by original inequality labels."""
    out = {}

    def add(label, w):
        out[label] = out.get(label, ZERO)+w

    add(("h1",), den)
    add(("h2",), den)
    for (i, j), weight in zip(cells(n), y, strict=True):
        a, b = selected(n, i, j)
        add(("h2",), T*weight/2)
        for swap, reverse in product(range(2), repeat=2):
            def image(row, k):
                return (row ^ swap)*(n+1) + (n-k if reverse else k)

            p, q = (j, i) if swap else (i, j)
            if reverse:
                p, q = n-1-p, n-1-q
            add(("cell", p, q, (a-i) ^ reverse), weight/4)
            for k in (a, b):
                if 0 < k < n:
                    h = n-k if reverse else k
                    add(("h3", h, h), T*weight/16)
                    for z in (0, n):
                        add(("tri", image(0, k), image(0, z), image(1, z)), T*weight/8)
    return out


def raw_slacks(n, gamma):
    """Constant and pair terms of valid nonnegative slacks on unsymmetrized MET."""
    r = n+1
    rows = {
        ("h1",): (-1-gamma, [(1, 0, r+n), (1, n, r)]),
        ("h2",): (1, [(-1, 0, r), (-1, n, r+n)]),
    }
    for i, j in product(range(r), repeat=2):
        rows["h3", i, j] = (1, [(-1, 0, i), (-1, i, n),
                                 (-1, r, r+j), (-1, r+j, r+n)])
    for u, v, w in product(range(2*r), repeat=3):
        if u != v and v != w and u != w:
            rows["tri", u, v, w] = (0, [(1, u, v), (1, v, w), (-1, u, w)])
    for i, j in cells(n):
        for k in (0, 1):
            rows["cell", i, j, k] = (0, [(T, i+k, r+j+k), (1, i, r+j),
                                           (1, i+1, r+j+1), (-1, i+1, r+j), (-1, i, r+j+1)])
    return rows


def check_dual(n, gamma, root, weights):
    """Check every original coefficient vanishes as a polynomial identity."""
    valid, constant, coeff = raw_slacks(n, gamma), ZERO, {}
    for label, w in weights.items():
        require(label in valid and root.sign(w) > 0 and w(root.lo) > 0,
                f"invalid dual term {label}")
        b, terms = valid[label]
        constant += b*w
        for a, u, v in terms:
            if u != v:
                e = edge(u, v)
                coeff[e] = coeff.get(e, ZERO)+a*w
    require(all(p == ZERO for p in coeff.values()), "nonzero dual coefficient")
    require(constant != ZERO and root.sign(constant) == 0, "dual gap")
    require(any(label[0] == "cell" for label in weights), "no strict cell")
    if root.lo != root.hi:
        require(constant(root.lo) < 0, "missing rational infeasibility certificate")
    return constant


def cut_terms(n, gamma, den, mass):
    """A baseline, one joint suffix per cell, and two interior-only cuts."""
    r = n+1
    out = {tuple(range(r, 2*r)): den/2}
    for (i, j), p in zip(cells(n), mass, strict=True):
        s = tuple(range(i+1, r))+tuple(range(r+j+1, 2*r))
        out[s] = p/2
    if gamma < 1:
        for a in (0, r):
            out[tuple(range(a+1, a+n))] = (1-gamma)*den/4
    return out


def cut_metric(n, weights, sign):
    """Reconstruct every pair from normalized cuts with A0 on the zero side."""
    N = 2*n+2
    for s, w in weights.items():
        require(s and tuple(sorted(set(s))) == s and 0 < s[0] <= s[-1] < N
                and sign(w) > 0, "invalid cut or weight")
    return [[sum((w for s, w in weights.items() if (u in s) != (v in s)), ZERO)
             for v in range(N)] for u in range(N)]


def pentagons(d, sign):
    """Return all strictly positive (3 plus, 2 minus) hypermetric witnesses."""
    bad = []
    for sub in combinations(range(len(d)), 5):
        for neg in combinations(sub, 2):
            v = sum(((-1 if (i in neg) != (j in neg) else 1)*d[i][j]
                     for i, j in combinations(sub, 2)), ZERO)
            if sign(v) > 0:
                bad.append((sub, neg, v))
    return bad


def validate(n, gamma, d, den, sign, tariff=None, tight=False):
    """All constraints multiplied through by den > 0. None means mass LP."""
    r, rho = n+1, Q(6)/(gamma*n)
    require(sign(den) > 0, "nonpositive denominator")
    for u, v in product(range(2*r), repeat=2):
        require(sign(d[u][v]) >= 0 and sign(d[u][v]-d[v][u]) == 0 and
                (u != v or sign(d[u][v]) == 0), "semimetric")
        for w in range(2*r):
            require(sign(d[u][v]+d[v][w]-d[u][w]) >= 0, "triangle")
    c = [row[r:] for row in d[:r]]
    require(sign(c[0][n]+c[n][0]-(1+gamma)*den) >= 0, "h1")
    require(sign(den-c[0][0]-c[n][n]) >= 0, "h2")
    for i, j in product(range(r), repeat=2):
        route = d[0][i]+d[i][n]+d[r][r+j]+d[r+j][r+n]
        require(sign(den-route) >= 0, "h3")
        require(sign(c[i][j]-gamma*den/2) >= 0 and sign(den-c[i][j]) >= 0, "lo/hi")
    for start in (0, r):
        for i in range(n):
            require(sign(den-n*d[start+i][start+i+1]) >= 0, "h4")
    pairs = []
    for i, j in cells(n):
        a, b = c[i][j], c[i+1][j+1]
        h = a if sign(b-a) >= 0 else b
        m = c[i][j+1]+c[i+1][j]-a-b
        require(sign(rho*h-d[r+j][r+j+1]) >= 0, "hl B")
        for z in (1, -1):
            require(sign(rho*h-d[i][i+1]-z*(a-b)) >= 0, "hl A")
        if tariff is not None:
            slack = sign(tariff*h-m)
            require(slack == 0 if tight else slack >= 0, "cell")
        pairs.append((m, h))
    require(sign(sum((m for m, _ in pairs), ZERO)-gamma*den) >= 0, "total premium")
    return pairs


def rational_primal(n, gamma, root, mass):
    """Independent Q witness arbitrarily near the algebraic solution."""
    total = sum(p(root.lo) for p in mass)
    scaled = [Poly(gamma*p(root.lo)/total) for p in mass]

    def sign(p):
        require(len(p.c) <= 1, "nonconstant rational primal")
        return (p(0) > 0)-(p(0) < 0)

    cuts = cut_terms(n, gamma, ONE, scaled)
    d = cut_metric(n, cuts, sign)
    pairs = validate(n, gamma, d, ONE, sign)
    top = max(m(0)/h(0) for m, h in pairs)
    validate(n, gamma, d, ONE, sign, top)
    require(0 <= top-root.lo < Q(1, 10**20) and top <= HALF and root.f(top) >= 0, "rational enclosure")
    return top, cuts


def certify(n, gamma):
    gamma = exact(gamma)
    root, den, mass, y = construct(n, gamma)
    weights = dual_weights(n, den, y)
    constant = check_dual(n, gamma, root, weights)
    require(constant == sum(mass, ZERO)-gamma*den, "inconsistent dual polynomial")
    cuts = cut_terms(n, gamma, den, mass)
    d = cut_metric(n, cuts, root.sign)
    pairs = validate(n, gamma, d, den, root.sign, T, tight=True)
    require(all(root.sign(m-p) == 0 for (m, _), p in zip(pairs, mass)), "curvatures")
    require(not pentagons(d, root.sign), "pentagonal violation")
    if n == 2 and gamma == 1:
        expected = {(3, 4, 5): HALF, (2, 5): Q(1, 10), (1, 2, 5): Q(3, 20),
                    (2, 4, 5): Q(3, 20), (1, 2, 4, 5): Q(1, 10)}
        require(root.lo == Q(2, 5) and d[1][4](root.lo) == Q(4, 5)
                and {s: w(root.lo) for s, w in cuts.items()} == expected, "CUT6 anchor")
    top, rational_cuts = rational_primal(n, gamma, root, mass)
    return root, den, cuts, weights, constant, top, rational_cuts


def mass_formula(n):
    """Maximum sum of diagonal minima divided by n^2, for n >= 2."""
    require(type(n) is int and n >= 2, "invalid grid")
    k = (n+3)//4
    loss = n-HALF+sum((n-2*i)*(1-Q(4*i, n)) for i in range(1, k))
    return 1-loss/(n*n)


def check_mass(n):
    """Certify the discrete formula using weighted routes for each cell.

    Index p has a_p = A(0,p) after averaging. The route via the far
    vertical at vertex (i,j) uses a_(n-i) and a_(n-j).
    """
    k = (n+3)//4
    h, width = n-k, n-2*k
    mix = Q(width+1, 2*width) if width else Q(0)
    a = [min(Q(i, n), Q(1, 4))+max(Q(0), Q(i, n)-Q(3, 4)) for i in range(n+1)]
    require(all(a[i]+a[n-i] == HALF for i in range(n+1)) and
            all(0 <= a[i+1]-a[i] <= Q(1, n) for i in range(n)), "plateau")
    coeff = [Q(0)]*(n+1)
    total = Q(0)
    for i, j in cells(n):
        routes = ((i, j), (n-1-i, n-1-j), (n-i, n-j), (i+1, j+1))
        if k <= i < h and k <= j < h:
            weights = ((1-mix)/2, (1-mix)/2, mix/2, mix/2)
        else:
            z = Q(1) if i+j < n-1 else HALF if i+j == n-1 else Q(0)
            weights = (z, 1-z, Q(0), Q(0))
        require(sum(weights) == 1 and min(weights) >= 0, "route simplex")
        best = min(HALF+a[u]+a[v] for u, v in routes)
        # Both routes to both vertices are attained as a minimum by this grid.
        actual = min(1-abs(a[i+r]+a[j+r]-HALF) for r in (0, 1))
        require(actual == best, "route minimum")
        total += actual
        for (u, v), weight in zip(routes, weights):
            if weight:
                require(best == HALF+a[u]+a[v], "positive price on slack route")
                coeff[u] += weight
                coeff[v] += weight
    upper = Q(n*n, 2)
    for i in range((n+1)//2):
        extra = coeff[i]-coeff[n-i]
        require(extra >= 0 and (extra == 0 or i < k), "paired route weights")
        upper += HALF*coeff[n-i]+extra*Q(i, n)
    if n % 2 == 0:
        upper += coeff[n//2]/4
    require(upper == total == n*n*mass_formula(n), "mass dual gap")
    if n % 4 == 0:
        require(total == Q(43*n*n, 48)-Q(n, 2)+Q(1, 6), "quarter-grid sum")
    return total/(n*n)


def continuum_mass():
    """Subtract the integral of (1-2x)(1-4x) on the outer quarter from 1."""
    u = Q(1, 4)
    loss = u-3*u*u+Q(8, 3)*u**3
    # Independent 3 by 3 region integral of |a(x)+a(y)-1/2|.
    regions = 4*Q(1, 8)*Q(1, 8)+2*u*u*u+2*u*u*(u/3)
    require(loss == regions == Q(5, 48), "continuum")
    return 1-loss


def separate_cut_cone(distances):
    """Decompose a rational semimetric or give a separating linear functional.

    Maximize total pair coverage by cuts without exceeding any price. A
    positive shortfall yields a separator by subtracting the all-ones vector
    from the dual pair prices. Enumerating cuts is exponential.
    """
    from complementary_cap_presolve import LP, Row
    from exact_lp import solve

    d = [list(map(exact, row)) for row in distances]
    n = len(d)
    require(2 <= n <= 10 and all(len(row) == n for row in d), "expected 2 to 10 points")
    for i, j in product(range(n), repeat=2):
        require(d[i][j] == d[j][i] and d[i][j] >= 0 and (i != j or not d[i][j]),
                "bad distance")
        require(all(d[i][j] <= d[i][k]+d[k][j] for k in range(n)), "outside MET")
    pairs = list(combinations(range(n), 2))
    sets = [s for size in range(1, n) for s in combinations(range(1, n), size)]
    cost = tuple(len(s)*(n-len(s)) for s in sets)
    rows = tuple(Row({k: 1 for k, s in enumerate(sets) if (i in s) != (j in s)}, d[i][j])
                 for i, j in pairs)
    opt = solve(LP(cost, rows))
    if opt.value == sum(r.b for r in rows):
        cuts = {s: v for s, v in zip(sets, opt.x) if v}
        for i, j in pairs:
            require(d[i][j] == sum(v for s, v in cuts.items() if (i in s) != (j in s)),
                    "inexact cut decomposition")
        return cuts, None
    sep = {p: v-1 for p, v in zip(pairs, opt.y)}
    require(sum(sep[i, j]*d[i][j] for i, j in pairs) < 0, "no separation")
    for s in sets:
        require(sum(sep[i, j] for i, j in pairs if (i in s) != (j in s)) >= 0,
                "invalid separating half-space")
    return None, sep
