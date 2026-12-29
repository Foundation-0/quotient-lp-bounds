#!/usr/bin/env python3
"""Offline spherical cubature certificates. All proof arithmetic is integer or Fraction."""
import argparse
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations, combinations_with_replacement, permutations, product
import json
from math import comb, factorial, prod
from pathlib import Path

DATA = Path(__file__).resolve().parent / 'results'
BOX_FILE = DATA / 'design_boxes.json'
BOX_HASH = '6de070966888b99df12d465cf7e45bbec744658f2dafaaa105cbbcea417c7e68'


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def sphere(e):
    """Uniform probability on the unit sphere. Gaussian radial moments cancel."""
    if any(i % 2 for i in e):
        return F(0)
    return F(prod(prod(range(1, i, 2)) for i in e),
             prod(range(len(e), len(e) + sum(e), 2)))


def monomials(d, t):
    for k in range(1, t + 1):
        for idx in combinations_with_replacement(range(d), k):
            yield tuple(idx.count(j) for j in range(d))


def cyclic_moments(t, order):
    # Write w=x+iy. Antipodes kill odd degree, C_order kills w^p conjugate(w)^q
    # unless the order divides p-q. Remove pairs with w conjugate(w) = 1-z^2.
    # The nonconstant azimuthal Fourier modes have sphere mean zero.
    for k in range(2, t + 1, 2):
        yield {(0, 0, k): 1}, F(1, k + 1)
        for m in range(order, k + 1, order):
            for parity in (0, 1):
                yield {(m-j, j, k-m): (-1)**(j//2) * comb(m, j)
                       for j in range(parity, m+1, 2)}, F(0)


def independent(row, basis):
    """Exact elimination over Q. Keys are monomial exponents."""
    row = {k: F(v) for k, v in row.items() if v}
    while row:
        key = max(row)
        coeff = row[key]
        if key not in basis:
            basis[key] = {k: v / coeff for k, v in row.items()}
            return True
        for k, v in basis[key].items():
            u = row.get(k, 0) - coeff * v
            if u:
                row[k] = u
            else:
                row.pop(k, None)
    return False


def tetra_moments(t):
    # Average over cyclic permutations and the four sign patterns of product +1.
    # Only monomials with all exponents of the same parity survive. Dependence
    # after reducing z^2 to 1-x^2-y^2 implies dependence on the unit sphere.
    basis = {}
    for e in monomials(3, t):
        if len({i % 2 for i in e}) != 1:
            continue
        poly = Counter(e[j:] + e[:j] for j in range(3))
        if e != min(poly):
            continue
        target = 3 * sphere(e)
        row = Counter({(0, 0, 0): -target})
        for (a, b, c), v in poly.items():
            h = c//2
            for i in range(h+1):
                for j in range(h-i+1):
                    row[a+2*i, b+2*j, c % 2] += (
                        v * (-1)**(i+j) * comb(h, i) * comb(h-i, j))
        if independent(row, basis):
            yield poly, target


def moments(group, d, t):
    if group in ('C3+inversion', 'C5+inversion'):
        require(d == 3, 'cyclic dimension')
        yield from cyclic_moments(t, int(group[1]))
    elif group == 'tetrahedral':
        require(d == 3, 'tetrahedral dimension')
        yield from tetra_moments(t)
    else:
        require(group == 'identity', 'unknown action')
        for e in monomials(d, t):
            if e[-1] < 2:  # x_d^2 = 1 - sum_{j<d} x_j^2
                yield {e: 1}, sphere(e)


def separate(group, rows, r):
    if group in ('C3+inversion', 'C5+inversion'):
        z = sorted(abs(p[2]) for p in rows)
        require(z[0] > r and z[-1] + r < 1 and
                all(y-x > 2*r for x, y in zip(z, z[1:])), 'overlapping latitudes')
        return 2 * int(group[1]) * len(rows)
    if group == 'tetrahedral':
        rows = [tuple(s[j]*p[(j+k) % 3] for j in range(3))
                for p in rows for k in range(3)
                for s in product((1, -1), repeat=3) if prod(s) == 1]
    for p, q in combinations(rows, 2):
        require(any(abs(x-y) > 2*r for x, y in zip(p, q)), 'overlapping nodes')
    return len(rows)


def precondition(j, scale):
    """Truncated Gauss-Jordan only proposes an integer preconditioner."""
    m = len(j)
    bits = scale.bit_length() - 1
    require(scale == 1 << bits, "use binary scaling")
    aug = [row + [scale * (a == b) for b in range(m)] for a, row in enumerate(j)]
    for a in range(m):
        b = max(range(a, m), key=lambda i: abs(aug[i][a]))
        aug[a], aug[b] = aug[b], aug[a]
        p = aug[a][a]
        require(p != 0, 'singular pivot')
        tail = [x * scale // p for x in aug[a][a+1:]]
        aug[a][a+1:] = tail
        for i, row in enumerate(aug):
            q = row[a]
            if i != a and q:
                row[a+1:] = [x - ((q*y) >> bits) for x, y in zip(row[a+1:], tail)]
    return [row[m:] for row in aug]


def contraction(j, residual, hessian, radius, scale):
    """Krawczyk test in the infinity norm, with entrywise outward rounding.

    J(mid) lies in [j,j+1]/scale. Function values at mid are exact.
    Bound the row sums of J(x)-J(mid) by radius * hessian on the box.
    If C=A/scale, ||I-CJ|| <= q < 1 ensures C invertible. The map
    x -> x-CF(x) is a contraction strictly into the box if q+eta/r < 1.
    """
    m = len(j)
    require(m > 0 and all(len(row) == m for row in j), 'nonsquare system')
    require(radius > 0 and len(residual) == m, 'invalid box')
    a = precondition(j, scale)
    cols = list(zip(*j))
    err = max(sum(abs(sum(map(int.__mul__, row, col)) - scale**2*(i == k))
                  for k, col in enumerate(cols)) for i, row in enumerate(a))
    norm = F(max(sum(map(abs, row)) for row in a), scale)
    q = F(err, scale**2) + norm * (F(m, scale) + hessian * radius)
    eta = norm * max(map(abs, residual))
    ratio = q + eta / radius
    require(ratio < 1, 'Krawczyk inclusion fails')
    # Round each reported upper bound up, independently.
    def upper(x):
        return str(F(-((-x.numerator * 10**18)//x.denominator), 10**18))
    return {'equations': m, 'q_upper': upper(q), 'eta_over_r_upper': upper(eta/radius),
            'ratio_upper': upper(ratio)}


def verify_box(box):
    d, n, t, group = (box[k] for k in ('d', 'n', 't', 'group'))
    center, D = box['center'], box['denominator']
    m, r = len(center), F(box['radius'])
    require(type(D) is int and D > 0 and r > 0 and m > 0, 'bad scales')
    require(all(len(p) == d and all(type(x) is int and abs(x)+r*D <= D for x in p)
                for p in center), 'outside unit cube')
    require(separate(group, [[F(x, D) for x in p] for p in center], r) == n, 'incorrect size')
    frozen = box['frozen']
    free = [i for i in range(d*m) if i not in frozen]
    require(len(frozen) + len(free) == m*d, 'invalid frozen indices')
    scale = 1 << (104 if t > 24 else 80)
    j, residual, h = [], [], 2*d
    for i, p in enumerate(center):
        residual.append(F(sum(x*x for x in p), D**2) - 1)
        j.append([2*p[k % d]*scale//D if k//d == i else 0 for k in free])
    # A monomial of degree k has sum of absolute Hessian entries <= k(k-1)
    # throughout the unit cube. All polynomial terms in one row are homogeneous.
    if group in ('C3+inversion', 'C5+inversion'):
        require(d == 3, 'cyclic dimension')
        h = cyclic_system(int(group[1]), t, center, D, free, scale, j, residual)
    else:
        powers = [[[x**i for i in range(t+1)] for x in p] for p in center]
        for poly, target in moments(group, d, t):
            k = sum(next(iter(poly)))
            require(all(sum(e) == k for e in poly), 'inhomogeneous polynomial')
            h = max(h, m*k*(k-1)*sum(map(abs, poly.values())))
            row, value = [0]*(d*m), 0
            for e, coeff in poly.items():
                for i, p in enumerate(powers):
                    terms = [p[u][v] for u, v in enumerate(e)]
                    value += coeff * prod(terms)
                    for u, v in enumerate(e):
                        if v:
                            row[d*i+u] += coeff*v*p[u][v-1]*prod(terms[:u])*prod(terms[u+1:])
            residual.append(F(value, D**k) - m*target)
            denom = D**(k-1)
            j.append([row[u]*scale//denom for u in free])
    proof = contraction(j, residual, h, r, scale)
    return dict(group=group, d=d, n=n, t=t, radius=str(r), frozen=len(frozen), **proof)


# The next tests use the identity
# ||E_X x^tensor(k) - E_sphere x^tensor(k)||^2 =
# E_{x,y in X}(x.y)^k - E_sphere x_1^k.
# Indeed, integration against the uniform tensor is constant on unit vectors.
def pair_moments(d, t, points, metric=()):
    n = len(points)
    require(n > 0 and n == len(set(points)), 'empty or repeated point')
    width = len(points[0])
    metric = metric or (1,) * width
    require(len(metric) == width and min(metric) > 0, 'bad metric')
    basis = {}
    for x in points:
        require(len(x) == width, 'unequal dimensions')
        independent(dict(enumerate(x)), basis)
    require(len(basis) == d, 'wrong span')
    weighted = [tuple(a*b for a, b in zip(x, metric)) for x in points]
    norms = [sum(a*b for a, b in zip(x, y)) for x, y in zip(weighted, points)]
    require(min(norms) > 0, 'zero point')
    # F4 has two lengths. Check antipodality and all even powers in Q.
    mixed = len(set(norms)) > 1
    if mixed:
        require(set(points) == {tuple(-a for a in x) for x in points}, 'need antipodes')
    hist = Counter()
    for i, x in enumerate(weighted):
        for j, y in enumerate(points[:i+1]):
            dot = sum(a*b for a, b in zip(x, y))
            key = F(dot*dot, norms[i]*norms[j]) if mixed else dot
            hist[key] += 1 if i == j else 2
    if mixed:
        require(hist[1] == 2*n, 'collinear directions repeated')
    for k in range(2 if mixed else 1, t+1, 2 if mixed else 1):
        power = k//2 if mixed else k
        total = sum(count*z**power for z, count in hist.items())
        expected = n*n*sphere((k,)+(0,)*(d-1))*(1 if mixed else norms[0]**k)
        require(total == expected, f'nonzero tensor defect at degree {k}')
    return {'n': n, 'rank': len(basis), 'norm_squared': sorted(set(norms)),
            'histogram_kind': 'squared cosine' if mixed else 'unscaled dot',
            'histogram': {str(x): cnt for x, cnt in sorted(hist.items())}}


def phi_mul(x, y):
    a, b = x
    c, d = y
    return a*c+b*d, a*d+b*c+b*d  # phi^2 = phi + 1


def phi_dot(x, y):
    u = [phi_mul(a, b) for a, b in zip(x, y)]
    return sum(a for a, _ in u), sum(b for _, b in u)


def phi_shell(d, t, is_ico):
    # Coordinates are in Z[phi], phi=(1+sqrt(5))/2.
    if is_ico:
        seed, n = ((0, 0), (1, 0), (0, 1)), 12
    else:
        seed = ((0, 0),)*(d-3) + ((1, 0), (0, 1), (-1, 1))
        n = {3: 30, 4: 120}[d]
    points = set()
    for p in permutations(range(d)):
        if sum(i > j for i, j in combinations(p, 2)) % 2 == 0:
            for signs in product((-1, 1), repeat=d):
                points.add(tuple((s*seed[i][0], s*seed[i][1]) for i, s in zip(p, signs)))
    if not is_ico:
        points.update(tuple((2*s*(i == j), 0) for i in range(d))
                      for j in range(d) for s in (-1, 1))
        if d == 4:
            points.update(tuple((s, 0) for s in signs) for signs in product((-1, 1), repeat=d))
    norm = (2, 1) if is_ico else (4, 0)
    require(len(points) == n and all(phi_dot(x, x) == norm for x in points), 'golden shell')
    hist = Counter(phi_dot(x, y) for x in points for y in points)
    powers = dict.fromkeys(hist, (1, 0))
    for k in range(1, t+1):
        powers = {x: phi_mul(x, v) for x, v in powers.items()}
        scalar = n*n*sphere((k,)+(0,)*(d-1))
        for j in (0, 1):
            require(sum(c*powers[x][j] for x, c in hist.items()) == scalar*powers[norm][j],
                    'golden tensor defect')
    return {'n': n, 'norm_squared': norm, 'histogram_kind': 'dot in basis (1,phi)',
            'histogram': [[a, b, v] for (a, b), v in sorted(hist.items())]}


def pair_axes(d, a=1, b=1):
    return [tuple(a*s*(j == u)+b*h*(j == v) for j in range(d))
            for u, v in combinations(range(d), 2) for s, h in product((-1, 1), repeat=2)]


def schlaefli():
    # Coordinates before normalization: multiply the first five entries by sqrt(3).
    cube = [s+(1,) for s in product((-1, 1), repeat=5) if prod(s) == 1]
    axes = [tuple(2*s*(i == j) for i in range(5))+(-2,) for s in (-1, 1) for j in range(5)]
    points = [(0,)*5+(4,)] + axes + cube
    # Interval Newton on x^2-3 using midpoint 7/4. The same root is shared by
    # all coordinates. The positive metric handles the exact substitution.
    lo, hi = F(17, 10), F(9, 5)
    mid = (lo+hi)/2
    a, b = [mid-(mid*mid-3)/(2*x) for x in (lo, hi)]
    require(lo < a <= b < hi, 'sqrt(3) inclusion')
    proof = pair_moments(6, 4, points, (3,)*5+(1,))
    proof.update(box=[str(lo), str(hi)], newton_image=[str(a), str(b)],
                 polynomial='X^2-3', metric=[3]*5+[1], points=points)
    return proof


def shells():
    out = []
    def add(label, d, t, n, proof):
        require(proof['n'] == n, f'{label} size')
        out.append(dict(label=label, d=d, t=t, **proof))
    for d in range(3, 17):
        a = [tuple((j == u)-(j == v) for j in range(d+1))
             for u, v in permutations(range(d+1), 2)]
        add('A', d, 3, d*(d+1), pair_moments(d, 3, a))
        t = 5 if d == 4 else 3
        add('D', d, t, 2*d*(d-1), pair_moments(d, t, pair_axes(d)))
    add('icosahedron', 3, 5, 12, phi_shell(3, 5, True))
    add('H3', 3, 5, 30, phi_shell(3, 5, False))
    add('H4', 4, 11, 120, phi_shell(4, 11, False))
    f4 = (pair_axes(4) + list(product((-1, 1), repeat=4)) +
          [tuple(s*2*(i == j) for i in range(4)) for s in (-1, 1) for j in range(4)])
    add('F4', 4, 7, 48, pair_moments(4, 7, f4))
    e8 = pair_axes(8, 2, 2) + [s for s in product((-1, 1), repeat=8) if prod(s) == 1]
    e7 = [x for x in e8 if x[0] == x[1]]
    e6 = [x for x in e7 if x[1] == x[2]]
    gosset = [(x[0]-1, x[1]+1) + x[2:] for x in e8 if x[0]-x[1] == 2]
    add('E6', 6, 5, 72, pair_moments(6, 5, e6))
    add('E7', 7, 5, 126, pair_moments(7, 5, e7))
    add('E8', 8, 7, 240, pair_moments(8, 7, e8))
    add('Gosset', 7, 5, 56, pair_moments(7, 5, gosset))
    add('Schlaefli', 6, 4, 27, schlaefli())
    return out


# Per d, three multiplicities and centers of squared coordinates times 10^15.
# Zero entries fill unused positions. Signed permutations give a single orbit.
ORBIT_SEEDS = (
    (1, 1, 1, 750383549881924, 178522012776102, 71094437341975), # 3
    (1, 1, 2, 672490014253974, 198623585230306, 64443200257860), # 4
    (1, 1, 3, 610859749018892, 212059608703632, 59026880759159), # 5
    (1, 1, 4, 560385755420053, 221536226434193, 54519504536439), # 6
    (1, 1, 5, 517912229901507, 228574943516198, 50702565316459), # 7
    (1, 1, 6, 481353074358951, 234105130897510, 47423632457256), # 8
    (1, 1, 7, 449244652338812, 238745339640609, 44572858288654), # 9
    (1, 1, 8, 420492519830346, 242956150532720, 42068916204617), # 10
    (1, 1, 9, 394203528674129, 247144609155759, 39850206907790), # 11
    (1, 1, 10, 369530721084748, 251777744525748, 37869153438950), # 12
    (1, 1, 11, 345403849204642, 257623943136101, 36088382514478), # 13
    (1, 1, 12, 319428590760066, 266834225656583, 34478098631946), # 14
    (1, 1, 12, 301507319615294, 264298160613654, 36182876647588), # 15
    (1, 2, 13, 316567820304822, 169264340376584, 26531038380155), # 16
    (1, 2, 14, 302612160141839, 168952775187233, 25677306391693), # 17
    (1, 2, 15, 289474739025669, 168706080347934, 24874206685231), # 18
    (1, 2, 16, 277000603440728, 168553820157779, 24118234765232), # 19
    (1, 2, 17, 265038493182285, 168530414420949, 23405922233872), # 20
    (1, 2, 18, 253426950958607, 168681036391026, 22733943125519), # 21
    (1, 2, 19, 241970589506078, 169072691097401, 22099159384164), # 22
    (1, 2, 20, 230388505936064, 169819489700489, 21498625733148), # 23
    (1, 2, 21, 218166204907297, 171156582957545, 20929553770362), # 24
    (1, 2, 22, 203878748916821, 173779687751686, 20389176162719), # 25
    (1, 3, 22, 224332321074096, 129042485795742, 17660919160849), # 26
    (1, 3, 23, 216868552385824, 128507756111577, 17287312142585), # 27
    (1, 3, 24, 209629929555309, 128033906679327, 16927847933613), # 28
    (1, 3, 25, 202566726774692, 127628227537380, 16581943624527), # 29
    (1, 3, 26, 195624432568976, 127300570933947, 16248994408815), # 30
    (1, 3, 27, 188738887822202, 127064889553910, 15928386796891), # 31
    (1, 3, 28, 181827705288205, 126942045755596, 15619505623036), # 32
    (1, 3, 29, 174773108861767, 126965526707403, 15321734862621), # 33
    (1, 3, 30, 167381746900433, 127194921069728, 15034449663013), # 34
    (1, 3, 31, 159265566676562, 127755926179504, 14756988864030), # 35
    (1, 3, 32, 149285310629450, 129026975378486, 14488555101097), # 36
    (1, 4, 32, 170111565428376, 103127650593545, 13043057256170), # 37
    (1, 4, 33, 165367112834052, 102729338424954, 12839864650489), # 38
    (1, 4, 34, 160675431175810, 102371902144258, 12642263536681), # 39
    (1, 4, 35, 156008805164480, 102059626837902, 12450076785255), # 40
    (1, 4, 36, 151333574892910, 101798530639946, 12263119515203), # 41
    (1, 4, 37, 146606261034854, 101597333545673, 12081200129256), # 42
    (1, 4, 38, 141766433463059, 101469254604080, 11904119687385), # 43
    (1, 4, 39, 136722091012531, 101435707705905, 11731668670868), # 44
    (1, 4, 40, 131314815159266, 101535111776101, 11563618443408), # 45
    (1, 4, 41, 125214423893499, 101849484396076, 11399698500541), # 46
    (1, 4, 42, 117405780104699, 102633632328596, 11239516442403), # 47
    (1, 5, 42, 137118336087982, 85678172583011, 10345019071356), # 48
)


def targets(d):
    return [F(1), F(3, d+2), F(15, (d+2)*(d+4))]


def signed_orbit(d, data):
    # By sign invariance odd powers vanish. Symmetric polynomials in the squared
    # coordinates of degree <=3 are spanned by products of p_1,p_2,p_3.
    # As p_1 is identically 1, matching p_2,p_3 suffices.
    counts, D, r, scale = data[:3], 10**15, F(1, 10**10), 1 << 80
    zeros = d - sum(counts)
    require(min(counts) > 0 and zeros >= 0, 'invalid multiplicity')
    x = [F(i, D) for i in data[3:]]
    require(x[0]+r < 1 and x[0]-x[1] > 2*r and x[1]-x[2] > 2*r and x[2] > r,
            'squared coordinates not separated')
    j, residual = [], []
    for k, goal in enumerate(targets(d), 1):
        residual.append(sum(a*y**k for a, y in zip(counts, x)) - goal)
        j.append([int(scale*k*a*y**(k-1)) for a, y in zip(counts, x)])
    proof = contraction(j, residual, 6*d, r, scale)
    n = 2**sum(counts) * factorial(d) // prod(factorial(u) for u in (*counts, zeros))
    return dict(label='B', d=d, n=n, t=7, multiplicities=counts, zeros=zeros,
                squared_center=list(map(str, x)), power_sums=list(map(str, targets(d))),
                radius=str(r), **proof)


def weighted(d):
    # Signed permutations of a unit vector with k equal nonzero entries give
    # p_2=1/k and p_3=1/k^2. Solve for the three orbit masses by interpolation.
    _, p, q = targets(d)
    for k in range(2, d):
        support = (1, k, d)
        z = [F(1, i) for i in support]
        masses = [(q-(b+c)*p+b*c)/((a-b)*(a-c))
                  for a, b, c in [z, z[1:]+z[:1], z[2:]+z[:2]]]
        if min(masses) >= 0:
            return check_masses(d, support, masses)
    raise ValueError('no positive cubature')


def check_masses(d, support, masses):
    require(len(set(support)) == len(support) == len(masses), 'support error')
    require(min(masses) >= 0 and min(support) >= 1 and max(support) <= d, 'invalid masses')
    require([sum(w*F(1, k)**j for k, w in zip(support, masses)) for j in range(3)]
            == targets(d), 'wrong weighted moments')
    orbits = []
    for k, w in zip(support, masses):
        if w:
            count = 2**k * comb(d, k)
            orbits.append(dict(k=k, count=count, mass=str(w), weight=str(w/count)))
    return dict(label='weighted B', d=d, n=sum(o['count'] for o in orbits), t=7, orbits=orbits)


def four_latitudes():
    # Four equal layers on S^4 must have p1=p3=0, p2=4/5, p4=12/35
    # for the four heights. Newton's identities force a negative constant
    # coefficient e4 and e1=e3=0. Such an even quartic cannot have four real roots.
    p2, p4 = 4*sphere((2, 0, 0, 0, 0)), 4*sphere((4, 0, 0, 0, 0))
    e2 = -p2/2
    e4 = -(p4+e2*p2)/4
    require(e4 < 0, 'obstruction failed')
    return dict(label='OBSTRUCTION', d=5, t=4, case='four equal layers',
                elementary_sums=['0', str(e2), '0', str(e4)])


def make_certificates(boxes):
    b = [signed_orbit(d, data) for d, data in enumerate(ORBIT_SEEDS, 3)]
    require(len(b) == 46, 'unsigned dimension gap')
    # Keep the determinant +1 half of B3. Even exponents give the same
    # mean as B3, mixed parity vanishes by paired sign changes. Three odd
    # exponents need to be distinct for the alternating sum to survive,
    # requiring degree at least 1+3+5 = 9.
    require(b[0]['n'] == 48 and b[0]['multiplicities'] == (1, 1, 1), 'snub orbit')
    snub = dict(b[0], label='McLaren rotation subgroup', n=24)
    return dict(shells=shells(), signed=b, snub=snub,
                weighted=[weighted(d) for d in range(3, 49)],
                obstruction=four_latitudes(), height=latitude_bound(), boxes=[verify_box(box) for box in boxes])


# Gräf's and Womersley's numerical tables agree at strengths 23, 27, 35, 39.
# N1 is relative to those lists and to Womersley alone at 47. No minimality claim is made.
TABLE_SIZES = {23: 278, 27: 380, 35: 632, 39: 782, 47: 1130}


def payloads(cert):
    lines = ['tag,d,t,n,family,reference_n_if_improved']
    rows = [*cert['boxes'], *cert['shells'], cert['snub'], *cert['signed'], *cert['weighted']]
    for row in rows:
        d, t, n = row['d'], row['t'], row['n']
        label = row.get('label', row.get('group'))
        baseline = TABLE_SIZES.get(t, '') if d == 3 else ''
        if baseline:
            require(n < baseline, 'no strict improvement')
            row['reference_n'] = baseline
        row['tag'] = 'N1' if baseline else 'N0'
        lines.append(f"{row['tag']},{d},{t},{n},{label},{baseline}")
    return {'design_certificates.json': (json.dumps(cert, indent=2, sort_keys=True)+'\n').encode(),
            'design_index.csv': ('\n'.join(lines)+'\n').encode()}


def read_boxes(raw):
    # A one-unit edit can still describe a mathematically valid nearby box.
    # Pin the published witness separately from proving all its equations.
    require(sha256(raw).hexdigest() == BOX_HASH, 'box data changed')
    return json.loads(raw)


def check_bytes(actual, expected):
    require(actual == expected, 'certificate mismatch')


def mutations(boxes, payload):
    count = 0

    def reject(test, *args):
        nonlocal count
        try:
            test(*args)
        except ValueError:
            count += 1
            return
        raise RuntimeError(f'accepted mutation in {test.__name__}')

    raw = BOX_FILE.read_bytes()
    for b in boxes:
        reject(verify_box, dict(b, n=b['n']+1))
        reject(verify_box, dict(b, center=[b['center'][1]]+b['center'][1:]))
        reject(verify_box, dict(b, radius='0'))
        # Published data integrity, including a one-unit edit to a center.
        z = b['center'][0][0]
        changed = raw.replace(str(z).encode(), str(z+1).encode(), 1)
        require(changed != raw, 'ineffective mutation')
        reject(read_boxes, changed)
    for d, seed in enumerate(ORBIT_SEEDS, 3):
        reject(signed_orbit, d, (*seed[:3], seed[3]+10**8, *seed[4:]))
        rules = weighted(d)['orbits']
        bad = [F(o['mass']) for o in rules]
        bad[0] += F(1, 10000)
        bad[-1] -= F(1, 10000)
        reject(check_masses, d, [o['k'] for o in rules], bad)
    for d in range(3, 17):
        reject(pair_moments, d, 3, pair_axes(d)[:-1])
    small = next(b for b in boxes if b['t'] == 8)
    reject(verify_box, dict(small, radius='1/1000000000000000000000000000000000000000000000000000000000000000000000'))
    reject(verify_box, dict(small, frozen=[0]))
    reject(verify_box, dict(small, group='identity'))
    reject(verify_box, dict(small, denominator=small['denominator']*2))
    reject(contraction, [[0]], [F(0)], 0, F(1), 1024)
    reject(contraction, [[1024]], [F(2)], 0, F(1), 1024)
    for data in payload.values():
        reject(check_bytes, data[:-2], data)
        reject(check_bytes, data + b' ', data)
        reject(check_bytes, data.replace(b'N1', b'N0', 1), data)
    reject(latitude_bound, F(1))
    print(f'spherical mutations rejected={count}')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--generate', action='store_true',
                        help='derive the proof summaries from the pinned input boxes')
    parser.add_argument('--mutations', action='store_true')
    args = parser.parse_args()
    boxes = read_boxes(BOX_FILE.read_bytes())
    cert = make_certificates(boxes)
    payload = payloads(cert)
    for name, contents in payload.items():
        path = DATA / name
        if args.generate:
            path.write_bytes(contents)
        check_bytes(path.read_bytes(), contents)
    print(f"spherical OK boxes={len(boxes)} shells={len(cert['shells'])} "
          f"signed={len(cert['signed'])} weighted={len(cert['weighted'])} "
          "McLaren=1 obstructions=2 table_improvements=5")
    if args.mutations:
        mutations(boxes, payload)


def cyclic_system(order, t, center, D, free, scale, j, residual):
    # Evaluate cyclic_moments and their derivatives as Gaussian integers.
    # This avoids expanding each high-degree binomial at every generator.
    m = len(center)
    wp, zp = [], []
    for x, y, z in center:
        w = [(1, 0)]
        for _ in range(t):
            u, v = w[-1]
            w.append((u*x-v*y, u*y+v*x))
        wp.append(w)
        zp.append([z**e for e in range(t+1)])
    hessian = 6
    for k in range(2, t+1, 2):
        den = D**(k-1)
        residual.append(F(sum(z[k] for z in zp), den*D) - F(m, k+1))
        j.append([k*zp[u//3][k-1]*scale//den if u % 3 == 2 else 0 for u in free])
        hessian = max(hessian, m*k*(k-1))
        for a in range(order, k+1, order):
            b = k-a
            hessian = max(hessian, m*k*(k-1)*2**(a-1))
            real, imag, row1, row2 = 0, 0, [], []
            for w, z in zip(wp, zp):
                x, y = w[a]
                real += x*z[b]
                imag += y*z[b]
                u, v = w[a-1]
                dx, dy = a*u*z[b], a*v*z[b]
                dz = b*z[b-1] if b else 0
                row1.extend((dx, -dy, x*dz))
                row2.extend((dy, dx, y*dz))
            for val, row in ((real, row1), (imag, row2)):
                residual.append(F(val, den*D))
                j.append([row[u]*scale//den for u in free])
    return hessian


def latitude_bound(a=F(247,250)):
    """Degree 21 in z². One sample must exceed a, forcing at least 65 heights."""
    rows = [[F((-1)**(i-j)*comb(2*i, i-j)*comb(2*i+2*j, 2*i), 4**i)
             for j in range(i+1)] for i in range(11)]
    y = [sum(c*a**j for j, c in enumerate(row)) for row in rows]
    p = [sum((4*i+1)*rows[i][j]*y[i] for i in range(j, 11)) for j in range(11)]
    shift = [sum(p[i]*comb(i, j)*a**(i-j) for i in range(j, 11)) for j in range(11)]
    s = [sum(x*y/(2*(i+j+k)+1) for i, x in enumerate(p) for j, y in enumerate(p))
         for k in (0, 1)]
    require(min(shift) > 0 and s[1] > a*s[0] and shift[0]**2 > 64*s[0],
            "height test failed")
    return dict(tag='OBSTRUCTION', d=3, t=43, excluded_full_orbits=43, order=11,
                cut=str(a), polynomial=list(map(str,p)), mass=list(map(str,s)),
                minimum_equal_samples=65)


if __name__ == '__main__':
    main()
