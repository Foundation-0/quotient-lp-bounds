#!/usr/bin/env python3
"""Exact check of the matrices and certificates in this folder.

Independent of the Lean proofs. Uses only fractions.Fraction from the standard
library: no floating point numbers, no assert statements. The output does not
depend on the interpreter flags. Exit status 0 means every check passed.
"""

from fractions import Fraction as F
from itertools import combinations
from math import isqrt
import sys


# --- linear algebra --------------------------------------------------------

def parse(rows):
    return [[F(x) for x in row.split()] for row in rows.split(";")]


def sos(terms):
    n = len(terms[0][1])
    return [[sum((w * v[i] * v[j] for w, v in terms), F(0)) for j in range(n)]
            for i in range(n)]


def pair(a, b):
    return sum((x * y for r, s in zip(a, b) for x, y in zip(r, s)), F(0))


def trace(a):
    return sum((a[i][i] for i in range(len(a))), F(0))


def quad(a, v):
    return sum((v[i] * a[i][j] * v[j] for i in range(len(v)) for j in range(len(v))), F(0))


def sub(a, idx):
    return [[a[i][j] for j in idx] for i in idx]


def block(a, x, b):
    top = [list(a[i]) + list(x[i]) for i in range(len(a))]
    return top + [[x[i][j] for i in range(len(a))] + list(b[j]) for j in range(len(b))]


def inertia(a):
    """(positive semidefinite, positive definite, rank) by exact elimination."""
    n = len(a)
    if any(a[i][j] != a[j][i] for i in range(n) for j in range(n)):
        return (False, False, -1)
    m = [list(r) for r in a]
    active, rank = list(range(n)), 0
    while active:
        if any(m[i][i] < 0 for i in active):
            return (False, False, rank)
        piv = next((i for i in active if m[i][i] > 0), None)
        if piv is None:
            ok = all(m[i][j] == 0 for i in active for j in active)
            return (ok, False, rank)
        active = [i for i in active if i != piv]
        rank += 1
        for i in active:
            f = m[i][piv] / m[piv][piv]
            for j in active:
                m[i][j] -= f * m[piv][j]
    return (True, rank == n, rank)


def psd(a):
    return inertia(a)[0]


def pd(a):
    return inertia(a)[1]


def completes(x, partial, hidden, strict=False):
    """x is a correlation matrix that agrees with partial off the hidden cells."""
    n = len(x)
    if any(x[i][i] != 1 for i in range(n)):
        return False
    for i in range(n):
        for j in range(n):
            if (i, j) not in hidden and (j, i) not in hidden and x[i][j] != partial[i][j]:
                return False
    return pd(x) if strict else psd(x)


def vanishes(z, hidden):
    return all(z[i][j] == 0 and z[j][i] == 0 for i, j in hidden)


# --- the matrices ----------------------------------------------------------

C4_HIDDEN = [(0, 2), (1, 3)]
C5_HIDDEN = [(0, 2), (0, 3), (1, 3), (1, 4), (2, 4)]
SIX_HIDDEN = [(0, 3), (1, 4), (2, 5)]


def c4(a, b, c, d, x=F(0), y=F(0)):
    return [[F(1), a, x, d], [a, F(1), b, y], [x, b, F(1), c], [d, y, c, F(1)]]


def phi(a, b, c, d):
    return 2 + 2 * a * b * c * d - (a * a + b * b + c * c + d * d)


def delta(a, b, c, d):
    return (4 * (1 - a * a) * (1 - b * b) * (1 - c * c) * (1 - d * d)
            - phi(a, b, c, d) ** 2)


def c4_chord(a, b, c, d):
    """A rational chord x completing both triangles, or None. No square roots."""
    p, q = a * b, c * d
    big_p, big_q = (1 - a * a) * (1 - b * b), (1 - c * c) * (1 - d * d)
    if p == q:
        return p
    if delta(a, b, c, d) >= 0:
        return p + ((q - p) ** 2 + big_p - big_q) / (2 * (q - p))
    if phi(a, b, c, d) >= 0:
        return p if big_p <= big_q else q
    return None


def c4_complete(a, b, c, d, x):
    if x * x == 1:
        return c4(a, b, c, d, x, b * c)
    return c4(a, b, c, d, x, (a * d + b * c - (a * c + b * d) * x) / (1 - x * x))


def c4_terms(q):
    return [(F(1), [q, F(-1), q, F(0)]), (F(1), [-q, F(0), q, F(-1)])]


def c5(r):
    return [[F(1), r, F(0), F(0), -r], [r, F(1), r, F(0), F(0)], [F(0), r, F(1), r, F(0)],
            [F(0), F(0), r, F(1), r], [-r, F(0), F(0), r, F(1)]]


def c5_terms(r):
    k = 4 * r * r - 1
    return [(k, [F(1), -2 * r, F(1), F(0), F(0)]),
            (F(1), [F(1), F(0), -k, 2 * r, F(0)]),
            (2 * r, [F(1), F(0), F(0), F(-1), 2 * r])]


def equi(rho):
    return [[F(1) if i == j else rho for j in range(3)] for i in range(3)]


def sym(r, x=F(0)):
    return [[x if i == j else r for j in range(3)] for i in range(3)]


SIGN = [[0, 1, -1], [-1, 0, 1], [1, -1, 0]]


def curl(r, diag=(F(0), F(0), F(0))):
    return [[diag[i] if i == j else r * SIGN[i][j] for j in range(3)] for i in range(3)]


def vec(s):
    return [F(x) for x in s.split()]


SYM_TERMS = [(F(2, 3), vec("1 1 1 -1 -1 -1")), (F(1, 2), vec("1 -1 0 1 -1 0")),
             (F(1, 6), vec("1 1 -2 1 1 -2"))]


def curl_terms(t):
    return [(1 / (6 * t), [3 * t, -3 * t, F(0), F(-1), F(-1), F(2)]),
            (1 / (2 * t), [t, t, -2 * t, F(1), F(-1), F(0)])]


TOEP_A = parse("1 1/2 1/4;1/2 1 1/2;1/4 1/2 1")
TOEP_B = parse("1 3/5 9/25;3/5 1 3/5;9/25 3/5 1")
TOEP_TERMS = [(F(5, 11), vec("11/10 0 -11/10 11/10 -19/10 11/10")),
              (F(5, 7), vec("77/100 -133/100 77/100 -1 0 1"))]


def cross(z):
    return [row[3:] for row in z[:3]]


def observed_cliques():
    hidden = set(SIX_HIDDEN)
    return [c for c in combinations(range(6), 3)
            if not any(p in hidden for p in combinations(c, 2))]


def band(r, e, y):
    return c4(r, r, r, y, e, e)


# --- checks ----------------------------------------------------------------

RESULTS = []


def check(name, ok, detail):
    RESULTS.append(bool(ok))
    print(f"{'PASS' if ok else 'FAIL'} {name}: {detail}")


def separated(a, b, c, d):
    """The chord intervals are disjoint, decided by integer square root brackets."""
    big_p, big_q = (1 - a * a) * (1 - b * b), (1 - c * c) * (1 - d * d)
    scale = 10 ** 9

    def upper(v):
        n = v * scale * scale
        return F(isqrt(n.numerator // n.denominator) + 1, scale)

    return abs(a * b - c * d) > upper(big_p) + upper(big_q)


def check_c4():
    grid = [F(-1), F(-4, 5), F(-1, 2), F(0), F(1, 3), F(7, 10), F(1)]
    tuples = [(a, b, c, d) for a in grid for b in grid for c in grid for d in grid]
    identity = all((a * b - c * d) ** 2 - (1 - a * a) * (1 - b * b)
                   - (1 - c * c) * (1 - d * d) == -phi(a, b, c, d) for a, b, c, d in tuples)
    check("c4 identity", identity, f"{len(tuples)} edge tuples")
    good = bad = 0
    ok = True
    for t in tuples:
        x = c4_chord(*t)
        if (x is not None) != (phi(*t) >= 0 or delta(*t) >= 0):
            ok = False
        if x is None:
            bad += 1
            ok = ok and separated(*t)
        else:
            good += 1
            ok = ok and completes(c4_complete(*t, x), c4(*t), C4_HIDDEN)
    check("c4 criterion", ok, f"{good} tuples completed by a rational chord, {bad} separated")
    r = F(3, 4)
    m = c4(r, r, r, -r)
    for q, bound in ((F(3, 4), F(17, 18)), (F(7, 10), F(33, 35))):
        z = sos(c4_terms(q))
        val = pair(z, m)
        s = trace(z) / (trace(z) - val)
        check(f"c4 certificate q={q}", inertia(z)[::2] == (True, 2) and vanishes(z, C4_HIDDEN)
              and val == 2 * (1 + 2 * q * q - 4 * q * r) and val < 0 and s == bound,
              f"pairing {val}, shrink factor at most {s}")


def path_product(r, keep):
    """Complete C5 minus a vertex: multiply edges along the remaining path."""
    edge = {(i, i + 1): r for i in range(4)}
    edge[(0, 4)] = -r
    out = [[F(1)] * 4 for _ in range(4)]
    for i, u in enumerate(keep):
        seen = {u: F(1)}
        todo = [u]
        while todo:
            p = todo.pop()
            for q in keep:
                key = (min(p, q), max(p, q))
                if q not in seen and key in edge:
                    seen[q] = seen[p] * edge[key]
                    todo.append(q)
        for j, v in enumerate(keep):
            out[i][j] = seen[v]
    return out


def check_c5():
    cheb = all(8 * r ** 4 - 8 * r ** 2 + 1 + r == (r + 1) * (2 * r - 1) * (4 * r * r - 2 * r - 1)
               for r in (F(-1), F(0), F(1, 2), F(4, 5), F(5, 6), F(1), F(3)))
    check("c5 factorisation", cheb, "T4(r) + r = (r+1)(2r-1)(4r^2-2r-1) at 7 points")
    gram = parse("1 0 0;4/5 3/5 0;7/25 24/25 0;-44/125 117/125 0;-4/5 36/65 3/13")
    x = [[sum(a * b for a, b in zip(u, v)) for v in gram] for u in gram]
    check("c5 completion r=4/5", completes(x, c5(F(4, 5)), C5_HIDDEN) and inertia(x)[2] == 3,
          "inner products of five rational unit vectors")
    for r in (F(1, 2), F(5, 6), F(9, 10)):
        z = sos(c5_terms(r))
        val = pair(z, c5(r))
        check(f"c5 certificate r={r}", psd(z) and vanishes(z, C5_HIDDEN)
              and val == -4 * r * (r + 1) * (4 * r * r - 2 * r - 1), f"pairing {val}")
    r = F(5, 6)
    check("c5 pairing r=5/6", pair(sos(c5_terms(r)), c5(r)) == F(-55, 81), "-55/81")
    ok = True
    for drop in range(5):
        keep = [v for v in range(5) if v != drop]
        hidden = [(i, j) for i, j in combinations(range(4), 2) if (keep[i], keep[j]) in C5_HIDDEN]
        ok = ok and completes(path_product(r, keep), sub(c5(r), keep), hidden, strict=True)
    check("c5 minus one vertex", ok, "5/5 induced matrices have a definite completion at r=5/6")


def check_sym():
    z = sos(SYM_TERMS)
    zc = cross(z)
    check("symmetric certificate", inertia(z)[::2] == (True, 3) and vanishes(z, SIX_HIDDEN)
          and pair(zc, zc) == 6, "three squares, zero on hidden cells, cross norm 6")
    cliques = observed_cliques()
    check("observed cliques", len(cliques) == 8, "8 triples with all pairs observed")
    for rho, r in ((F(-1, 4), F(3, 5)), (F(0), F(7, 10)), (F(1, 4), F(39, 50)),
                   (F(1, 2), F(17, 20))):
        full = block(equi(rho), sym(r), equi(rho))
        star = (2 + rho) / 3
        val = pair(z, full)
        best = block(equi(rho), sym(star, (4 * rho - 1) / 3), equi(rho))
        quads = all(phi(rho, r, rho, r) >= 0 for _ in combinations(range(3), 2))
        ok = (all(pd(sub(full, c)) for c in cliques) and quads and val == 4 * (2 + rho - 3 * r)
              and val < 0 and psd(best) and val * val / 24 == 6 * (r - star) ** 2
              and (1 + rho) / 2 - star ** 2 == (1 - rho) * (1 + 2 * rho) / 18)
        check(f"symmetric rho={rho} r={r}", ok,
              f"8/8 cliques definite, pairing {val}, best factor {star / r}, "
              f"distance {6 * (r - star) ** 2}")
    count = 0
    ok = True
    for rho in (F(-1, 4), F(0), F(1, 4), F(1, 2), F(9, 10)):
        for num in range(-20, 21):
            k = F(num, 20)
            x = block(equi(rho), sym(k * (2 + rho) / 3, k * (4 * rho - 1) / 3), equi(rho))
            ok = ok and psd(x)
            count += 1
    check("symmetric range", ok, f"{count} matrices with |r| <= (2+rho)/3 completed")
    rho, r = F(1, 4), F(39, 50)
    val = pair(z, block(equi(rho), sym(r), equi(rho)))
    step = -val / (2 * pair(zc, zc))
    moved = [[sym(r)[i][j] + step * zc[i][j] for j in range(3)] for i in range(3)]
    check("symmetric repair", step == F(3, 100) and psd(block(equi(rho), moved, equi(rho))),
          f"one step of length {step} gives a completion with zeros on the hidden cells")


def curl_fill(r, drop):
    """Hidden cells +-r/2 for the two matched pairs left after deleting a vertex."""
    i, j = [k for k in range(3) if k != drop % 3]
    s = SIGN[i][j] if drop >= 3 else -SIGN[i][j]
    diag = [F(0)] * 3
    diag[i], diag[j] = s * r / 2, -s * r / 2
    return diag


def check_curl():
    for rho, r, t in ((F(0), F(3, 5), F(3, 5)), (F(1, 4), F(9, 20), F(3, 5))):
        z = sos(curl_terms(t))
        val = pair(z, block(equi(rho), curl(r), equi(rho)))
        five = True
        for drop in range(6):
            keep = [v for v in range(6) if v != drop]
            hidden = [(i, j) for i, j in combinations(range(5), 2)
                      if (keep[i], keep[j]) in SIX_HIDDEN]
            x = sub(block(equi(rho), curl(r, curl_fill(r, drop)), equi(rho)), keep)
            part = sub(block(equi(rho), curl(r), equi(rho)), keep)
            five = five and len(hidden) == 2 and completes(x, part, hidden, strict=True)
        check(f"cyclic rho={rho} r={r}", five and inertia(z)[::2] == (True, 2)
              and vanishes(z, SIX_HIDDEN) and val < 0
              and val == (6 * t + 2 / t) * (1 - rho) - 12 * r,
              f"6/6 matrices of order five have a definite completion, pairing {val}")
    s = (6 * F(4, 7) + 2 / F(4, 7)) / (12 * F(3, 5))
    check("cyclic shrink bound", s == F(485, 504) and s * s > F(25, 27), f"at most {s}")
    count = 0
    ok = True
    for rho in (F(-1, 2), F(-1, 4), F(0), F(1, 4), F(3, 5)):
        for num in range(1, 41):
            r = F(num, 40)
            full = block(equi(rho), curl(r), equi(rho))
            if 3 * r * r <= (1 - rho) ** 2:
                ok = ok and psd(full)
            else:
                ok = ok and pair(sos(curl_terms(r / (1 - rho))), full) < 0
            count += 1
    check("cyclic threshold", ok, f"{count} pairs (rho, r) decided by 3r^2 <= (1-rho)^2")


def check_toeplitz():
    z = sos(TOEP_TERMS)
    zc = cross(z)
    check("unequal blocks certificate", inertia(z)[::2] == (True, 2) and vanishes(z, SIX_HIDDEN)
          and zc[0][1] == F(-19, 20) and zc[0][2] == F(11, 10), "cell weights 19/20 and 11/10")
    low = block(TOEP_A, curl(F(7, 25)), TOEP_B)
    high = block(TOEP_A, curl(F(29, 100)), TOEP_B)
    val = pair(z, high)
    s = (val + 12 * F(29, 100)) / (12 * F(29, 100))
    check("unequal blocks bracket", pd(low) and all(pd(sub(high, c)) for c in observed_cliques())
          and val == F(-7563, 308000) and s == F(354759, 357280),
          f"definite at 7/25, pairing {val} at 29/100, shrink factor at most {s}")
    r = F(7, 20)
    start = pair(z, block(TOEP_A, curl(r), TOEP_B))
    moved = [[curl(r)[i][j] + F(7, 100) * zc[i][j] for j in range(3)] for i in range(3)]
    check("unequal blocks repair", start == F(-229323, 308000)
          and pd(block(TOEP_A, moved, TOEP_B)) and moved[0][1] == F(567, 2000)
          and moved[0][2] == F(-273, 1000), f"pairing {start} at 7/20, definite after a 7/100 step")


def check_negative():
    grid = [F(i, 8) for i in range(9)]
    ok = all(psd([[F(1), a, a * b], [a, F(1), b], [a * b, b, F(1)]]) for a in grid for b in grid)
    check("three variables", ok, "81 pairs (a, b) completed by the product ab")
    count = 0
    ok = True
    for r in (F(-1, 2), F(0), F(3, 5), F(2, 3)):
        for e in (F(0), F(1, 24), F(1, 4)):
            for num in range(-16, 17):
                y = F(num, 16)
                want = ((r + e) ** 2 <= (1 + y) * (1 + r) and (r - e) ** 2 <= (1 - y) * (1 - r))
                ok = ok and psd(band(r, e, y)) == want
                count += 1
    check("four variables range", ok, f"{count} band matrices match the two inequalities")
    r = F(2, 3)
    check("four variables e=0", pd(band(F(3, 5), F(0), F(0))) and pd(band(r, F(0), F(-8, 15)))
          and psd(band(r, F(0), F(-1, 3))) and quad(band(r, F(0), F(0)), vec("1 -2 2 -1")) < 0
          and quad(band(r, F(0), F(-1, 3)), vec("1 -2 2 -1")) == 0, "at r=2/3 at most -1/3")
    e, v = F(1, 24), vec("8 -15 15 -8")
    check("four variables e=1/24", pd(band(r, e, F(-1, 3))) and psd(band(r, e, F(-11, 64)))
          and quad(band(r, e, F(0)), v) == -22 and quad(band(r, e, F(-11, 64)), v) == 0,
          "all observed entries positive, hidden entry at most -11/64")
    v = SYM_TERMS[0][1]
    base = quad(block(equi(F(0)), sym(F(3, 5)), equi(F(0))), v)
    check("six variables mean", base == F(-6, 5)
          and psd(block(equi(F(0)), sym(F(3, 5), F(-1, 5)), equi(F(0)))),
          "hidden cells average at most -1/5, attained")


def check_rejections():
    """Wrong claims that the tests above must reject."""
    r = F(3, 4)
    leak4 = sos([(F(2), c4_terms(r)[0][1]), c4_terms(r)[1]])
    flipped = [SYM_TERMS[0], (F(-1, 2), SYM_TERMS[1][1]), SYM_TERMS[2]]
    t5 = c5_terms(F(5, 6))
    leak5 = sos([t5[0], t5[1], (2 * t5[2][0], t5[2][1])])
    zero = sub(block(equi(F(0)), curl(F(3, 5)), equi(F(0))), [0, 1, 2, 3, 4])
    wrong_order = path_product(F(5, 6), [0, 2, 3, 4])
    cases = [
        ("no chord for (3/4,3/4,3/4,-3/4)", c4_chord(r, r, r, -r) is None),
        ("doubled weight leaks into a four cycle chord", not vanishes(leak4, C4_HIDDEN)),
        ("negative weight is not semidefinite", not psd(sos(flipped))),
        ("doubled weight leaks into a five cycle chord", not vanishes(leak5, C5_HIDDEN)),
        ("zeros do not complete the order five matrix", not psd(zero)),
        ("wrong vertex order does not match", not completes(
            wrong_order, sub(c5(F(5, 6)), [0, 1, 3, 4]), [(0, 2), (1, 2), (1, 3)])),
        ("zero is too large at r=2/3", not psd(band(F(2, 3), F(0), F(0)))),
        ("symmetric r=7/10 is not completed by -1/3", not psd(
            block(equi(F(0)), sym(F(7, 10), F(-1, 3)), equi(F(0))))),
        ("asymmetric matrix is rejected", not psd([[F(1), F(1, 2)], [F(1, 3), F(1)]])),
    ]
    for name, ok in cases:
        check("rejects", ok, name)


def repair_bounds(z, m, edges):
    """Each free pair occurs twice in the matrix pairing."""
    weights = [abs(z[i][j]) for i, j in edges]
    gap = -pair(z, m)
    return (gap / (2 * max(weights)), gap**2 / (4 * sum(x*x for x in weights)),
            gap / (2 * sum(weights)))


def signed_shift(a):
    n = len(a)
    return [[(-1 if (i == 0) != (j == 0) else 1) * a[i-1][j-1]
             for j in range(n)] for i in range(n)]


def bracket(bound, base, square, lo):
    """lo/1000 < bound/(base - sqrt(square)) < (lo+1)/1000."""
    left = base - 1000 * bound / lo
    right = base - 1000 * bound / (lo + 1)
    return 0 < left < right < base and left**2 < square < right**2 < base**2


def check_repairs():
    r, t = F(3, 4), F(5, 6)
    for n, m, z, hidden, expected, base, square, lo in [
            (4, c4(r, r, r, -r), sos(c4_terms(r)), C4_HIDDEN,
             (F(1, 6), F(1, 144), F(1, 24)), r, F(1, 2), 971),
            (5, c5(t), sos(c5_terms(t)), C5_HIDDEN,
             (F(11, 96), F(121, 43848), F(11, 468)), t - F(1, 4), F(5, 16), 966)]:
        edges = [(i, (i+1) % n) for i in range(n)]
        bounds = repair_bounds(z, m, edges)
        check(f"cycle {n} repair", psd(z) and vanishes(z, hidden) and bounds == expected
              and bracket(bounds[2], base, square, lo), f"{bounds}, ratio in ({lo},{lo+1})/1000")
        if n == 4:
            z = sos([(F(16), c4_terms(r)[0][1]), (F(25), c4_terms(F(3, 5))[1][1])])
        orbit = [z]
        for _ in range(n-1):
            orbit.append(signed_shift(orbit[-1]))
        avg = [[sum(a[i][j] for a in orbit) / n for j in range(n)] for i in range(n)]
        before = repair_bounds(z, m, edges)
        after = repair_bounds(avg, m, edges)
        target = ((F(4, 27), F(4, 729)) if n == 4 else (F(55, 468), F(605, 219024)))
        check(f"cycle {n} Reynolds", signed_shift(m) == m and signed_shift(avg) == avg
              and all(psd(a) and vanishes(a, hidden) and pair(a, m) == pair(z, m)
                      for a in orbit + [avg])
              and after[:2] == target and after[0] == n * after[2]
              and after[0] > before[0] and after[1] > before[1] and after[2] == before[2],
              f"{before} to {after}")

    t = F(3, 5)
    z = sos(curl_terms(t))
    m = block(equi(F(0)), curl(t), equi(F(0)))
    edges = [(i, j+3) for i in range(3) for j in range(3) if i != j]
    bounds = repair_bounds(z, m, edges)
    check("fixed blocks repair", psd(z) and vanishes(z, [(i, i+3) for i in range(3)])
          and bounds[0] == F(2, 15) and bounds[2] == F(1, 45)
          and bracket(bounds[2], t, F(1, 3), 981), f"{bounds}, ratio in (981,982)/1000")


def main():
    for f in (check_c4, check_c5, check_sym, check_curl, check_toeplitz, check_negative,
              check_rejections, check_repairs):
        f()
    print(f"{sum(RESULTS)}/{len(RESULTS)} checks passed")
    return 0 if all(RESULTS) else 1


if __name__ == "__main__":
    sys.exit(main())
