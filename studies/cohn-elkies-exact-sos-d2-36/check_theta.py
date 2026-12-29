"""Audit the density-one theta comparisons in results/gaussian_energy_bounds.csv.

All enclosures are computed from scratch with integers and Fraction. Inputs to
this comparison are the standard theta identities and the CSV's lower_exact
values. The auxiliary-function certificates are checked by the main verifier.
"""
import csv
from fractions import Fraction as F
from math import isqrt
from pathlib import Path


# Integer interval endpoints are in units of 1/S. All products here have
# nonnegative factors. Fractions are used at the input and output boundaries.
S = 10**112
LATTICES = {2: "A2", 8: "E8", 24: "Leech"}
ALPHAS = (F(1, 2), F(1), F(2))


def check(test, message):
    if not test:
        raise ValueError(message)


def ceil_div(a, b):
    return -(-a // b)


def mul(x, y):
    return x[0] * y[0] // S, ceil_div(x[1] * y[1], S)


def atan_inv(k, terms):
    # An even number of terms ends with a subtraction. The next term
    # gives an upper bound on the alternating series remainder.
    check(terms % 2 == 0, "atan parity")
    lo = sum(F((-1)**j, (2*j + 1) * k**(2*j + 1)) for j in range(terms))
    return lo, lo + F(1, (2*terms + 1) * k**(2*terms + 1))


def pi_bounds():
    a, b = atan_inv(5, 100)
    c, d = atan_inv(239, 30)
    return 16*a - 4*d, 16*b - 4*c  # Machin's identity


def gaussian_q(alpha, hexagonal):
    # q = exp(-2 pi alpha) for E8 and the Leech lattice. For A2 of
    # covolume one, the exponent additionally contains a factor 1/sqrt(3).
    x, y = (2 * alpha * v for v in pi_bounds())
    if hexagonal:
        root = isqrt(3 * S*S)
        x, y = x*S/(root + 1), y*S/root
    # Divide the argument by 16 so the alternating Taylor terms decrease
    # from the start. The 99th and 98th partial sums bracket exp(-t).
    t = x*S // 16, -((-y*S) // 16)
    check(0 < t[0] <= t[1] < S, "Taylor argument")
    lo = hi = S
    a = b = S
    for j in range(1, 100):
        a, b = a*t[0] // (j*S), ceil_div(b*t[1], j*S)
        if j % 2:
            lo -= b
            if j != 99:
                hi -= a
        else:
            lo += a
            hi += b
    check(0 < lo <= hi < S, "Taylor enclosure")
    q = lo, hi
    for _ in range(4):
        q = mul(q, q)
    return q


def powers(q, n):
    p = [(S, S)]
    for _ in range(n):
        p.append(mul(p[-1], q))
    return p


def hexagonal_theta(q):
    check(q[1] * 4 < S, "A2 tail ratio")
    r = 18
    p = powers(q, 3*r*r)
    lo = hi = 0
    for i in range(-r, r+1):
        for j in range(-r, r+1):
            a, b = p[i*i + i*j + j*j]
            lo += a
            hi += b
    # i²+ij+j² >= (i²+j²)/2, so each summand is <= 2^(-i²-j²).
    # Sum over either coordinate outside [-r,r]. The unrestricted other
    # sum is <= 3, and the two-sided tail is <= 4 * 2^(-(r+1)²)
    # by a geometric series with ratio 1/2.
    return lo, hi + ceil_div(24*S, 2**((r+1)**2))


def modular_thetas(q):
    check(q[1] * 16 < S, "modular tail ratio")
    n = 100
    p = powers(q, n)
    # Theta_E8 = E4 = 1 + 240 sum sigma_3(k) q^k.
    sigma = [0] * (n + 1)
    for j in range(1, n+1):
        for k in range(j, n+1, j):
            sigma[k] += j**3
    lo = hi = S
    for k in range(1, n+1):
        lo += 240*sigma[k]*p[k][0]
        hi += 240*sigma[k]*p[k][1]
    # sigma_3(k) <= k^4. Consecutive majorants k^4 / 16^k
    # have ratio <= (3/2)^4 / 16 < 1/2 once k >= 2.
    hi += ceil_div(480*S*(n+1)**4, 16**(n+1))
    e4 = lo, hi

    # Delta = q prod (1-q^k)^24. The missing product lies between
    # 1 - 24 sum_{k>n} q^k and 1 by the finite product inequality
    # prod (1-x_i) >= 1-sum x_i for x_i in [0,1], followed by a limit.
    delta = q
    for a, b in p[1:]:
        factor = S-b, S-a
        for _ in range(24):
            delta = mul(delta, factor)
    tail = ceil_div(24*S, 15 * 16**n)
    u, v = mul(delta, (S-tail, S))
    # Theta_Leech = E4^3 - 720 Delta. Subtraction reverses the endpoints.
    a, b = mul(mul(e4, e4), e4)
    return {8: e4, 24: (a-720*v, b-720*u)}


def nearest(text, low, high, digits):
    # Establish that every value in [low,high] rounds to the supplied
    # positive decimal at the stated number of significant digits.
    val = F(text)
    check(val > 0 and 0 < low <= high, "nonpositive rounded quantity")
    order = len(str(val.numerator)) - len(str(val.denominator))
    if val < F(10)**order:
        order -= 1
    step = F(10)**(order-digits+1)
    return val % step == 0 and val-step/2 < low <= high < val+step/2


def audit(rows):
    expected = {}
    for alpha in ALPHAS:
        vals = modular_thetas(gaussian_q(alpha, False))
        vals[2] = hexagonal_theta(gaussian_q(alpha, True))
        for d, (a, b) in vals.items():
            # Remove the zero vector for the ordered energy per point.
            expected[d, alpha] = F(a-S, S), F(b-S, S)
    for row in rows:
        d, alpha = int(row["d"]), F(row["alpha"])
        tag = f"d={d}, alpha={alpha}"
        check((d, alpha) in expected, tag + " duplicate or unexpected")
        check(row["lattice"] == LATTICES[d], tag + " lattice")
        a, b = expected.pop((d, alpha))
        lo, hi = F(row["theta_minus_1_lo"]), F(row["theta_minus_1_hi"])
        check((lo * 10**68).denominator == 1 and hi-lo == F(1, 10**68),
              tag + " decimal grid")
        check(0 < lo <= a <= b <= hi, tag + " theta enclosure")
        lower = F(row["lower_exact"])
        check(0 < lower < a, tag + " lower bound ordering")
        check(nearest(row["lower_approx"], lower, lower, 68), tag + " lower display")
        # For positive L, 1-L/t increases with the reference energy t.
        check(nearest(row["relative_shortfall_approx"], 1-lower/a, 1-lower/b, 16),
              tag + " relative shortfall")
    check(not expected, "missing theta comparison")


if __name__ == "__main__":
    path = Path(__file__).resolve().parent / "results" / "gaussian_energy_bounds.csv"
    with path.open(encoding="utf-8", newline="") as f:
        audit(csv.DictReader(f))
    print("PASS 9 theta enclosures (68 decimal places), lower displays and relative shortfalls")
