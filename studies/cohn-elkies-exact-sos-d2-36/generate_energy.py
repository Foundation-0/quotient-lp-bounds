"""Construct unit-density Gaussian energy witnesses (python-flint 0.9.0)."""

import csv
import json
import os
from math import comb, factorial
from pathlib import Path

os.environ["CUDA_VISIBLE_DEVICES"] = ""

from flint import acb, acb_poly, arb, arb_mat, arb_poly, ctx, fmpq, fmpq_poly

ROOT = Path(__file__).resolve().parent
K = 40
N = 4 * K - 1
EPS = fmpq_poly([fmpq(1, 10**50 * 2**j * factorial(j)) for j in range(N + 1)])
LATTICES = {2: "A2", 8: "E8", 24: "Leech"}


def nearest(x, denominator):
    z = (x * denominator + fmpq(1, 2)).floor().unique_fmpz()
    if z is None:
        raise ArithmeticError("ambiguous rounding")
    return fmpq(z, denominator)


def nodes(d):
    if d == 2:
        indices = sorted({x*x + x*y + y*y
                          for x in range(K + 1) for y in range(K + 1)} - {0})[:K]
        unit = 4 * arb.pi() / arb(3).sqrt()
    else:
        start = 2 if d == 24 else 1
        indices = range(start, start + K)
        unit = 4 * arb.pi()
    for i, shell in enumerate(indices, 1):
        t = fmpq(max(0, 5*i - 3*K), 2*K)
        yield unit * shell * (1 + t*t/5)


def values_and_slopes(s, m):
    """At s, evaluate the Laguerre recurrence and its derivative."""
    values, slopes = [arb(1)], [arb(0)]
    prev, dprev = arb(0), arb(0)
    for j in range(N):
        x, dx = values[-1], slopes[-1]
        a, b = 2*j + m - s, j + m - 1
        values.append((a*x - b*prev)/(j+1))
        slopes.append((a*dx - x - b*dprev)/(j+1))
        prev, dprev = x, dx
    return values, slopes


def candidate(d, target):
    """P_even ~ T/2 and P_odd ~ T/2 - 2 EPS, in value and slope."""
    rows = []
    rhs = [[], []]
    goals = (arb_poly(target/2), arb_poly(target/2 - 2*EPS))
    for s in nodes(d):
        rows.extend(values_and_slopes(s, d//2))
        for p, goal in enumerate(goals):
            rhs[p].extend([[goal(s)], [goal.derivative()(s)]])
    c = [None] * (N + 1)
    for p in (0, 1):
        system = arb_mat([row[p::2] for row in rows])
        # This solve only suggests coefficients. Exact identities decide acceptance.
        solution = system.solve(arb_mat(rhs[p]), algorithm="approx")
        c[p::2] = [nearest(x.mid(), 10**130) for x in solution.entries()]
    return c


def expand(d, c):
    p, q = fmpq_poly(), fmpq_poly()
    for k, a in enumerate(c):
        basis = fmpq_poly([fmpq((-1)**j * comb(k + d//2 - 1, k-j), factorial(j))
                           for j in range(k + 1)])
        p += a * basis
        q += ((-1)**k * a) * basis
    if p.degree() != N or q.degree() != N:
        raise ArithmeticError("unexpected polynomial degree")
    return p, q


def strings(seq):
    return [str(z) for z in seq]


def sos(poly):
    """Round a spectral factor and certify all remaining monomials separately."""
    tight = poly - EPS
    if tight.leading_coefficient() <= 0 or tight[0] <= 0:
        raise ArithmeticError("negative endpoint")
    with ctx.workdps(240):
        roots = []
        for z, mult in tight.complex_roots():
            if z.imag.contains(0) and not z.real < 0:
                raise ArithmeticError("unresolved sign")
            roots.extend([-(-z).sqrt()] * mult)
        f = acb_poly.from_roots(roots) * arb(tight.leading_coefficient()).sqrt()
        # f(t) = A(-t^2) + t B(-t^2), f(t) f(-t) = tight(-t^2).
        def factor(parity):
            coeffs = f.coeffs()[parity::2]
            return fmpq_poly([nearest((-1)**j * z.real, 10**145 * 2**j * factorial(j))
                              for j, z in enumerate(coeffs)])

        a, b = factor(0), factor(1)
    result = {
        "plain": [{"w": "1", "p": strings(a.coeffs())}],
        "shifted": [{"w": "1", "p": strings(b.coeffs())}],
    }
    rem = poly - a*a - (b*b).left_shift(1)
    for j in range(N + 1):
        if rem[j] <= 0:
            raise ArithmeticError(f"SOS residual at {j} is not positive")
        block = "shifted" if j % 2 else "plain"
        result[block].append({"w": str(rem[j]), "p": ["0"]*(j//2) + ["1"]})
    return result


def witness(d, half):
    target = (fmpq_poly([fmpq(1, 4**j * factorial(j)) for j in range(N + 1)])
              if half else fmpq_poly([1]))
    with ctx.workdps(480):
        c = candidate(d, target)
    with ctx.workdps(540):
        if c != candidate(d, target):
            raise ArithmeticError("unstable search")
    p, q = expand(d, c)
    gap = target - p
    q_sos = sos(q)
    obj = dict(d=d, degree=N, taylor_degree=target.degree(), c=strings(c),
               P=strings(p.coeffs()), Q=strings(q.coeffs()), Q_sos=q_sos,
               gap_sos=q_sos if gap == q else sos(gap))
    return obj, q[0] - p[0]


def theta(d, alpha):
    if d == 2:
        tau = acb(0, 2*alpha / arb(3).sqrt())
        _, x, y, _ = acb(0).modular_theta(tau)
        _, u, v, _ = acb(0).modular_theta(3*tau)
        return (x*u + y*v).real
    tau = acb(0, alpha)
    _, x, y, z = acb(0).modular_theta(tau)
    e4 = (x**8 + y**8 + z**8) / 2
    return e4.real if d == 8 else (e4**3 - 720*tau.modular_delta()).real


def theta_interval(value):
    scale = 10**68
    z = (scale * value).floor().unique_fmpz()
    if z is None or z < 0:
        raise ArithmeticError("theta enclosure failed")

    def decimal(i):
        return f"{i//scale}.{i%scale:068d}"

    return decimal(int(z)), decimal(int(z)+1)


def main():
    ctx.threads = 1
    ctx.dps = 150
    for subdir in ("certificates", "results"):
        (ROOT / subdir).mkdir(exist_ok=True)
    rows = []
    for d, lattice in LATTICES.items():
        dual, lower_half = witness(d, True)
        one, lower_one = witness(d, False)
        lower_two = (1 + lower_half) / 2**(d//2) - 1
        for key, alpha, proof, lower in (
            ("half", fmpq(1, 2), dual, lower_half),
            ("1", fmpq(1), one, lower_one),
            ("2", fmpq(2), dual, lower_two),
        ):
            name = f"certificates/energy_d{d:02d}_a{key}.json"
            encoded = dict(proof, alpha=str(alpha), lower=str(lower))
            value = theta(d, alpha) - 1
            lo, hi = theta_interval(value)
            rel = (value - arb(lower)) / value
            if not (lower > 0 and rel > 0 and rel < fmpq(1, 10**9)):
                raise ArithmeticError("unexpected energy comparison")
            (ROOT / name).write_text(json.dumps(encoded, separators=(",", ":")) + "\n")
            rows.append(dict(d=d, alpha=str(alpha), degree=N,
                             taylor_degree=proof["taylor_degree"], lattice=lattice,
                             lower_exact=str(lower), lower_approx=arb(lower).str(68, radius=False),
                             theta_minus_1_lo=lo, theta_minus_1_hi=hi,
                             relative_shortfall_approx=rel.str(16, radius=False),
                             certificate=name))
            print(d, alpha, arb(lower).str(20), rel.str(12), flush=True)
    with (ROOT / "results/gaussian_energy_bounds.csv").open("w", newline="") as stream:
        table = csv.DictWriter(stream, fieldnames=list(rows[0]), lineterminator="\n")
        table.writeheader()
        table.writerows(rows)


if __name__ == "__main__":
    main()
