#!/usr/bin/env python3
"""Independent verifier. All mathematical arithmetic is integer or Fraction.

No generator imports, numerical libraries, floating-point constants, solver
status, sample points or root tests. Run with no arguments from any directory.
"""
import csv
import json
import re
from copy import deepcopy
from fractions import Fraction as F
from functools import lru_cache
from math import comb, factorial, isqrt, lcm, prod
from pathlib import Path

BASE = Path(__file__).resolve().parent
FILES = BASE / "certificates"
DIMS = (*range(2, 13), 16, 20, 24, 32, 36)
MAGIC = (2, 8, 24)
POTENTIALS = {"half": F(1, 2), "1": F(1), "2": F(2)}
PLACES = 100
GRID = 10**PLACES


class Invalid(ValueError):
    """A failed proof obligation, including malformed input."""


def require(ok, why):
    if not ok:
        raise Invalid(why)


def keys(obj, names):
    require(type(obj) is dict and obj.keys() == set(names.split()), "fields")


def no_repeat(pairs):
    result = dict(pairs)
    require(len(pairs) == len(result), "duplicate key")
    return result


def no_real(_):
    raise Invalid("JSON real or nonfinite number")


def load(path):
    return json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=no_repeat,
                      parse_float=no_real, parse_constant=no_real)


def rat(x):
    require(type(x) is str and re.fullmatch(r"-?[0-9]+(?:/[1-9][0-9]*)?", x),
            "rational syntax")
    if x == "0":
        return F(0)
    y = F(x)
    require(str(y) == x, "unreduced rational")
    return y


def vector(v, length):
    require(type(v) is list and len(v) == length, "length")
    result = list(map(rat, v))
    require(result[-1] != 0, "trailing zero")
    return result


def integers(v):
    den = lcm(*(x.denominator for x in v))
    return [x.numerator*(den//x.denominator) for x in v], den


def laguerre(d, c, p, q):
    # L_k(0) = (d/2)_k/k!. The coefficient of s^j in L_k(s)
    # equals L_k(0) (-1)^j binom(k,j) / (d/2)_j.
    rising = [F(1)]
    for k in range(1, len(c)):
        rising.append(rising[-1] * F(d+2*k-2, 2))
    a, den = integers([v*rising[k]/factorial(k) for k, v in enumerate(c)])
    for j, r in enumerate(rising):
        ev = od = 0
        for k in range(j, len(c)):
            term = a[k]*comb(k, j)
            if k % 2:
                od += term
            else:
                ev += term
        factor = F((-1)**j, den)/r
        require((ev+od)*factor == p[j], "P expansion")
        require((ev-od)*factor == q[j], "Q expansion")


def check_sos(block, target, shift, label):
    """Direct integer convolution of each rational square after clearing denominators."""
    keys(block, "plain shifted")
    result = [F(0)] * len(target)
    for offset, name in enumerate(("plain", "shifted")):
        group = block[name]
        require(type(group) is list and group, "empty group")
        for term in group:
            keys(term, "w p")
            w = rat(term["w"])
            require(w > 0, "weight")
            poly = term["p"]
            require(type(poly) is list and poly and
                    2*(len(poly)-1)+offset < len(target), "square degree")
            nums, den = integers(vector(poly, len(poly)))
            entries = [(i, z) for i, z in enumerate(nums) if z]
            square = [0]*(2*len(nums)-1)
            for i, x in entries:
                for j, y in entries:
                    square[i+j] += x*y
            factor = w/(den*den)
            for k, v in enumerate(square):
                if v:
                    coeff = v*factor
                    result[k+offset] += coeff
                    if offset and shift:
                        result[k] -= shift*coeff
    require(result == target, label)


def pi_interval():
    # Machin's identity. An even-length alternating arctan sum is a lower bound.
    def arc(m, count):
        low = sum(F((-1)**i, (2*i+1)*m**(2*i+1)) for i in range(count))
        return low, low + F(1, (2*count+1)*m**(2*count+1))
    a, b = arc(5, 114)
    x, y = arc(239, 36)
    scale = 10**140
    return F((16*a-4*y)*scale//1, scale), F((16*b-4*x)*scale//1 + 1, scale)


PI_L, PI_U = pi_interval()


def bracket_sqrt(a, b):
    # Exact bounds, rounded out onto the 100-place decimal grid.
    def index(x):
        return isqrt((x.numerator*GRID**2)//x.denominator)
    return F(index(a), GRID), F(index(b)+1, GRID)


def density(d, s0):
    if d % 2 == 0:
        exact = (s0/8)**(d//2)/factorial(d//2)
        return exact, exact
    # Gamma(d/2+1) = sqrt(pi) d!! / 2^((d+1)/2)
    x = (s0/8)**d * F(2**(d+1), prod(range(1, d+1, 2))**2)
    return bracket_sqrt(x/PI_U, x/PI_L)


@lru_cache(None)
def compare(d, s0, center_sq):
    require(center_sq > 0, "center density")
    if d % 2:
        scale = F(2**(d+1), prod(range(1, d+1, 2))**2)
        power = d-1
    else:
        scale, power = F(1, factorial(d//2)**2), d
    best = bracket_sqrt(center_sq*scale*PI_L**power, center_sq*scale*PI_U**power)
    ratio_sq = (s0/8)**d / center_sq
    a, b = bracket_sqrt(ratio_sq/PI_U**d, ratio_sq/PI_L**d)
    require(a > 1, "record packing exceeds bound")
    return best, (a-1, b-1)


def check(data, d, degree, alpha=None):
    common = "d degree c P Q Q_sos "
    if alpha is None:
        keys(data, common + "s0 density minus_P_sos")
    else:
        keys(data, common + "alpha taylor_degree lower gap_sos")
    require(type(data["d"]) is int and data["d"] == d, "dimension")
    require(type(data["degree"]) is int and data["degree"] == degree, "degree")
    c, p, q = (vector(data[k], degree+1) for k in ("c", "P", "Q"))
    laguerre(d, c, p, q)
    if alpha is None:
        require(p[0] == q[0] and p[0] > 0, "normalization")
    check_sos(data["Q_sos"], q, F(0), "Q SOS")
    if alpha is None:
        t = rat(data["s0"])
        require(t > 0, "threshold")
        check_sos(data["minus_P_sos"], [-x for x in p], t, "-P SOS")
        claimed = data["density"]
        lo, hi = density(d, t)
        if d % 2 == 0:
            keys(claimed, "exact")
            require(rat(claimed["exact"]) == lo, "density")
        else:
            keys(claimed, "lo hi")
            require((rat(claimed["lo"]), rat(claimed["hi"])) == (lo, hi)
                    and hi-lo == F(1, GRID), "odd density")
        return t

    require(rat(data["alpha"]) == alpha, "potential")
    m = data["taylor_degree"]
    require(type(m) is int and m == (0 if alpha == 1 else degree), "Taylor order")
    # For a=min(alpha,1/alpha), exp((1-a)s/2) dominates T on s>=0.
    step = (1-min(alpha, 1/alpha))/2
    gap = [(step**j/factorial(j) if j <= m else F(0))-v for j, v in enumerate(p)]
    check_sos(data["gap_sos"], gap, F(0), "energy gap")
    lower = q[0]-p[0]
    if alpha == 2:
        # The dual minorant is g_2 - 2^(-d/2) * Fourier(P exp(-s/2)).
        lower = (1+lower)/2**(d//2)-1
    require(rat(data["lower"]) == lower and lower > 0, "energy bound")
    return lower


def table(name):
    with (BASE/"results"/(name+".csv")).open(encoding="utf-8", newline="") as stream:
        return list(csv.DictReader(stream))


def displayed_interval(row, name, bounds):
    lo, hi = bounds
    if lo == hi:
        lo = F(lo*GRID//1, GRID)
        hi = lo + F(1, GRID)
    require((F(row[name+"_lo"]), F(row[name+"_hi"])) == (lo, hi)
            and hi-lo == F(1, GRID), name+" interval")


def rounded(text, limits, digits):
    x = F(text)
    require(x > 0, "expected positive estimate")
    order = len(str(x.numerator))-len(str(x.denominator))
    if x < F(10)**order:
        order -= 1
    unit = F(10)**(order-digits+1)
    require(x % unit == 0 and x-unit/2 < limits[0] <= limits[1] < x+unit/2,
            "approximation "+text)


def audit_row(row, ref, path, d, degree, t):
    require((row["d"], row["degree"], row["certificate"], row["s0"]) ==
            (str(d), str(degree), str(path.relative_to(BASE)), str(t)), "packing CSV metadata")
    bounds = density(d, t)
    require(row["density_exact"] == (str(bounds[0]) if d % 2 == 0 else ""), "CSV exact")
    displayed_interval(row, "density", bounds)
    for prefix, key, name in (("record", "center_sq", "packing"),
                              ("named", "named_center_sq", "named"),
                              ("alternative", "alternative_center_sq", "alternative")):
        require(row[prefix] == ref.get(name, "") and row[prefix+"_center_sq"] == ref.get(key, ""),
                "packing reference")
        if key in ref:
            packing, excess = compare(d, t, rat(ref[key]))
            displayed_interval(row, prefix+"_density", packing)
            displayed_interval(row, prefix+"_excess", excess)
        else:
            require(all(not row[prefix+"_"+k+"_"+s] for k in ("density", "excess")
                        for s in ("lo", "hi")), "spurious reference")

    # Check the arithmetic of comparisons, conditional on the cited literature inputs.
    ce = ref["ce03_refined_s0"] or ref["ce03_s0"]
    require(row["ce03_s0"] == ce and
            row["ck09_excess_ceiling"] == (ref["ck09_excess_ceiling"] or ""), "CE/CK reference")
    displayed_interval(row, "ce03_density", density(d, F(ce)))
    require(row["aj20_gap"] == ref["aj20_gap"] and row["aj20_N"] == str(ref["aj20_N"])
            and row["aj20_density_approx"] == ref["lp_density"], "AJ reference")
    # AJ's external scaling dimension gives a threshold 4*pi*gap.
    gap = F(ref["aj20_gap"])
    estimate = (density(d, 4*PI_L*gap)[0], density(d, 4*PI_U*gap)[1])
    rounded(ref["lp_density"], estimate, 45)
    x = row["excess_vs_aj20_approx"]
    if (d == 2 and degree >= 95) or d == 3:
        require(not x, "unresolved excess")
    else:
        rounded(x, (bounds[0]/estimate[1]-1, bounds[1]/estimate[0]-1), 12)


def packing_tables():
    refs = load(BASE/"references.json")["dimensions"]
    atlas, steps = table("sphere_packing_atlas"), table("convergence")
    require(len(atlas) == len(DIMS) and len(steps) == 12, "packing row count")
    expected = set()
    for d, row in zip(DIMS, atlas):
        main = 131 if d == 2 else 127 if d == 3 else 255
        degrees = [23, 55, 95 if d == 2 else 127, main] if d in MAGIC else [main]
        previous = None
        for n in degrees:
            file = FILES/f"d{d:02d}.json" if n == main else FILES/"convergence"/f"d{d:02d}_deg{n}.json"
            expected.add(file)
            t = check(load(file), d, n)
            if previous is not None:
                require(t < previous, "threshold failed to decrease")
            previous = t
            if d in MAGIC:
                current = steps.pop(0)
                if n == main:
                    require(row == current, "convergence endpoint")
            else:
                current = row
            audit_row(current, refs[str(d)], file, d, n, t)
            if n == main:
                require(t < F(current["ce03_s0"]), "CE03 comparison")
        print(f"PASS packing d={d:02d} degree={main} " +
              ("density=exact" if d % 2 == 0 else "density=100-place interval"))
    print("PASS 16 atlas rows, 9 extra witnesses, 3 strictly decreasing threshold sequences")
    print("PASS record and named excess intervals, CE03 and numerical AJ20 conversions")
    return expected


def energy_table():
    data = table("gaussian_energy_bounds")
    require(len(data) == 9, "energy row count")
    expected = set()
    for d in MAGIC:
        values = {}
        for tag, a in POTENTIALS.items():
            file = FILES/f"energy_d{d:02d}_a{tag}.json"
            expected.add(file)
            proof = load(file)
            lower = check(proof, d, 159, a)
            row = data.pop(0)
            require((row["d"], row["alpha"], row["degree"], row["taylor_degree"],
                     row["certificate"], row["lower_exact"]) ==
                    (str(d), str(a), "159", str(proof["taylor_degree"]),
                     str(file.relative_to(BASE)), str(lower)), "energy CSV")
            values[a] = lower
        require(values[2]+1 == (1+values[F(1, 2)])/2**(d//2), "energy duality")
        print(f"PASS energy d={d:02d} degree=159 alpha=1/2,1,2 exact lower bounds")
    return expected


def mutations():
    """Each planted defect must be rejected for the anticipated reason."""
    small = load(FILES/"convergence"/"d02_deg23.json")
    odd = load(FILES/"d03.json")
    energy = load(FILES/"energy_d08_a2.json")
    examples = [(small, 2, 23, None), (odd, 3, 127, None), (energy, 8, 159, F(2))]
    trials = []

    def trial(example, label, reason, *edits):
        trials.append((example, label, reason, edits))

    def add(x):
        return lambda s: str(rat(s)+x)

    def flip(s):
        return str(-rat(s))

    tiny = F(1, 10**30)
    trial(0, "Laguerre +1e-30", "P expansion", ("c.5", add(tiny)))
    trial(0, "Laguerre sign flip", "P expansion", ("c.3", flip))
    trial(0, "threshold -1e-12", "-P SOS", ("s0", add(-F(1, 10**12))))
    trial(0, "threshold zero", "threshold", ("s0", lambda _: "0"))
    trial(0, "P coefficient", "P expansion", ("P.12", add(tiny)))
    trial(0, "Q coefficient", "Q expansion", ("Q.21", add(-tiny)))
    # In d=2, L_1=1-s. This edit preserves both expansions but breaks P(0)=Q(0).
    trial(0, "mismatched origins", "normalization", ("c.1", add(1)),
          ("P.0", add(1)), ("P.1", add(-1)), ("Q.0", add(-1)), ("Q.1", add(1)))
    trial(0, "zero origins", "normalization", ("c.0", add(-1)),
          ("P.0", add(-1)), ("Q.0", add(-1)))
    for key, lab in (("Q_sos", "Q SOS"), ("minus_P_sos", "-P SOS")):
        for group in ("plain", "shifted"):
            tag = key+"."+group
            trial(0, tag+" negative weight", "weight", (tag+".0.w", flip))
            trial(0, tag+" polynomial", lab, (tag+".0.p.2", add(tiny)))
            trial(0, tag+" positive weight", lab, (tag+".1.w", add(tiny)))
    trial(0, "zero weight", "weight", ("Q_sos.plain.1.w", lambda _: "0"))
    trial(0, "overdegree square", "square degree",
          ("Q_sos.plain.0.p", lambda v: v+["1"]))
    trial(0, "even density", "density", ("density.exact", add(-tiny)))
    trial(1, "odd lower endpoint", "odd density", ("density.lo", add(F(1, GRID))))
    trial(1, "odd upper endpoint", "odd density", ("density.hi", add(-F(1, GRID))))
    trial(0, "dimension", "dimension", ("d", lambda _: 8))
    trial(0, "degree", "degree", ("degree", lambda _: 21))
    trial(0, "noncanonical fraction", "unreduced rational", ("P.0", lambda _: "2/2"))
    trial(2, "Gaussian alpha", "potential", ("alpha", lambda _: "1/2"))
    trial(2, "Taylor truncation", "Taylor order", ("taylor_degree", lambda x: x-1))
    trial(2, "energy gap", "energy gap", ("gap_sos.shifted.0.p.1", add(tiny)))
    trial(2, "dual energy bound", "energy bound", ("lower", add(tiny)))
    for i, label, reason, edits in trials:
        data, d, n, a = examples[i]
        fault = deepcopy(data)
        for path, change in edits:
            parts = [int(k) if k.isdigit() else k for k in path.split(".")]
            node = fault
            for part in parts[:-1]:
                node = node[part]
            node[parts[-1]] = change(node[parts[-1]])
        try:
            check(fault, d, n, a)
        except Invalid as exc:
            require(str(exc) == reason, f"unexpected rejection for {label}: {exc}")
            print(f"REJECT {label} ({exc})")
        else:
            raise Invalid("accepted mutation "+label)
    require(len(trials) >= 15, "too few planted faults")
    print(f"PASS {len(trials)}/{len(trials)} adversarial mutations rejected")


def main():
    expected = packing_tables() | energy_table()
    require(set(FILES.rglob("*.json")) == expected, "unexpected certificate file(s)")
    mutations()
    print(f"PASS {len(expected)} certificates, integer and Fraction verification complete")


if __name__ == "__main__":
    main()
