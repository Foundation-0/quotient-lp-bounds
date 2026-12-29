"""Codimension-two upper certificates. Uses integer arithmetic and formal polynomials."""

from functools import cache
from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))
import published
from symbolic import X

FIELDS = (2, 3, 4, 5, 7, 8, 9, 11, 13, 16)
RANGES = {3: (8, 14), 4: (10, 16), 5: (11, 14), 6: (13, 16)}
FILE = ROOT / "certificates" / "subspace" / "codim.json"


def square_bound(q, k, A, D, perfect):
    """Return Q cap and the auxiliary endpoints chosen in the line estimate."""
    w = published.points(q, k) - 1
    L = w // q
    full, rem = divmod(D, A)
    cap0 = full * A * A + rem * rem
    if not perfect or D == 0:
        return cap0, 0, 0
    max_m = min(A, D // (w + 1))
    if max_m < 2:
        return min(cap0, max_m * D), 0, 0

    def support(m):
        return D + m * (D - 1 - w * m)

    def lines(m):
        y = m - 1
        R = D - 1 - w * m
        return D + (2 * L * y * y * D + (q + 1) * R * R) // ((q + 1) * 2 * L * y)

    def tail(a):
        if a > max_m:
            return 0
        s = min(max_m, max(a, (D - 1) // (2 * w)))
        return max(support(s), support(min(max_m, s + 1)))

    # Each split works separately. Bisection only chooses candidates.
    lo, hi = 1, max_m - 1
    while lo < hi:
        mid = (lo + hi) // 2
        if mid * D >= lines(mid + 1):
            hi = mid
        else:
            lo = mid + 1
    ans = (min(cap0, tail(1)), 0, 0)
    for t in {lo, max(1, lo - 1)}:
        a, b = t + 1, max_m
        while a < b:
            mid = (a + b) // 2
            if lines(mid) >= tail(mid + 1):
                b = mid
            else:
                a = mid + 1
        for u in {a, max(t + 1, a - 1), max_m}:
            ans = min(ans, (max(t * D, lines(t + 1), lines(u), tail(u + 1)), t, u))
    return ans


def test(q, n, k, M):
    """Gap is an upper bound on sum_S (B_S-b)(B_S-b-1)."""

    def gaussian(j):
        return published.points(q, j) * published.points(q, j - 1) // (q + 1) if j >= 2 else 0

    A = published.spread(q, n - 1, k - 1)
    N, V = published.points(q, n), published.points(q, k)
    D = A * N - M * V
    if D < 0:
        raise ValueError("Negative Johnson remainder")
    Q, t, u = square_bound(q, k, A, D, (n - 1) % (k - 1) == 0)
    P = N * A * (A - 1) - (2 * A - 1) * D + Q
    Z = gaussian(n)
    tot = M * gaussian(n - k)
    b = tot // Z
    pairs = P * gaussian(n - 2 * k + 1) + (M * (M - 1) - P) * gaussian(n - 2 * k)
    return dict(
        M=M,
        A=A,
        D=D,
        Q=Q,
        t=t,
        u=u,
        P=P,
        Z=Z,
        total=tot,
        b=b,
        pairs=pairs,
        gap=pairs - 2 * b * tot + b * (b + 1) * Z,
    )


@cache
def cap(q, n, k):
    """Bisection is discovery only. Exclusion always uses the single final M."""
    prior = published.upper(q, n, 2 * k - 2, k)
    if test(q, n, k, prior)["gap"] >= 0:
        return prior
    lo, hi = 0, prior
    while hi > lo + 1:
        mid = (lo + hi) // 2
        if test(q, n, k, mid)["gap"] < 0:
            hi = mid
        else:
            lo = mid
    return hi - 1


def symbolic():
    q = X + 3

    def points(j):
        return sum(q**i for i in range(j))

    def gaussian(j):
        a, b = (j, j - 1) if j % 2 == 0 else (j - 1, j)
        return points(b) * sum(q**i for i in range(0, a, 2))

    A = q**6 + q**3 + 1
    U = q**12 + q**9 + q**8 + q**6 + q**5 + q**4 + 1
    M = U - 2 * q**4 * (q - 1) + 2
    D = points(10) * A - points(4) * M
    e = 4 * (points(4) - 1)
    eQ = e * D + (D - 1) ** 2
    eP = e * (points(10) * A * (A - 1) - (2 * A - 1) * D) + eQ
    b = q**4 + q
    neg = e * (2 * b * M * gaussian(6) - b * (b + 1) * gaussian(10) - M * (M - 1) * gaussian(2))
    neg -= eP * (gaussian(3) - gaussian(2))
    data = {}
    for name, poly in [("M", M), ("D", D), ("negative_gap", neg)]:
        if poly.d.get((0, 0), 0) <= 0 or any(
            c < 0 or c.denominator != 1 or j for (i, j), c in poly.d.items()
        ):
            raise ValueError(name)
        data[name] = [int(poly.d.get((i, 0), 0)) for i in range(max(i for i, j in poly.d) + 1)]
    return data


def rows():
    for k, (a, b) in RANGES.items():
        for n in range(a, b + 1):
            for q in FIELDS:
                prior = published.upper(q, n, 2 * k - 2, k)
                value = cap(q, n, k)
                trial = test(q, n, k, value + 1 if value < prior else prior)
                if (trial["gap"] < 0) != (value < prior) or test(q, n, k, value)["gap"] < 0:
                    raise ValueError("Trial boundary")
                yield dict(q=q, n=n, k=k, prior=prior, cap=value, **trial)


def encode(value):
    return json.dumps(value, allow_nan=False, sort_keys=True, separators=(",", ":"))


def match(actual, expected):
    if encode(actual) != encode(expected):
        raise ValueError("Codimension-two certificate mismatch")


def family():
    """Double the scaled quadratic at n=3k-2. The variables are q-2 and z-1."""
    from symbolic import Y

    q, z = X + 2, Y + 1
    A = q**6 * z**2 + q**3 * z + 1
    f, v, a = q**10 * z**3 - 1, q**4 * z - 1, q**3 * z - 1
    b = q**4 * z**2 + q * z + z - 1

    def numerator(p):
        return (q * p - 1) * (p - 1)

    def H(t):
        m = A * f - v * t
        p = 4 * q * a * (A * (A - 1) * f - 2 * (A - 1) * v * t) + v * v * t * t
        return p * (q + 1) * z * (q**2 * z - 1) * v * v + 4 * a * (
            m * (m - v) * numerator(q * z)
            - 2 * b * m * v * numerator(q**5 * z**2)
            + b * (b + 1) * v * v * numerator(q**9 * z**3)
        )

    h0, h1, h2 = map(H, (0, 1, 2))
    aa = h2 - 2 * h1 + h0
    cc = 2 * (h1 - h0) - aa
    d = q**5 - 4
    out = {}
    for name, poly in [
        ("quadratic", aa),
        ("linear", cc),
        ("gap", -2 * h0 - cc * d * z**2 - aa * d**2 * z**3),
    ]:
        if poly.d.get((0, 0), 0) <= 0 or any(c < 0 or c.denominator != 1 for c in poly.d.values()):
            raise ValueError(name)
        out[name] = [[i, j, int(c)] for (i, j), c in sorted(poly.d.items())]
    return out


def audit_family(data):
    """Cross-check coefficient extraction over rationals at selected fields."""
    from fractions import Fraction

    expected = family()
    match(data, expected)
    for q in FIELDS:
        for k in range(4, 10):
            n, z = 3 * k - 2, q ** (k - 4)

            def pt(j):
                return published.points(q, j)

            def G(j):
                return pt(j) * pt(j - 1) // (q + 1)

            def at(name):
                return sum(c * (q - 2) ** i * (z - 1) ** j for i, j, c in data[name])

            A, b = pt(n - 1) // pt(k - 1), q**4 * z * z + q * z + z - 1
            d = q**5 - 4
            aa, cc = at("quadratic"), at("linear")
            ee = at("gap") + cc * d * z * z + aa * d * d * z**3
            for t in (0, 1, 2):
                M = Fraction(A * pt(n), pt(k)) - t
                D = pt(k) * t
                Q = D + Fraction(D * D, 4 * (pt(k) - 1))
                P = pt(n) * A * (A - 1) - (2 * A - 1) * D + Q
                gap = (
                    P * G(n - 2 * k + 1)
                    + (M * (M - 1) - P) * G(n - 2 * k)
                    - 2 * b * M * G(n - k)
                    + b * (b + 1) * G(n)
                )
                multiplier = 8 * (q - 1) ** 2 * (q + 1) * (q ** (k - 1) - 1) * (q**k - 1) ** 2
                if aa * t * t + cc * t - ee != multiplier * gap:
                    raise ValueError("Codimension-two family scaling")
    rejected = 0
    for key, entries in data.items():
        for index, triple in enumerate(entries):
            try:
                match(triple[:2] + [triple[2] + 1], expected[key][index])
            except ValueError:
                rejected += 1
            else:
                raise ValueError("Family mutation accepted")
    print(f"Codimension two at n=3k-2: q>=2 and k>=4, {rejected} coefficient mutations rejected")


def main():
    source = FILE.with_name("codim_family.json").read_text()
    polys = json.loads(source)
    match(source, encode(polys) + "\n")
    audit_family(polys)
    raw = FILE.read_text()
    obj = json.loads(raw)
    match(raw, json.dumps(obj, indent=1, allow_nan=False) + "\n")
    match(list(obj), ["proof", "trials"])
    expected = list(rows())
    match(len(obj["trials"]), len(expected))
    proof = symbolic()
    match(obj["proof"], proof)
    rejected = 0
    for actual, ref in zip(obj["trials"], expected):
        match(actual, ref)
        for key in ref:
            try:
                match({**actual, key: actual[key] + 1}, ref)
            except ValueError:
                rejected += 1
            else:
                raise ValueError("Mutation accepted")
    for name, values in obj["proof"].items():
        for j in range(len(values)):
            try:
                match(values[:j] + [values[j] + 1] + values[j + 1 :], proof[name])
            except ValueError:
                rejected += 1
            else:
                raise ValueError("Symbolic mutation accepted")
    strict = sum(r["cap"] < r["prior"] for r in expected)
    print(
        f"Codimension two: {len(expected)} trials, {strict} strict vs literature, "
        f"universal q>=3 polynomial, {rejected} mutations rejected"
    )


if __name__ == "__main__":
    if sys.argv[1:] == ["--write"]:
        FILE.with_name("codim_family.json").write_text(encode(family()) + "\n")
        FILE.write_text(json.dumps({"proof": symbolic(), "trials": list(rows())}, indent=1) + "\n")
    main()
