"""Formal polynomial identities and positivity in Q[x,y]."""

from fractions import Fraction as F


class P:
    def __init__(self, a):
        if isinstance(a, P):
            a = a.d
        if not isinstance(a, dict):
            a = {(0, 0): a}
        self.d = {k: F(v) for k, v in a.items() if v}

    def __add__(self, other):
        d = self.d.copy()
        for k, v in P(other).d.items():
            d[k] = d.get(k, 0) + v
        return P(d)

    __radd__ = __add__

    def __neg__(self):
        return P({k: -v for k, v in self.d.items()})

    def __sub__(self, other):
        return self + (-P(other))

    def __rsub__(self, other):
        return P(other) + (-self)

    def __mul__(self, other):
        d = {}
        rhs = P(other).d
        for (i, j), v in self.d.items():
            for (s, t), u in rhs.items():
                k = i + s, j + t
                d[k] = d.get(k, 0) + v * u
        return P(d)

    __rmul__ = __mul__

    def __pow__(self, n):
        if type(n) is not int or n < 0:
            raise ValueError("power")
        z = P(1)
        for _ in range(n):
            z *= self
        return z


X, Y = P({(1, 0): 1}), P({(0, 1): 1})


def polynomial_proof():
    data = {}

    def record(name, poly, identity=False):
        if identity:
            if poly.d:
                raise ValueError((name, poly.d))
        elif poly.d.get((0, 0), 0) <= 0 or any(z < 0 for z in poly.d.values()):
            raise ValueError((name, poly.d))
        data[name] = [[i, j, str(z)] for (i, j), z in sorted(poly.d.items())]

    q = X + 7
    L = q * q + q + 1
    V, T = q * L + 1, q**4
    U = q**12 + q**9 + q**8 + q**6 + q**5 + q**4 + 1
    record(
        "KK identity", (1 + q**3 + q**6) * sum(q**j for j in range(10)) - U * V - (q + 1) * q**3, True
    )
    record(
        "KK next",
        (q + 1) * q**3
        - V
        - ((q - 1) * sum(q**i * sum(q**j for j in range(4 - i)) for i in range(3)) - 2 * q**4),
        True,
    )
    for parity in (0, 1):

        def pos(name, poly):
            record(str(parity) + "/" + name, poly)

        t = q * q + (q - parity) * F(1, 2)
        h = t - q
        D = t * V - q * (q + 1)
        a = T - q**3 - t + q
        B = (q - 1) * D - T + 2 * a - (q - 2)
        c = a * (T - a)
        G = T - 2 * a + L * q * (q - 1)
        record(f"{parity}/residue", (q - 1) * D - (t - 1) * T - a, True)
        pos("D", D)
        pos("a", a)
        pos("G", G)
        m = h + 1 + Y
        pos("variance", (a + m) * (T - a - m) - (q - 1) * m * (D - m * V))
        low = q * q * F(1, 2)
        pos("range", h - 1 - low)
        for tag, i in [("0", 0), ("1", 1), ("2", 2), ("tail", 3 + Y)]:
            r = low - 1
            p = (
                (q + 1) * q * (q - 1)
                + 3 * i * r * q * (q - 1)
                + 3 * i * (i - 1) * r * r * (q - 1)
                + i * (i - 1) * (i - 2) * r**3
            )
            pos("cubic" + tag, L * p - B * (q + 1 + i * r) + (q + 1) * c)

        def x0(m):
            return m - 1 + F(1, 8) + F(9, 10) * (h - m)

        m = h - Y
        pos("X lower", (q + 1) * (c + G * m + (q - 2) * m * m - (q - 1) * D) - (q - 1) * D * x0(m))
        for tag, m in [("left", low), ("right", h - 1)]:
            E = D - 1 - (V - 1) * m
            pos(tag, 2 * (m - 1) * (x0(m) - m + 1) * L * D - (q + 1) * E * E)
        m = h
        E, x = D - 1 - (V - 1) * m, x0(m) + Y
        pos("E", E)
        pos(
            "weighted",
            ((c - (q - 1) * D) * (q + 1) - (q - 1) * D * x) * E * E * (q + 1)
            + G * x * D * E * (q + 1)
            + (q - 2) * x * x * D * D
            + 4 * (q - 1) * E * L * D * (q + 1) * (m - 1) * (x - m + 1),
        )
    q, z = X + 2, Y + 1
    T, W = q**5 * z, (q**3 - q - 1) * q * z + 1
    record("large k/W", W)
    record("large k/lower factor", T - W - q * q * z)
    record("large k/variance", 4 * W * (T - W - q * q * z) - (T - 1) * q**4 * z)
    record("digits5", (q**3 - q - 1) * q + 1 + 2 * q - 1 - (q + (q - 1) * (q**2 + q**3)), True)
    u = Y + 1
    record(
        "digits6plus",
        (q**3 - q - 1) * u
        + 1
        + 3 * q
        - 1
        - (3 * q + (q - 1) * u + (q - 2) * q * u + (q - 1) * q * q * u),
        True,
    )
    record("binary digits6plus", 5 * u + 1 + 3 - (4 + u + 4 * u), True)
    record(
        "modulo q^k-1",
        (q * q * u - 1) * (1 + q**3 * u + q * q * u)
        + (q**3 - q - 1) * u
        + 1
        - (q**4 * u - 1) * (q * u + u),
        True,
    )
    record("k3 residue", (q + 1) * (q * q + 1) - q**3 - (q * q + q + 1), True)
    record(
        "k3 KK next",
        q**3 - (q * q + q + 1) - ((q - 1) * (q * q + q + 1 + q * (q + 1)) - (q + 1) * q * q),
        True,
    )
    return data
