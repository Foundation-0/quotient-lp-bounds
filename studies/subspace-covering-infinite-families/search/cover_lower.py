"""Construct exact duals for unrestricted q-ary covers. All trusted arithmetic is rational."""

import csv
import itertools
import json
import sys
import warnings
from fractions import Fraction as F
from math import ceil, comb, gcd
from pathlib import Path

import numpy as np
from scipy.optimize import OptimizeWarning, linprog
from scipy.sparse import block_diag, csr_matrix, hstack


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def unit(n, i, k=1):
    return tuple(k * int(j == i) for j in range(n + 1))


class LP:
    def __init__(self, q, n, r):
        self.q, self.n, self.r = q, n, r
        self.D = range(n + 1)
        self.N = q**n
        self.v = tuple(comb(n, j) * (q - 1) ** j for j in self.D)
        self.B = sum(self.v[: r + 1])
        self.rows = [
            (unit(n, -1), -1),
            (unit(n, 0), 0),
            (unit(n, 0, -1), -1),
            (tuple(int(i <= r) for i in self.D), 1),
        ]
        self.cuts = []
        self.trans = {}
        self.system = {}

    def shifts(self, a):
        """Convolutions with the jth sphere via the tridiagonal Hamming recurrence."""
        if a in self.trans:
            return self.trans[a]
        n, q = self.n, self.q
        mat = [a]
        for j in range(n):
            p = mat[j - 1] if j else (0,) * (n + 1)
            z = mat[j] + (0,)
            mat.append(
                tuple(
                    (
                        i * z[i - 1]
                        + (i - j) * (q - 2) * z[i]
                        + (n - i) * (q - 1) * z[i + 1]
                        - (n - j + 1) * (q - 1) * p[i]
                    )
                    // (j + 1)
                    for i in self.D
                )
            )
        self.trans[a] = mat
        return mat

    def add_cut(self, d, recipe):
        rows = [
            (w, self.shifts(self.rows[i][0])[j], self.rows[i][1] * self.v[j])
            for w, i, j in recipe
            if w
        ]
        a = tuple(-(-sum(w * h[k] for w, h, _ in rows) // d) for k in self.D)
        b = -(-sum(w * z for w, _, z in rows) // d)
        if b < 1 or (a, b) in self.rows:
            return
        self.rows.append((a, b))
        self.cuts.append((d, [t for t in recipe if t[0]]))

    def gen(self):
        q, n, r = self.q, self.n, self.r
        if r >= n:
            return
        d = r + 1
        self.add_cut(d, [(1, 3, 1), ((-r * (q - 1)) % d, 3, 0)])
        for j in range(2, min(5, n - r + 1)):
            d = comb(r + j, j)
            self.add_cut(d, [(1, 3, j)])
            self.add_cut(d, [(1, 3, j), ((-self.v[j] + 1) % d, 3, 0)])
        if q == 2 and n > 2 * r + 1:
            self.zhang()

    def zhang(self):
        """Enumerate lower supporting slopes of the pair-counting envelope."""
        n, r = self.n, self.r
        values = {}
        for k in range(1, (n + r) // r + 1):
            v = max(0, n + 1 - r * k)
            degree = (v + r - 1) // (r + 1)
            values[k] = (v * degree + r + 1) // (r + 2)
        slopes = {
            F(values[i] - values[j], j - i)
            for i, j in itertools.combinations(values, 2)
            if values[i] > values[j]
        }
        for fraction in sorted(slopes, reverse=True):
            s, u = fraction.numerator, fraction.denominator
            costs = [s * k + u * v for k, v in values.items()]
            b = min(costs)
            if costs.count(b) < 2:
                continue
            a = tuple(
                b if i < r - 1 else s if i <= r else u if i <= r + 2 else 0
                for i in self.D
            )
            if (a, b) in self.rows:
                continue
            self.rows.append((a, b))
            self.cuts.append(("pair", s, u, b))

    def pair(self, i, j):
        a, b = self.rows[i]
        c, d = self.rows[j]
        f = self.shifts(a)
        g = tuple(sum(x * h[k] for x, h in zip(c, f) if x) for k in self.D)
        for t, h in enumerate(self.shifts(g)):
            self.system[i, j, t] = (
                (h[0] - self.v[t] * (b * dot(c, self.v) + d * dot(a, self.v)),)
                + h[1:]
                + (b * d * self.v[t],)
            )
            if i == 0 or j == 0:
                break

    def build(self):
        for i in range(1, self.n + 1):
            self.system[-1, -1, i] = tuple(
                sum(
                    (-1) ** j
                    * (self.q - 1) ** (i - j)
                    * comb(k, j)
                    * comb(self.n - k, i - j)
                    for j in range(i + 1)
                )
                for k in self.D
            ) + (0,)
        for i, j in itertools.combinations_with_replacement(range(len(self.rows)), 2):
            self.pair(i, j)

    def run(self):
        self.gen()
        self.build()
        self.strengthen()
        # Variables y_i and t are scaled to typical size, then rows equilibrated.
        scales = np.array([1] + [max(1, v / self.B) for v in self.v[1:]] + [self.B])
        matrix = np.array(list(self.system.values()), dtype=float) * scales
        sizes = np.max(abs(matrix), axis=1)
        sizes[sizes == 0] = 1
        matrix /= sizes[:, None]
        with warnings.catch_warnings():
            warnings.simplefilter("ignore", OptimizeWarning)
            res = linprog(
                [0] * self.n + [-1],
                -matrix[:, 1:],
                matrix[:, 0],
                bounds=(None, None),
                method="highs-ds",
                options={
                    "threads": 1,
                    "primal_feasibility_tolerance": 1e-9,
                    "dual_feasibility_tolerance": 1e-9,
                },
            )
        if not res.success:
            print("LP error", res.message, file=sys.stderr)
            return self.repair({(0, 3, 0): F(1)})
        dual = {}
        for tag, w in zip(self.system, -res.ineqlin.marginals / sizes * self.B):
            if w > 0:
                dual[tag] = F(round(float(w) * 10**22), 10**22)
        return self.repair(self.polish(dual))

    def polish(self, dual):
        """Solve the suggested dual support exactly whenever it is independent."""
        tags = list(dual)
        mat = [
            [F(self.system[tag][j]) for tag in tags] + [F(-int(j == self.n + 1))]
            for j in range(1, self.n + 2)
        ]
        for i in range(len(tags)):
            pivot = next((k for k in range(i, len(mat)) if mat[k][i]), None)
            if pivot is None:
                return dual
            mat[i], mat[pivot] = mat[pivot], mat[i]
            a = mat[i][i]
            mat[i] = [x / a for x in mat[i]]
            for k, h in enumerate(mat):
                if k != i and h[i]:
                    mat[k] = [x - h[i] * y for x, y in zip(h, mat[i])]
        if any(row[-1] for row in mat[len(tags) :]):
            return dual
        if any(row[-1] < 0 for row in mat):
            return dual
        return {tag: row[-1] for tag, row in zip(tags, mat) if row[-1]}

    def repair(self, dual):
        """Cancel every residual exactly using y_j and v_j-y_j."""
        s = [
            sum(w * self.system[tag][i] for tag, w in dual.items())
            for i in range(self.n + 2)
        ]
        for j in range(1, self.n + 1):
            if s[j] != 0:
                key = (1, 1 + (s[j] > 0), j)
                dual[key] = dual.get(key, 0) + abs(s[j])
                if s[j] > 0:
                    s[0] += s[j] * self.v[j]
        if s[-1] >= 0:
            raise ValueError(s)
        t = -s[0] / s[-1]
        used = {i for tag, w in dual.items() if w for i in tag[:2] if i >= 4}
        for i in reversed(range(4, len(self.rows))):
            if i in used and self.cuts[i - 4][0] != "pair":
                used.update(k for _, k, _ in self.cuts[i - 4][1] if k >= 4)
        ids = {v: k + 4 for k, v in enumerate(sorted(used))}
        cuts = [
            self.cuts[i - 4]
            if self.cuts[i - 4][0] == "pair"
            else [
                self.cuts[i - 4][0],
                [[w, ids.get(k, k), j] for w, k, j in self.cuts[i - 4][1]],
            ]
            for i in sorted(used)
        ]
        out = [
            [str(-w / s[-1]), ids.get(i, i), ids.get(j, j), l]
            for (i, j, l), w in sorted(dual.items())
            if w
        ]
        return {
            "q": self.q,
            "n": self.n,
            "R": self.r,
            "t": str(t),
            "bound": ceil(self.N / t),
            "cuts": cuts,
            "dual": out,
            "rows": {
                str(i): self.globalcuts[i]
                for i, j, l in dual
                if i <= -2 and dual[i, j, l]
            },
        }

    def features(self):
        """Local linear and quadratic statistics, collapsed to distance rows."""
        n, r, q = self.n, self.r, self.q
        binary = q == 2
        m, s = n + binary, r + 1 + binary
        hs = tuple(int(j < r - binary) for j in self.D)
        ks = tuple(int(r - binary <= j <= r) for j in self.D)
        av = tuple(int(r < j <= s) for j in self.D)

        def prod(v, w):
            return tuple(dot(z, w) for z in zip(*self.shifts(v))) + (0,)

        def lin(v):
            return unit(m0, 0, dot(v, self.v))

        def row(g):
            return tuple(g(i + i % 2 if binary else i) for i in self.D) + (0,)

        def overlap(d):
            if not d:
                return 0
            return sum(
                (r - i)
                * comb(m - d, r - d + i)
                * (q - 1) ** (r - d + i)
                * comb(d, i)
                * comb(d - i, i)
                * (q - 2) ** (d - 2 * i)
                for i in range(d // 2 + 1)
                if r >= d - i
            )

        m0 = n + 1
        self.m, self.s = m, s
        self.ng = 5 if binary else 0
        self.indicator = (binary and r == 2) or (q > 2 and r == 1)

        # -b + b h + alpha k + beta a + ... . Subtract h k and h a
        # at indicator short roots. The exact verifier derives all rows afresh.
        def dif(x, y):
            return tuple(i - j for i, j in zip(x, y))

        self.frows = [
            dif(lin(hs), unit(m0, m0)),
            dif(lin(ks), prod(hs, ks)) if self.indicator else lin(ks),
            dif(lin(av), prod(hs, av)) if self.indicator else lin(av),
            row(lambda d: comb(r + s, r) * int(d == r + s)),
            row(overlap),
            dif(prod(ks, ks), lin(ks)),
            prod(ks, av),
        ] + [unit(m0, 0, (r + 1) * l * comb(m, r - 1)) for l in range(1, self.ng + 1)]
        self.arows = []
        if binary and r == 2:
            self.arows = [
                unit(m, m),
                unit(m, 0, m),
                unit(m, 0, comb(m, 3)),
                row(lambda d: 2 * int(d == 2)),
                row(lambda d: {2: m - 2, 4: 4}.get(d, 0)),
                row(lambda d: {2: 2 * comb(m - 2, 2), 4: 6 * (m - 4), 6: 20}.get(d, 0)),
            ]

    def cases(self):
        m, s, r = self.m, self.s, self.r
        K = (m + r - 1) // r
        yield [-1, K, 0, 0, 0, K * (K - 1), 0] + [0] * self.ng
        for k in range(1, K):
            for hit in range(1 + int(k > 1)):
                v = m - r * k + hit
                p = v * ((v + r - 1) // (r + 1) if self.q == 2 else self.q - 1)
                start = (p + s - 1) // s
                for a in itertools.count(start):
                    lost = s * a - p
                    Y = max(0, k * a - (k if hit else 1) * lost)
                    G = [
                        0
                        if hit or k > l + 1
                        else (k - 1) * max(0, r * k - lost // (l + 2 - k))
                        for l in range(1, self.ng + 1)
                    ]
                    yield [-1, k, a, Y, 2 * hit, k * (k - 1), k * a] + G
                    if not any(G) and (Y == 0 or k >= s and not hit):
                        break

    def strengthen(self):
        """Optimize disjoint-support and opposite-parity inequalities jointly."""
        self.globalcuts = {}
        self.features()
        # Compact fixed points from a separate signed-moment search.
        # Entries (A,B,C,D,E,F,G,H) are all rechecked by verify_cover.py.
        special = {
            (4, 8, 1): [374, 0, 32, 0, 25, 2, 0, 0],
            (4, 10, 1): [9997, 1219, 620, 0, 0, 7, 24, 0],
            (2, 27, 2): [99999993, 14285993, 1447127, 5851, 5201, 0, 0, 348455],
        }
        key = self.q, self.n, self.r
        if key in special:
            c = special[key]
            a, b, u, d, e, f, g, h = c
            # For R=1 (or binary extended R=2), J = k(k-1)-I.
            vals = [a, b, u, d, -e, e - g, f] + ([h, 0, 0, 0, 0] if self.q == 2 else [])
            L = comb(self.m, self.r) * (self.q - 1) ** self.r
            self.system[-4, -4, 0] = tuple(
                dot(row, vals) + (g * (L - 1) if i == 1 else 0)
                for i, row in enumerate(zip(*self.frows))
            )
            self.globalcuts[-4] = c
            return
        m = self.m
        tags = list(self.system)
        scales = np.array([1] + [max(1, v / self.B) for v in self.v[1:]] + [self.B])
        A = (
            np.array(
                [self.system[t] for t in tags] + self.frows + self.arows, dtype=float
            )
            * scales
        )
        size = np.maximum(1, np.max(abs(A), axis=1))
        A /= size[:, None]
        cases = list(self.cases())

        def odd(u, v):
            return [1, u, v, u * (u - 1), u * v, v * (v - 1)]

        points = {
            (u, v): odd(u, v)
            for u in range(m + 1)
            for v in ({0, 1, m, comb(m, 3)} if u else {(m + 2) // 3, comb(m, 3)})
        }
        for _ in range(20):
            mat = np.asarray(cases, dtype=float)
            if self.arows:
                mat = block_diag(
                    (csr_matrix(mat), np.array(list(points.values()), dtype=float))
                ).toarray()
            mat /= size[len(tags) :]
            mat /= np.max(abs(mat), axis=1)[:, None]
            with warnings.catch_warnings():
                warnings.simplefilter("ignore", OptimizeWarning)
                z = linprog(
                    A[:, 0],
                    A_ub=hstack((csr_matrix((len(mat), len(tags))), csr_matrix(-mat))),
                    b_ub=np.zeros(len(mat)),
                    A_eq=A[:, 1:].T,
                    b_eq=[0] * self.n + [-1],
                    bounds=[(0, None)] * (len(tags) + len(self.frows))
                    + [(None, None)] * len(self.arows),
                    method="highs-ds",
                    options={
                        "threads": 1,
                        "primal_feasibility_tolerance": 1e-9,
                        "dual_feasibility_tolerance": 1e-9,
                    },
                )
            if not z.success:
                return
            coeff = z.x[len(tags) :] / size[len(tags) :]
            if not self.arows or coeff[-1] <= 0:
                break
            c = coeff[-6:]
            present = len(points)
            for u in range(m + 1):
                v = round(-(c[2] + c[4] * u - c[5]) / (2 * c[5]))
                if (
                    (u or 3 * v >= m)
                    and 0 < v < comb(m, 3)
                    and dot(odd(u, v), c) < -1e-13
                ):
                    for t in (v, v + 1):
                        points[u, t] = odd(u, t)
            if len(points) == present:
                break

        def push(i, rows, c):
            g = gcd(*c)
            if g:
                c = [x // g for x in c]
                self.globalcuts[i] = c
                self.system[i, i, 0] = tuple(dot(r, c) for r in zip(*rows))

        def integral(c):
            return [round(float(w / max(abs(c)) * 10**12)) for w in c]

        fc = coeff[: len(self.frows)]
        if fc[0] > 0:
            c = [max(0, a) for a in integral(fc)]
            c[0] += min(dot(r, c) for r in cases)
            if c[0] > 0:
                push(-2, self.frows, c)
        if self.arows and max(abs(coeff[-6:])) > 0:
            c = integral(coeff[-6:])
            low = min(
                dot(odd(u, v), c)
                for u in range(m + 1)
                for v in range(0 if u else (m + 2) // 3, comb(m, 3) + 1)
            )
            c[0] -= low
            push(-3, self.arows, c)


def main():
    root = Path(__file__).resolve().parents[1]
    out = []
    for q, lengths in [(2, range(14, 39)), (3, range(6, 19)), (4, range(6, 19))]:
        for n in lengths:
            for r in range(2 if q == 2 else 1, 5 if q == 2 else 4):
                row = LP(q, n, r).run()
                out.append(row)
                print(q, n, r, row["bound"], list(row["rows"]), flush=True)
    (root / "certificates/covering/dual.json").write_text(
        json.dumps(out, indent=1) + "\n"
    )
    with (root / "results/covering_lower.csv").open("w", newline="") as f:
        w = csv.writer(f, lineterminator="\n")
        w.writerow(["q", "n", "R", "bound", "T_max"])
        for row in out:
            w.writerow([row[x] for x in ("q", "n", "R", "bound", "t")])


if __name__ == "__main__":
    main()
