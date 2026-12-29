"""Construct exact duals for unrestricted q-ary covers. All trusted arithmetic is rational."""

import itertools
import json
import sys
import warnings
from fractions import Fraction as F
from math import ceil, comb
from pathlib import Path

import numpy as np
from scipy.optimize import OptimizeWarning, linprog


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
            a = tuple(b if i < r - 1 else s if i <= r else u if i <= r + 2 else 0 for i in self.D)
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
        if (self.q, self.n, self.r) == (2, 27, 2):
            # Disjoint supports, proved in search/lower.md.
            const = 2623 * comb(28, 2) + 242 * comb(28, 4) + 16958
            self.system[-2, -2, 0] = (
                (const, -2623, -2623, -242, -242, 15, 15) + (0,) * 21 + (-16958,)
            )
        for i in range(1, self.n + 1):
            self.system[-1, -1, i] = tuple(
                sum(
                    (-1) ** j * (self.q - 1) ** (i - j) * comb(k, j) * comb(self.n - k, i - j)
                    for j in range(i + 1)
                )
                for k in self.D
            ) + (0,)
        for i, j in itertools.combinations_with_replacement(range(len(self.rows)), 2):
            self.pair(i, j)

    def run(self):
        self.gen()
        self.build()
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
        s = [sum(w * self.system[tag][i] for tag, w in dual.items()) for i in range(self.n + 2)]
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
            else [self.cuts[i - 4][0], [[w, ids.get(k, k), j] for w, k, j in self.cuts[i - 4][1]]]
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
        }


def main():
    rows = []
    for q, r, nmax in [(2, r, 33) for r in range(1, 5)] + [(3, 1, 14), (3, 2, 13)]:
        for n in range(1, nmax + 1):
            model = LP(q, n, r)
            row = model.run()
            print(
                q,
                n,
                r,
                ceil(model.N / model.B),
                row["bound"],
                len(row["cuts"]),
                len(row["dual"]),
                flush=True,
            )
            rows.append(row)
    Path("certificates/cover_lower.json").write_text(json.dumps(rows, indent=1) + "\n")


if __name__ == "__main__":
    main()
