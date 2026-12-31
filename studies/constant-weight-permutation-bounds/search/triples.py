"""Discovery only. Solve a three-point relaxation and export integer Gram factors."""

import json
import sys
from functools import cache
from itertools import product
from math import comb, perm, sqrt
from pathlib import Path

import cvxpy as cp
import numpy as np
from scipy.sparse import csr_matrix


@cache
def harmonic(m, r, a, b, c):
    return sum(
        (-1) ** (r - h)
        * comb(r, h)
        * perm(c, h)
        * perm(m - a - b + c, h)
        * perm(a - c, r - h)
        * perm(b - c, r - h)
        for h in range(r + 1)
    )


@cache
def split_bound(ns, ws, d):
    # Elementary two-block Plotkin + shortening recursion.
    if not ns or sum(min(n - w, w) for n, w in zip(ns, ws)) * 2 < d:
        return 1
    from fractions import Fraction

    delta = sum(Fraction(w * (n - w), n) for n, w in zip(ns, ws) if n) * 2
    top = d // (d - delta) if d > delta else 10**12
    for idx, (n, w) in enumerate(zip(ns, ws)):
        for bit, weight in [(0, n - w), (1, w)]:
            if not weight or weight == n:
                continue
            smaller = list(ns)
            smaller[idx] -= 1
            left = list(ws)
            left[idx] -= bit
            top = min(top, n * split_bound(tuple(smaller), tuple(left), d) // weight)
    return top


def solve(n, d, w, M=0, save=False, unscaled=False, basic=False):
    S = list(range(d // 2, w + 1)) if w else list(range(d, n + 1, 2))
    N = (w, n - w) if w else (n,)
    keys = {}
    triples = []
    for i, j, k in product([0] + S, repeat=3):
        if max(i, j, k) * 2 > i + j + k:
            continue
        for l in range(w + 1):
            c = (l - w + i + j, w - k - l) if w else ((i + j - k) // 2,)
            if any(t < 0 or t > min(i, j) or i + j - t > m for m, t in zip(N, c)):
                continue
            key = (*sorted((i, j, k)), l)
            triples.append((i, j, k, c, keys.setdefault(key, len(keys))))
    nv = len(keys)
    V = np.eye(nv)
    A = {i: V[v] for i, j, k, c, v in triples if j == 0}
    obj = sum(A.values())
    unit = 1 if unscaled else (M or 1)
    norms = np.array([1 if k[2] == 0 else unit if k[0] == 0 else unit * unit for k in keys])
    x = cp.multiply(norms, cp.Variable(nv))
    cons = [x[0] == 1, x[1:] >= 0]
    scalar = []

    def cut(name, row, norm=None, eq=False):
        scale = norm if unscaled and norm else max(abs(row * norms))
        if scale == 0:
            return
        exp = (row / scale) @ x
        cons.append(exp == 0 if eq else exp >= 0)
        scalar.append((name, scale, cons[-1], eq))

    for r in range(1, (w or n) + 1):
        if w:
            row = sum(harmonic(n, r, w, w, w - i) * A[i] for i in A)
        else:
            row = sum(
                sum((-1) ** h * comb(i, h) * comb(n - i, r - h) for h in range(r + 1)) * A[i]
                for i in A
            )
        cut(["lp", r], row)
    if w:
        for a in range(w + 1):
            for b in range(min(3, n - w) + 1):
                if not a + b or a + b > 5:
                    continue
                B = comb(w, a) * comb(n - w, b)
                L = comb(n, a) * comb(n - a, b)
                sq = sum(comb(w - i, a) * comb(n - w - i, b) * A[i] for i in A)
                u = split_bound((n - a - b,), (w - a,), d)
                cut(["sub", a, b, u], u * B * V[0] - sq)
                if M:
                    h = M * B // L
                    if h:
                        cut(
                            ["shift", a, b, h],
                            M * M * sq + (h * (h + 1) * L - (2 * h + 1) * M * B) * obj,
                        )
    elif M:
        for a in range(1, n):
            h = M // 2**a
            if not h:
                break
            cut(
                ["shift", a, 0, h],
                M * M * sum(comb(n - i, a) * A[i] for i in A)
                + (h * (h + 1) * 2**a - (2 * h + 1) * M) * comb(n, a) * obj,
            )
    for i in S:
        terms = [(j, k, c, v) for a, j, k, c, v in triples if a == i]
        if M:
            cut(["mass", i], sum(V[v] for j, k, c, v in terms) - M * A[i], M, True)
        cap = split_bound(N, (i,) * len(N), d)
        cut(["cap", i, cap], cap * V[0] - A[i])
        cut(["cap2", i, cap], cap * A[i] - sum(V[v] for j, k, c, v in terms if j == i))
        if M:
            for h in range(1, min(cap, 12)):
                cut(
                    ["shell", i, h],
                    sum(V[v] for j, k, c, v in terms if j == i)
                    - (2 * h + 1) * A[i]
                    + h * (h + 1) * V[0],
                )
        if not w and not basic and not unscaled:
            for j, k, c, v in terms:
                if not j or not k:
                    continue
                bound = split_bound((i, n - i), (c[0], j - c[0]), d)
                cut(["split", i, j, k, bound], bound * A[i] - V[v])
    if not w and not basic and not unscaled and M % 2:
        for r in range(1, n // 2 + 1):
            kr = sum(
                sum((-1) ** h * comb(i, h) * comb(n - i, r - h) for h in range(r + 1)) * A[i]
                for i in A
            )
            cut(["odd", r], M * M * kr - comb(n, r) * obj)
    blocks = []
    for deg in product(*[range(min(m // 2, max(S)) + 1) for m in N]):
        I = [i for i in A if all(r <= i <= m - r for r, m in zip(deg, N))]
        if not I:
            continue
        m = len(I)
        diag = [sqrt(np.prod([float(harmonic(b, r, i, i, i)) for b, r in zip(N, deg)])) for i in I]
        diag = [(unit if i else 1) * y for i, y in zip(I, diag)]
        mapping = {i: u for u, i in enumerate(I)}
        rows = []
        cols = []
        data = []
        for i, j, k, c, v in triples:
            if i in mapping and j in mapping:
                a = mapping[i]
                b = mapping[j]
                val = 1
                for nn, r, t in zip(N, deg, c):
                    val *= harmonic(nn, r, i, j, t)
                if val:
                    rows.append(a * m + b)
                    cols.append(v)
                    data.append(val / (diag[a] * diag[b]))
        mat = csr_matrix((data, (rows, cols)), shape=(m * m, nv))
        const = cp.reshape(mat @ x, (m, m), order="C") >> 0
        cons.append(const)
        blocks.append((list(deg), diag, const))
    if not w and not basic and not unscaled:
        for r in range(n // 2 + 1):
            I = [i for i in range(2, n + 1, 2) if r <= i <= n - r]
            if not I:
                continue
            diag = [sqrt(harmonic(n, r, i, i, i) * comb(n, i) * unit) for i in I]
            m = len(I)
            T = np.zeros((m * m, nv))
            for a, i in enumerate(I):
                for b, j in enumerate(I):
                    for k in A:
                        c = (i + j - k) // 2
                        if c < 0 or c > min(i, j) or i + j - c > n:
                            continue
                        mult = comb(k, i - c) * comb(n - k, c)
                        row = mult * A[k]
                        if i in A and j in A:
                            row = row - V[keys[(*sorted((i, j, k)), 0)]]
                        T[a * m + b] += row * (harmonic(n, r, i, j, c) / (diag[a] * diag[b]))
            const = cp.reshape(csr_matrix(T) @ x, (m, m), order="C") >> 0
            cons.append(const)
            blocks.append((["outside", r], diag, const))
    prob = cp.Problem(cp.Maximize(obj @ x / unit), cons)
    if unscaled:
        opt = prob.solve(solver="CLARABEL", tol_gap_rel=1e-9, tol_feas=1e-9)
    else:
        opt = unit * prob.solve(
            solver="CLARABEL", tol_gap_rel=1e-10, tol_feas=1e-10, tol_gap_abs=1e-10
        )
    cutoff = 1e-11 if unscaled else 1e-15
    print(n, d, w, M, nv, prob.status, opt, flush=True)
    if save and opt is not None and 0 < opt < M:
        scale = 10**48
        weights = []
        for name, z, c, eq in scalar:
            val = float(c.dual_value) * (-1 if eq else 1)
            if abs(val) > cutoff:
                weights.append(name + [round(val * unit * scale / z)])
        gram = []
        for deg, diag, c in blocks:
            e, u = np.linalg.eigh(c.dual_value)
            parts = []
            for val, vec in zip(e, u.T):
                if val > cutoff:
                    col = [round(sqrt(val * unit) * 10**24 * t / m) for t, m in zip(vec, diag)]
                    if any(col):
                        parts.append([1, col])
            if parts:
                gram.append([deg, parts])
        result = dict(
            family="cw" if w else "bin",
            n=n,
            d=d,
            w=w,
            upper=M - 1,
            scale=scale,
            weights=weights,
            blocks=gram,
        )
        Path(f"certificates/triple_{n}_{d}_{w}.json").write_text(
            json.dumps(result, separators=(",", ":")) + "\n"
        )
    return opt


if __name__ == "__main__":
    for s in sys.argv[1:]:
        # Prefix u for unscaled, b for the earlier binary model without outside blocks.
        args = list(map(int, s.lstrip("ub").split(",")))
        solve(*args, save=len(args) == 4, unscaled=s.startswith("u"), basic=s.startswith("b"))
