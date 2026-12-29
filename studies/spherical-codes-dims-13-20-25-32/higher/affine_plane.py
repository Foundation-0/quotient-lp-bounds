"""Optional CPU replay of the affine-plane lift. See README.md for derivation."""

from pathlib import Path
import os
from io import StringIO

for variable in (
    "OPENBLAS_NUM_THREADS",
    "OMP_NUM_THREADS",
    "MKL_NUM_THREADS",
    "BLIS_NUM_THREADS",
):
    os.environ[variable] = "1"
os.environ["CUDA_VISIBLE_DEVICES"] = ""
import numpy as np
from scipy.optimize import minimize

# Points in radial order, then lines ordered by parallel class.
dirs = [(1, j) for j in range(5)] + [(0, 1)]
pts = [(0, 0)] + [(i * x % 5, i * y % 5) for x, y in dirs for i in range(1, 5)]
lines = np.array(
    [[(a * x - b * y) % 5 == k for x, y in pts] for b, a in dirs for k in range(5)]
)
a = (1.4 - np.sqrt(0.96)) / 25
Y = np.vstack(
    [np.eye(25) * np.sqrt(0.96) + a, (0.04 - 0.48 * lines + a) / np.sqrt(0.96)]
)
U0 = np.array(
    [np.eye(25)[[0]].sum(axis=0)]
    + [np.eye(25)[1 + 4 * i : 5 + 4 * i].sum(axis=0) / 2 for i in range(6)]
).T
group = (
    [list(range(1 + 4 * i, 5 + 4 * i)) for i in range(6)]
    + [list(range(26 + 5 * i, 30 + 5 * i)) for i in range(6)]
    + [[25 + 5 * i] for i in range(6)]
    + [[0]]
)
Z = np.array([Y[g].mean(axis=0) for g in group]) @ U0


def unpack(x):
    """Restore the four-element orbits in the affine plane."""
    n, d = x.shape
    M = Y.copy()
    for i, p in enumerate(group[:12]):
        proj = Y[p] - Z[i] @ U0.T
        M[p] = proj * np.sqrt((1 - x[i] @ x[i]) / (1 - Z[i] @ Z[i])) + x[i, :7] @ U0.T
    for i, p in enumerate(group[12:], 12):
        M[p] = x[i, :7] @ U0.T
    N = np.zeros((n + 36, d + 18))
    N[:55, :25] = M
    for i, p in enumerate(group):
        N[p, 25:] = x[i, 7:]
    N[55:, :25] = x[19:, :7] @ U0.T
    N[55:, 25:] = x[19:, 7:]
    return N


def setup(n, d):
    """Each orbit uses one center. Its four contrasts are a scaled tetrahedron."""
    i, j = list(
        map(
            np.array,
            zip(*[(i, j) for i in range(n) for j in range(i if i < 12 else i + 1, n)]),
        )
    )
    off = np.where(
        (i < 6) & (j >= 6) & (j < 12) & (j != i + 6), 1 / (3 * np.sqrt(5)), 0
    )

    def constraints(v):
        X = v.reshape(n, d)
        Y = X.copy()
        B = np.linalg.norm(Y[12:], axis=1, keepdims=True)
        Y[12:] /= B
        s = np.ones(n)
        s[:12] = np.sqrt(np.maximum(1e-6, 1 - (Y[:12] * Y[:12]).sum(axis=1)))
        f = (Y[i] * Y[j]).sum(axis=1) + off * s[i] * s[j]
        c = Y[j] - Y[i] * (off * s[j] / s[i])[:, None]
        h = Y[i] - Y[j] * (off * s[i] / s[j])[:, None]
        for a, k in [(c, i), (h, j)]:
            z = k >= 12
            t = Y[k[z]]
            a[z] = (a[z] - t * (a[z] * t).sum(1)[:, None]) / B[k[z] - 12]
        mask = i == j
        f[mask] = (4 * f[mask] - 1) / 3
        c[mask] *= 4 / 3
        h[mask] *= 4 / 3
        return f, c, h

    def objective(v, t):
        f, c, h = constraints(v)
        e = np.maximum(f - t, 0)
        g = np.zeros((n, d))
        np.add.at(g, i, c * e[:, None])
        np.add.at(g, j, h * e[:, None])
        return e @ e * 0.5, g.ravel()

    return constraints, objective


def refine(x, c, steps=100):
    """Regularized linearized minimax subproblems, solved over dual simplex weights."""
    n, d = x.shape
    i, j = list(
        map(
            np.array,
            zip(*[(i, j) for i in range(n) for j in range(i if i < 12 else i + 1, n)]),
        )
    )
    idx = np.arange(len(i))
    f = c(x)[0]
    active = f > f.max() - 0.0001
    mass = active / active.sum()
    lam = 0.3
    for z in range(steps):
        f, C, H = c(x)
        J = np.zeros((len(i), n, d))
        J[idx, i] += C
        J[idx, j] += H
        A = J.reshape(len(i), -1)
        B = A @ A.T + 1e-12 * np.eye(len(i))
        # The binding indices support the positive simplex weights.
        for t in range(900):
            sel = idx[active]
            M = B[np.ix_(sel, sel)]
            h = lam * f[sel]
            h0 = np.mean(h)
            p, q = np.linalg.solve(M, np.column_stack([h - h0, np.ones(len(h))])).T
            y = (p.sum() - 1) / q.sum()
            w = p - q * y
            if w.min() < -1e-10:
                bad = w < -1.0e-10
                rate = mass[sel][bad] / (mass[sel][bad] - w[bad])
                mass[sel] += rate.min() * (w - mass[sel])
                remove = sel[bad][rate <= rate.min() + 1e-14]
                active[remove] = False
                mass[remove] = 0
                continue
            mass[sel] = np.maximum(w, 0)
            err = lam * f - B[:, sel] @ w - (y + h0)
            err[active] = 0
            if err.max() < 1e-12:
                break
            active[err.argmax()] = True
        step = -w @ A[sel] / lam
        predicted = f.max() - (y + h0) / lam
        fn = c(x + step.reshape(x.shape))[0]
        if t < 30 and np.linalg.norm(step) < 0.06:
            # second-order correction for binding constraints
            W = fn[sel]
            R = B[np.ix_(sel, sel)] + 1.0e-8 * np.eye(len(sel))
            V, L = np.linalg.solve(
                R, np.column_stack([W - W.mean(), np.ones(len(sel))])
            ).T
            xr = step - (V - L * (V.sum() / L.sum())) @ A[sel]
            fr = c(x + xr.reshape(n, d))[0]
            if fr.max() < fn.max():
                step = xr
                fn = fr
        diff = f.max() - fn.max()
        if diff > 0.02 * predicted and diff > 0:
            x = x + step.reshape(x.shape)
            if diff > 0.6 * predicted:
                lam = max(1.0e-6, lam * 0.5)
        else:
            lam = min(1e4, lam * 5.0)
        if np.linalg.norm(step) < 1e-10 or (
            predicted < 1e-12 and diff < 1.0e-12 and lam > 10.0
        ):
            break

    return x


def attempt(D, N, seed, iterations):
    d = D - 18
    n = N - 36
    k = D - 25
    rng = np.random.default_rng(seed)
    x = np.zeros((n, d))
    x[:19, :7] = Z
    h = np.zeros((6, k))
    if seed == 0:
        for j in range(6):
            h[j, (j // 2) % k] = (-1) ** j * 0.15 * 0.22 ** (j // (2 * k))
    else:
        h = rng.normal(0, 0.15, (6, k))
    x[12:18, 7:] = h
    for i in range(n - 19):
        x[i + 19, 7 + i // 2] = (-1) ** i
    c, obj = setup(n, d)
    a = minimize(
        obj,
        x.ravel(),
        args=(0.0399997,),
        jac=True,
        method="L-BFGS-B",
        options={"ftol": 1e-25, "gtol": 1e-12, "maxiter": 100, "maxcor": 16},
    )
    x = refine(a.x.reshape(n, d), c, iterations)
    x[12:] /= np.linalg.norm(x[12:], axis=1, keepdims=True)
    y = unpack(x)
    p = (y @ y.T - np.eye(len(y))).max()
    print("score", D, N, seed, c(x)[0].max(), p, flush=True)

    return y


if __name__ == "__main__":
    for D, N, seed, iterations in [(27, 59, 5, 600)]:
        source = Path(__file__).parent / f"wins/d{D}_n{N}.csv"
        rows = attempt(D, N, seed, iterations)
        buf = StringIO()
        np.savetxt(buf, rows, delimiter=",")
        if buf.getvalue() != source.read_text():
            raise ValueError(f"Numerical replay drift for {source}")
        print("Reproduced", source.name)
