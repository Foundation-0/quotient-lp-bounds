"""Numerical search in the invariant harmonics of a rotation group."""

import os

os.environ["OPENBLAS_NUM_THREADS"] = "1"
import numpy as np, scipy.linalg as la
from scipy.sparse import csr_matrix
from scipy.spatial.transform import Rotation
from ctypes import CDLL, c_void_p
import sys, time
from pathlib import Path

basis = CDLL("./work/fast.so").basis
basis.restype = None


def unit(x):
    return x / np.linalg.norm(x, axis=1)[:, None]


def raw(x):
    x = np.ascontiguousarray(x)
    v = np.empty((len(deg), 3, len(x)))
    basis(t, h, kind, len(x), c_void_p(x.ctypes.data), c_void_p(v.ctypes.data))
    return v


def invariant(group):
    R = Rotation.create_group(group).as_matrix()
    seeds = unit(np.random.normal(size=(26 if group == "T" else 14, 3)))
    u = raw((seeds @ R).reshape(-1, 3))[:, 0].reshape(len(deg), len(R), -1).mean(axis=1)
    rows = []
    for l in range(1, t + 1):
        ix = np.where(deg == l)[0]
        v, s, _ = la.svd(u[ix], full_matrices=False)
        for z in v.T[s > 1e-7]:
            a = np.zeros(len(deg))
            a[ix] = z
            rows.append(a)
    return np.array(rows), R


def setup(group, T):
    global t, h, kind, deg, P, L, N, R
    t = T
    h = (
        int(group[1:])
        if group.startswith("D")
        else int(group)
        if group.isdigit()
        else 2
    )
    kind = int(not group.isdigit())
    deg = np.array(
        [
            l
            for m in range(0, t + 1, h)
            for l in range(max(m, 1), t + 1)
            for j in range(1 + (m > 0))
            if (l % 2 == 0 if kind == 0 else l % 2 == j)
        ]
    )
    if group.startswith("D"):
        R = Rotation.from_euler("z", np.arange(h)[:, None] * 2 * np.pi / h).as_matrix()
        R = np.concatenate([R, R @ np.diag([-1, 1, -1])])
        P = None
        L = deg
    elif kind:
        P, R = invariant(group)
        L = (P * P) @ deg
        P = csr_matrix(P)
    else:
        P = None
        L = deg
        R = np.concatenate(
            [
                Rotation.from_euler(
                    "z", np.arange(h)[:, None] * 2 * np.pi / h
                ).as_matrix()
                * sign
                for sign in [1, -1]
            ]
        )
    N = (len(L) + 1) // 2


def fj(x):
    v = raw(x)
    if P is not None:
        v = (P @ v.reshape(len(v), -1)).reshape(-1, 3, N)
    return v[:, 0].sum(axis=1), v[:, 1:].reshape(len(L), -1)


def step(x, dx):
    c = x[:, 2]
    a, b = unit(x[:, :2]).T
    return unit(
        x
        + dx[:N, None] * np.stack((a * c, b * c, -np.hypot(*x[:, :2].T)), axis=1)
        + dx[N:, None] * np.stack((-b, a, np.zeros(N)), axis=1)
    )


def lm(x, nstep=250):
    f, J = fj(x)
    damp = 0.03
    cost = f @ f
    for k in range(nstep):
        if cost < 1e-19:
            break
        A = J @ J.T
        scale = np.mean(A.diagonal())
        for it in range(14):
            H = A.copy(order="F")
            H.flat[:: len(f) + 1] += scale * damp
            _, b, info = la.lapack.dposv(H, -f, overwrite_a=True, overwrite_b=True)
            if info:
                damp *= 10
                continue
            dx = b @ J
            y = step(x, dx)
            g, B = fj(y)
            value = g @ g
            if value < cost:
                u = (cost - value) / (cost - scale**2 * damp**2 * (b @ b))
                damp = max(1.0e-16, damp * max(0.16, 1.0 - (2 * u - 1) ** 3))
                break
            damp *= 3
        else:
            break
        if cost - value < cost * 1.0e-9 and damp > 1.0e-9:
            break
        x, f, J, cost = y, g, B, value
    return x, cost, k


def init():
    # Greedy farthest insertion into the quotient.
    y = unit(np.random.normal(size=(N * 10, 3)))
    d = np.zeros(len(y))
    out = []
    for i in range(N):
        j = d.argmin()
        out.append(y[j])
        d = np.maximum(d, (y @ (y[j] @ R).T).max(axis=1))
    return np.array(out)


if __name__ == "__main__":
    group = sys.argv[1]
    np.random.seed(int(sys.argv[2]))
    for T in map(int, sys.argv[3:]):
        path = Path(f"work/{group}_{T}.txt")
        if path.exists():
            continue
        setup(group, T)
        print(group, t, len(L), N, len(R) * N, flush=True)
        best = 1e100
        st = time.time()
        for k in range(int(os.getenv("TRIALS", "100"))):
            if path.exists():
                break
            x = init() if k % 3 else unit(np.random.normal(size=(N, 3)))
            y, cost, it = lm(x, int(os.getenv("STEPS", "230")))
            if cost < best or k % 10 == 0:
                print(t, k, cost, it, round(time.time() - st, 2), flush=True)
            best = min(cost, best)
            if cost < 1e-18:
                np.savetxt(path, y)
                break
