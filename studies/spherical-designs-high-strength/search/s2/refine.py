"""Refine numerical seeds in two stereographic coordinates per representative."""

import os

os.environ["OPENBLAS_NUM_THREADS"] = "1"
import numpy as np, scipy.linalg as la
import sys, subprocess, json
from pathlib import Path
from math import factorial as fact
import gmpy2 as mp
from scipy.spatial.transform import Rotation
from ctypes import CDLL, c_void_p
from scipy.sparse import csr_matrix

mp.get_context().precision = 213
basis = CDLL("./work/fast.so").basis
basis.restype = None
M = mp.mpfr


def orient(x):
    if group == "I":
        rv = Rotation.create_group("I").as_rotvec()
        w = rv[np.abs(np.linalg.norm(rv, axis=1) - 2 * np.pi / 5) < 1e-6] / (
            2 * np.pi / 5
        )
        z = w[0]
        v = w[np.where(w @ z > 0.4)[0][1]]
        u = v - z * (z @ v)
        u /= np.linalg.norm(u)
        x = x @ np.column_stack([u, np.cross(z, u), z])
    f = x[:, 2] < 0
    x[f] *= [-1, 1, -1] if not group.isdigit() else [-1, -1, -1]
    return x[:, :2] / (1 + x[:, 2, None])


def polyrows():
    if group == "I":
        a, b, c = 6, 10, 15
        f, g, k = (
            [-1, 11, 1],
            [1, 228, 494, -228, 1],
            [1, -522, -10005, 0, -10005, 522, 1],
        )
    elif group == "T":
        a, b, c = 3, 4, 6
        f, g, k = [-1, 0, 1], [1, 0, 14, 0, 1], [1, 0, -33, 0, -33, 0, 1]
    else:
        a, b, c = 4, 6, 9
        f, g, k = [1, 14, 1], [-1, 2, -1], [1, -34, 0, 34, -1]
    for u in [0, 1]:
        p = np.array(k if u else [1], dtype=object)
        for i in range((t - u * c) // a + 1):
            q = p
            for j in range((t - u * c - i * a) // b + 1):
                l = u * c + i * a + j * b
                if l:
                    yield l, q[len(q) // 2 :]
                q = np.convolve(q, g)
            p = np.convolve(p, f)


def norm(l, m):
    return mp.sqrt(M(fact(l - m) * fact(l + m))) / fact(l)


def rows():
    if group.isdigit() or group.startswith("D"):
        for key in keys:
            if key[0] % 2 == (key[2] if group.startswith("D") else 0):
                yield {key: 1 / norm(*key[:2])}
    else:
        for l, p in polyrows():
            d = {
                (l, i * h, l % 2): M(v * (2 if i else 1)) for i, v in enumerate(p) if v
            }
            scale = max(abs(v) * norm(*k[:2]) for k, v in d.items())
            yield {k: v / scale for k, v in d.items()}


def jac(x):
    a, b = x.astype(float).T
    inv = 2 / (1 + a * a + b * b)
    y = np.ascontiguousarray(np.stack([a * inv, b * inv, inv - 1], axis=1))
    v = np.empty((len(keys), 3, len(a)))
    basis(t, h, 2, len(x), c_void_p(y.ctypes.data), c_void_p(v.ctypes.data))
    P = np.zeros((len(L), len(keys)))
    index = {k: i for i, k in enumerate(keys)}
    for j, row in enumerate(L):
        for k, r in row.items():
            l, m, _ = k
            P[j, index[k]] = float(
                r * norm(l, m) / mp.sqrt((2 * l + 1) * (2 if m else 1))
            )
    Q = (csr_matrix(P) @ v.reshape(len(v), -1)).reshape(len(L), 3, len(x))
    fac = inv / np.hypot(a, b)
    J = np.stack(
        [fac * (a * Q[:, 1] - b * Q[:, 2]), fac * (b * Q[:, 1] + a * Q[:, 2])], axis=2
    ).reshape(len(Q), -1)
    print("raw residual", np.max(abs(Q[:, 0].sum(axis=1))), J.shape, flush=True)
    return J


def values(x):
    data = f"{t} {h} {len(x)}\n" + "\n".join(" ".join(str(z) for z in row) for row in x)
    out = subprocess.check_output(["work/residual"], input=data, text=True)
    vals = {}
    for line in out.splitlines():
        l, m, *parts = line.split()
        for j, v in enumerate(parts):
            vals[int(l), int(m), j] = M(v)
    return np.array([float(sum(v * vals[k] for k, v in row.items())) for row in L])


def run(path):
    global t, h, group, L, keys
    group, T = path.stem.split("_")
    t = int(T)
    h = {"O": 4, "I": 5, "D5": 5, "T": 2}.get(group) or int(group)
    outfile = Path(os.environ.get("BOXDIR", "results")) / f"s2_{t:03d}.json"
    if outfile.exists():
        return
    print("refining", path, flush=True)
    x = np.vectorize(M, otypes=[object])(orient(np.loadtxt(path)))
    keys = [
        (l, m, i)
        for m in range(0, t + 1, h)
        for l in range(max(1, m), t + 1)
        for i in range(1 + (m > 0))
    ]
    L = list(rows())
    J = jac(x)
    freeze = -1 if len(L) == 2 * len(x) else int(np.abs(x[:, ::-1]).argmax())
    free = np.arange(2 * len(x)) != freeze
    B = la.inv(J[:, free])
    print("inverse norm", la.norm(B, np.inf), flush=True)
    for _ in range(8):
        F = values(x)
        print(float(max(abs(F))), flush=True)
        if max(abs(F)) < 1.0e-40:
            break
        if max(abs(F)) > 1.0e-3:
            raise ValueError("seed residual")
        x.ravel()[free] -= np.vectorize(M, otypes=[object])(B @ F)
    else:
        raise ValueError("no convergence")
    doc = dict(
        t=t,
        group="C" + group + "i" if group.isdigit() else group,
        n=len(x) * ({"I": 60, "O": 24, "T": 12}.get(group) or 2 * h),
        fixed=freeze,
        bits=128,
        radius_bits=67,
        ab=[[int(round(v * 2**128)) for v in row] for row in x],
    )
    outfile.write_text(json.dumps(doc, separators=(",", ":")) + "\n")


if __name__ == "__main__":
    for p in sys.argv[1:]:
        run(Path(p))
