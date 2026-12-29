"""Approximate cyclic seeds. This search does not participate in verification."""


def modes(d, t, h, j):
    l = t // 2 * 2
    for a in range(0, l + 1):
        for b in range(-l + a if a else 0, l + 1 - a):
            if j < 0:
                if (a + b) % (2 * h) or (a - b) % (-2 * j):
                    continue
            elif (a + j * b) % h or (d == 4 and (a + b) % 2):
                continue
            for i in range(0, (l - a - abs(b)) // 2 + 1):
                for k in range(0, (l - a - abs(b)) // 2 + 1 - i) if d == 5 else [0]:
                    if a or b or i or k:
                        yield a, b, i, k


import os, sys

os.environ["OPENBLAS_NUM_THREADS"] = "1"
import numpy as np
import scipy.linalg as la
from math import prod, factorial
from fractions import Fraction
from pathlib import Path


def moments(d, a, b, c):
    return Fraction(
        factorial(int(a)) * factorial(int(b)) * 2 ** int(a + b) * prod(range(1, 2 * int(c), 2)),
        prod(range(d, d + int(2 * (a + b + c)), 2)),
    )


def system(d, t, h, j):
    mm = list(modes(d, t, h, j))
    co = np.empty((len(mm), len(mm)))
    for p, (a, b, i, k) in enumerate(mm):
        for q, (u, v, m, n) in enumerate(mm):
            if a != u or b != v:
                co[p, q] = 0
                continue
            z = moments(d, i + m + a, abs(b), k + n + (a + b) % 2)
            co[p, q] = z / 2 if a or b else z - moments(d, i, 0, k) * moments(d, m, 0, n)
    T = la.inv(la.cholesky(co, lower=True))
    tar = np.array([float(moments(d, i, 0, k)) if a == b == 0 else 0 for a, b, i, k in mm])[
        :, None
    ]
    a, b, u, v = np.array(mm).T[:, :, None]
    nz = np.where((a + b * b).ravel())[0]
    coefs = [a + u, u, b.clip(0), (-b).clip(0)]
    if d == 5:
        coefs.append(2 * v + (a + b) % 2)
    coefs = np.array(coefs)
    A = np.eye(d, dtype=complex)
    A[:4, :4] = np.kron(np.eye(2), np.array([[1, 1j], [1, -1j]]))

    def calc(X, grad=True):
        Z = A @ X.T
        powers = np.concatenate(
            (
                np.ones((d, 1, len(X)), complex),
                np.tile(Z[:, None, :], (1, t, 1)).cumprod(axis=1),
            ),
            axis=1,
        )
        F = powers[np.arange(d)[:, None, None], coefs, np.arange(len(X))].prod(axis=0)
        front = T @ (F.sum(axis=1, keepdims=True) - len(X) * tar)
        out = np.concatenate((front.real.ravel(), front.imag.ravel()[nz]))
        if not grad:
            return out
        Jac = (F * coefs) / Z[:, None]
        jac = np.einsum("ijk,il->jkl", Jac, A, optimize=True)
        jac -= np.einsum("ijk,jk->ij", jac, X)[:, :, None] * X
        jac = T @ jac.reshape(len(mm), -1)
        return out, np.concatenate((jac.real, jac.imag[nz]))

    return calc


def norm(X):
    return X / la.norm(X, axis=1)[:, None]


def solve(calc, X, steps):
    lam = 0.03
    for it in range(steps):
        f, J = calc(X)
        old = f @ f
        if old < 1e-19:
            break
        H = J @ J.T
        avg = H.trace() / len(f)
        while True:
            u = -J.T @ la.solve(H + np.eye(len(H)) * (lam * avg), f, assume_a="pos")
            Y = norm(X + u.reshape(X.shape))
            g = calc(Y, False)
            ratio = (old - g @ g) / max(old - la.norm(f + J @ u) ** 2, 1.0e-30)
            if ratio > 1e-3:
                break
            lam *= 5
            if lam > 1000:
                return X, it, old
        X = Y
        if ratio > 0.7:
            lam = max(1e-13, lam * 0.35)
        if ratio < 0.2:
            lam *= 2
    return X, it, old


def run(d, t, h, j, r, steps, rounds, seed=0):
    Path("tmp").mkdir(exist_ok=True)
    calc = system(d, t, h, j)
    rng = np.random.default_rng(seed)
    best = 1e12
    for i in range(rounds):
        x, it, obj = solve(calc, norm(rng.normal(size=(r, d))), steps)
        if obj < best:
            print(d, t, h, j, r, i, it, obj, flush=True)
            best = obj
            if best < 1.0e-13:
                np.savetxt(f"tmp/{d}-{t}-{h}-{j}-{r}.txt", x)
                break


if __name__ == "__main__":
    run(*map(int, sys.argv[1:]))
