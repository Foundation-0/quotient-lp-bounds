"""Reconstruct the Butson starts and replay the CPU-only contact search."""
import itertools
import os
from pathlib import Path
import warnings

os.environ["CUDA_VISIBLE_DEVICES"] = ""
for key in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[key] = "1"

import numpy as np
from scipy.optimize import OptimizeWarning, linprog, minimize

HERE = Path(__file__).resolve().parent


def butson():
    """Enumerate a dephased BH(12,3). Every row difference is balanced."""
    candidates = []
    for zeros in itertools.combinations(range(1, 12), 3):
        other = [j for j in range(1, 12) if j not in zeros]
        for ones in itertools.combinations(other, 4):
            row = np.zeros(12, dtype=np.int8)
            row[other] = 2
            row[list(ones)] = 1
            candidates.append(row)

    def extend(rows, pool):
        if len(rows) == 12:
            return np.array(rows)
        if len(pool) < 12-len(rows):
            return None
        for i, r in enumerate(pool):
            rest = pool[i+1:]
            ok = (np.sum(rest == r, 1) == 4) & (np.sum((rest-r) % 3 == 1, 1) == 4)
            result = extend(rows+[r], rest[ok])
            if result is not None:
                return result
            if len(rows) == 1:
                break  # Column permutations fix the first nonconstant row.
        return None

    return extend([np.zeros(12, dtype=np.int8)], np.array(candidates))


def base():
    A = butson()
    theta = 2*np.pi/3
    E = np.exp(1j*theta*np.arange(3))
    B = np.vstack([np.kron(np.eye(12), E[:, None]),
                   -np.kron(np.exp(1j*theta*A), E[:, None])/np.sqrt(12)])
    t = 1/(1+2*np.sqrt(48))
    X = np.column_stack((B.real*np.sqrt(1-t), B.imag*np.sqrt(1-t),
                         np.repeat([1, -1], 36)*np.sqrt(t)))
    return X, t


def refine(Y, t, start, scales, gap):
    """Adapt the multiscale tangent objective from Wave 1 design_search."""
    Y = np.ascontiguousarray(Y)
    Q = Y@Y.T
    E = scales.reshape(-1, 1)
    E2 = E*E
    W = ((Q > 0) & (Q < .99))/np.maximum(E2, E2.T)
    target = t-gap

    def objective(z, export=False):
        v = z.reshape(len(Y), -1)
        H = v[:, -1:]*E
        D = v[:, :-1]*E2
        D -= Y*(D*Y).sum(1)[:, None]
        r = (D*D).sum(1)[:, None]+H*H
        C = np.sqrt(1+r)
        if export:
            return np.column_stack((Y+D, H))/C
        b = r/(1+C)
        s = D@Y.T-target*b
        F = gap+s+s.T+D@D.T+H@H.T-target*b@b.T
        val = np.maximum(F*W, 0)
        over = np.maximum(abs(H)/E-1, 0)
        M = val*W
        G = M@(Y+D)-target*D*(M@C)/C
        G -= Y*(G*Y).sum(1)[:, None]
        grad = np.column_stack((G*E2, (M@H-target*H*(M@C)/C)*E+np.sign(H)*over))
        return .25*(val*val).sum()+.5*(over*over).sum(), grad.ravel()

    z = np.column_stack((np.zeros_like(Y), start))
    sol = minimize(objective, z.ravel(), jac=True, method="L-BFGS-B",
                   options=dict(ftol=1e-24, gtol=1e-13, maxiter=1500, maxcor=12))
    return objective(sol.x, True)


def construct(X, t, n, scale, gap):
    idx = np.arange(0, 30, 3)
    h = np.zeros(len(X))
    h[idx] = np.tile([1, -1], 5)
    s = np.repeat(.15**np.arange(5), 2)*np.tile(scale, 5)
    sig = np.full(len(X), np.min(s)*.4)
    sig[idx] = s
    Y = refine(X, t, h, sig, gap)
    if n == len(X):
        return Y
    poles = []
    for sign in [1, -1]:
        with warnings.catch_warnings():
            # SciPy forwards the 'threads' option directly to HiGHS.
            warnings.filterwarnings("ignore", "Unrecognized options.*threads", OptimizeWarning)
            result = linprog(np.r_[np.zeros(X.shape[1]), 1],
                             A_ub=np.column_stack((Y[:, :-1], -np.ones(len(Y)))),
                             b_ub=-sign*Y[:, -1], bounds=(-1, 1), method="highs",
                             options={"threads": 1})
        if not result.success:
            raise RuntimeError(result.message)
        v = np.r_[result.x[:-1], sign]
        poles.append(v/np.linalg.norm(v))
    poles.sort(key=lambda w: (Y@w).max())
    return np.vstack((Y, poles[:n-len(X)]))


if __name__ == "__main__":
    X, t = base()
    (HERE/"wins").mkdir(exist_ok=True)
    for n, scale, gap in [(72, (.65, .65), 1e-10),
                          (73, (.50, .26), 3e-11),
                          (74, (.26, .26), 2e-11)]:
        U = construct(X, t, n, scale, gap)
        peak = (U@U.T-np.eye(n)).max()
        if peak >= t-.99*gap:
            raise RuntimeError(f"Numerical search drift at {n}, peak {peak}")
        print(n, peak)
        np.savetxt(HERE/"wins"/f"d26_n{n}.csv", U, delimiter=",", fmt="%.17g")
