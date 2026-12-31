"""Approximate seeds for left binary and right phase orbits on S^3."""

from pathlib import Path
from generate import norm, solve, sys, np
from math import comb


def forms(t, group):
    f = np.array([0, -1, 0, 0, 0, 1, 0])
    g = np.array([1, 0, 0, 0, 14, 0, 0, 0, 1])
    h = np.array([1, 0, 0, 0, -33, 0, 0, 0, -33, 0, 0, 0, 1])
    for a in range(t // 6 + 1):
        for b in range(t // 8 + 1):
            for c in range(2):
                m = 6 * a + 8 * b + 12 * c
                if m == 0 or m > t:
                    continue
                if group == "O" and (a + c) % 2:
                    continue
                F = [1]
                for p in [f] * a + [g] * b + [h] * c:
                    F = np.convolve(F, p)
                yield list(F)


def terms(t, group, h):
    for f in forms(t, group):
        m = len(f) - 1
        for j in range(m // 2, m + 1, h):
            term = []
            for a, c in enumerate(f):
                if c:
                    for i in range(max(0, j - m + a), min(a, j) + 1):
                        term.append(
                            (
                                int(c) * comb(a, i) * comb(m - a, j - i) * (-1) ** (a - i),
                                i,
                                m - a - j + i,
                                j - i,
                                a - i,
                            )
                        )
            yield m, j, f, term


def setup(t, group, h):
    rows = list(terms(t, group, h))
    fac = []
    E = []
    ix = []
    mix = []
    for k, (m, j, f, row) in enumerate(rows):
        weight = np.sqrt(
            (m + 1) / (sum(a * a / comb(m, l) for l, a in enumerate(f)) * comb(m, j))
        )
        if j * 2 != m:
            mix.append(k)
        ix.append(len(fac))
        for c, *e in row:
            E.append(e)
            fac.append(c * weight * (1j ** (m // 2)))
    fac = np.array(fac)[:, None]
    E = np.array(E).T[:, :, None]
    A = np.kron(np.eye(2), np.array([[1, 1j], [1, -1j]]))

    def calc(X, grad=True):
        Z = A @ X.T
        powers = np.concatenate(
            (
                np.ones((4, 1, len(X)), complex),
                np.tile(Z[:, None, :], (1, t, 1)).cumprod(axis=1),
            ),
            axis=1,
        )
        F = fac * powers[np.arange(4)[:, None, None], E, np.arange(len(X))].prod(axis=0)
        FF = np.add.reduceat(F.sum(axis=1), ix)
        residual = np.r_[FF.real, FF.imag[mix]]
        if not grad:
            return residual
        J = np.add.reduceat(F * E / Z[:, None], ix, axis=1)
        jac = np.einsum("ijk,il->jkl", J, A, optimize=True)
        jac -= np.einsum("ijk,jk->ij", jac, X)[:, :, None] * X
        jac = jac.reshape(len(ix), -1)
        return residual, np.r_[jac.real, jac.imag[mix]]

    return calc


def run(group, t, h, r, steps=150, rounds=40):
    Path("tmp").mkdir(exist_ok=True)
    calc = setup(t, group, h)
    rng = np.random.default_rng(5)
    best = 1e18
    for i in range(rounds):
        x, it, obj = solve(calc, norm(rng.normal(size=(r, 4))), steps)
        if obj < best:
            print(group, t, h, r, i, it, obj, flush=True)
            best = obj
            if best < 1.0e-18:
                np.savetxt(f"tmp/{group}-{t}-{h}-{r}.txt", x)
                break


if __name__ == "__main__":
    run(sys.argv[1], *map(int, sys.argv[2:]))
