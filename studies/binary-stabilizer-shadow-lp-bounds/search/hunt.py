import sys, json
from cone import D, globalrows, isolate, holes, impurity, sep, glob
from math import comb
from pathlib import Path


def local(n, r, d, t, h, X, w, extra=None, count=0):
    xyz = []
    for i in X:
        for j in X:
            if j < i or (i + j - w) % 2:
                continue
            for y in range(
                max(0, j - w, (i + j - 2 * w + 1) // 2),
                min(n - w, (i + j - w) // 2) + 1,
            ):
                xyz.append((w + y - i, w + y - j, y))
    if not xyz:
        return {"empty": 1}
    R, free = globalrows(n, r, d, t, h, 1)
    if extra:
        R.update(extra)
    H = {
        l: [row[0] + row[w]] + [row[w - x + y] + row[w - z + y] for x, z, y in xyz]
        for l, row in R.items()
    }
    if count:
        H["pair"] = [-count] + [2 * int(x == z == 0 and y == n - w) for x, z, y in xyz]
    for a in range(d):
        for b in range(a, d - a):
            for c in range(min(n - w + 1, d - a - b)):
                if a + b + c == 0 or a + b > w:
                    continue
                F = comb(w, a) * comb(w - a, b) * comb(n - w, c) * 3**c

                def fun(x, z, y):
                    return (
                        4 ** (a + b + c)
                        * (comb(x, a) * comb(z, b) + comb(x, b) * comb(z, a))
                        * comb(y, c)
                        - 2 * F
                    )

                l = f"m{a},{b},{c}"
                H[l] = [fun(w, 0, 0)] + [fun(*p) for p in xyz]
                free.add(l)
    return isolate(H, free, list(range(1, len(xyz) + 1)), [0], (1 << (r - 1)) - 1)


def plot(n, r, d, X):
    # Bound number of ordered full pairs at each small difference separately
    X = X.copy()
    path = []
    caps = {}
    for w in list(X):
        if 4 * w >= 3 * n:
            break
        for ct in range(0, 14, 2):
            v = local(n, r, d, "E", None, X, w, count=ct)
            if v:
                path.append(["local", w, ct, v])
                if ct == 0:
                    X.remove(w)
                else:
                    caps[w] = ct - 2
                break
        else:
            break
    extra = {}
    for j in X:
        if 3 * j <= 2 * n or any(i not in caps for i in X if i < j):
            continue
        for m in [14, 18, 20, 22, 24, 26, 28]:
            extra[f"p{j},{m}"] = [(3 * j - 2 * n) * m * m] + [
                3 * max(0, j - i) * caps.get(i, 0)
                - (2 * (3 * j - 2 * n) * m - 3 * j) * (i == n)
                for i in range(1, n + 1)
            ]
    if not extra:
        return
    v = local(n, r, d, "E", None, X, n, extra)
    if v:
        path.append(["local", n, 0, v])
        X.remove(n)
        z = sep(n, r, d, X, "E")
        if z:
            return path + [["end", z]]


def branch(n, r, d, t, h, X, hard):
    X = [i for i in X if t != "E" or not i % 2]
    z = sep(n, r, d, X, t, h)
    if z:
        return [["end", z]]
    if t == "M" and h == None:
        sub = [branch(n, r, d, t, j, X, hard) for j in [-1, *range(1, (d + 1) // 2)]]
        if all(sub):
            return [["split", sub]]
    if d == 4:
        if n in X:
            v = local(n, r, d, t, h, X, n)
            if v:
                X.remove(n)
                z = sep(n, r, d, X, t, h)
                if z:
                    return [["local", n, 0, v], ["end", z]]
        if t == "E" and hard and n in X:
            return plot(n, r, d, X)
    elif hard:
        path, done = glob(n, r, d, t, h, X)
        if done:
            return [["zero", i, v] if i else ["end", v] for i, v in path]


def attempt(n, r, d, hard=False):
    imp = impurity(n, r, d)
    if not imp:
        return
    X = holes(n, r, d, list(range(d, n + 1)))
    if not X:
        return [n, r, d, imp, [], []]
    M = branch(n, r, d, "M", None, X, hard)
    if not M:
        return
    E = branch(n, r, d, "E", None, X, hard)
    if E:
        return [n, r, d, imp, E, M]


def targets():
    for r, lo, hi in [(9, 34, 39), (10, 69, 86), (11, 139, 167)]:
        for n in range(lo, hi + 1):
            if D[n, n - r][1] == 4:
                yield n, r, 4, True
    for d in range(5, 12):
        for r in range(10, 42):
            nn = [n for n in range(r + 1, 257) if D[n, n - r][0] < d == D[n, n - r][1]]
            if nn and nn[-1] != 256:
                for n in nn[-3:]:
                    yield n, r, d, (n == nn[-1] and n < 130)


if __name__ == "__main__":
    out = []
    for n, r, d, hard in targets():
        proof = attempt(n, r, d, hard)
        if proof:
            out.append(proof)
            print(n, r, d, len(str(proof)), flush=True)
            Path(sys.argv[1]).write_text(json.dumps(out, separators=(",", ":")) + "\n")
