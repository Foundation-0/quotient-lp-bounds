"""Extra frontier pass. Test scale variants and pure shortenings."""

from pathlib import Path
import sys, json
from cone import globalrows, isolate, holes, D


def cut(n, r, d, X, t, h, imp=False):
    for e in [2, 0]:
        R, F = globalrows(n, r, d, t, h, e)
        if imp:
            R["imp"] = [-1] + [int(i < d) for i in range(1, n + 1)]
        for size in [n, 0]:
            v = isolate(R, F, X, [0], (1 << r) - 1, size)
            if v:
                return v


def pure(n, r, d, t, h=None):
    X = holes(n, r, d, list(range(d, n + 1)))
    if t == "E":
        X = [i for i in X if i % 2 == 0]
    if not X:
        return [["empty"]]
    v = cut(n, r, d, X, t, h)
    if v:
        return [["end", v]]
    if t == "E" and d >= 5:
        for a in range(1, min(d - 3, 5)):
            s = holes(n - a, r - 2 * a, d - a, list(range(d - a, n - a + 1)))
            z = cut(n - a, r - 2 * a, d - a, [i for i in s if i % 2 == 0], t, None)
            if z:
                return [["child", a, z]]
    if t == "M" and h == None:
        child = []
        for j in [-1, *range(1, (d + 1) // 2)]:
            p = pure(n, r, d, "M", j)
            if not p:
                return
            child.append(p)
        return [["split", child]]


def find(n, r, d):
    X = list(range(1, n + 1))
    g = cut(n, r, d, X, "G", None, True)
    if not g:
        return
    e = pure(n, r, d, "E")
    if e:
        m = pure(n, r, d, "M")
        if m:
            return [n, r, d, g, e, m]


if __name__ == "__main__":
    out = json.loads(Path(sys.argv[2]).read_text())
    done = {(n, r, d) for n, r, d, *_ in out}
    for d in range(5, 23):
        for r in range(9, 85):
            nn = [n for n in range(r + 1, 257) if D[n, n - r][0] < d == D[n, n - r][1]]
            if not nn or nn[-1] == 256 or (d <= 10 and r > 4 * d + 2):
                continue
            for n in nn[-3:][::-1]:
                if (n, r, d) in done:
                    continue
                hit = find(n, r, d)
                if hit:
                    print(n, r, d, str(hit[4])[:12], flush=True)
                    out.append(hit)
                    Path(sys.argv[1]).write_text(
                        json.dumps(out, separators=(",", ":")) + "\n"
                    )
