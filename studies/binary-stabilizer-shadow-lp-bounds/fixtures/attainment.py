"""Construct high-rate pure distance-three examples via quaternary projective columns."""

from itertools import product
from pathlib import Path
import json

# I=0, X=1, Z=w, Y=w^2 over the field with w^2=w+1.
MUL = ((0, 0, 0, 0), (0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2))


def points(m):
    for v in product(range(4), repeat=m):
        if any(v) and next(a for a in v if a) == 1:
            yield v


def plane_seeds():
    # Subset dynamic program for zero sum of v times conjugate transpose v.
    # Pack the nine matrix entries into disjoint pairs of bits.
    found = {(0, 0): []}
    for v in points(3):
        h = sum(MUL[a][MUL[b][b]] << (6*i + 2*j)
                for i, a in enumerate(v) for j, b in enumerate(v))
        found.update({(size+1, mask ^ h): cols+[v]
                      for (size, mask), cols in found.items()})
    return {b: found[b, 0] for b in range(8, 16)}


def build(n, r, seeds):
    m = r // 2
    b = 8 + n % 8
    cols = [(0,) * (m-3) + v for v in seeds[b]]
    standard = [tuple(int(i == j) for i in range(m-1)) for j in range(m-3)]
    extra = [x for x in points(m-1) if any(x[:m-3]) and x not in standard]
    lines = (standard + extra)[:(n-b)//4]
    if len(lines) < 4 or len(lines) % 2 or b+4*len(lines) != n:
        raise ValueError("insufficient affine lines")
    for x in lines:
        cols += [x+(t,) for t in range(4)]
    rows = ["".join("IXZY"[MUL[s][v[i]]] for v in cols)
            for i in range(m) for s in (1, 2)]
    if r % 2:
        rows += ["I" * (n-4) + "ZYXI"]
    logical = "I" * b + "ZYX" + "I" * (n-b-3)
    return dict(name=f"Projective {n}.{r}", n=n, k=n-r, d=3, pure=True,
                rows=rows, logical=logical)


def check(case):
    n, rows = case["n"], case["rows"]

    def syndrome(g):
        return sum((sum(a != b and "I" not in (a, b) for a, b in zip(g, row)) % 2) << j
                   for j, row in enumerate(rows))

    if any(syndrome(g) for g in rows + [case["logical"]]):
        raise ValueError("noncommutation")
    singles = {syndrome("I"*j + a + "I"*(n-j-1)) for a in "XZY" for j in range(n)}
    if len(singles) != 3*n or 0 in singles:
        raise ValueError("weight-one or weight-two normalizer element")

    def pack(g):
        return sum("IXZY".index(a) << (2*i) for i, a in enumerate(g))

    space = {0}
    for g in rows:
        u = pack(g)
        space |= {v ^ u for v in space}
    if len(space) != 1 << (n-case["k"]) or pack(case["logical"]) in space:
        raise ValueError("wrong rank or logical in stabilizer")


if __name__ == "__main__":
    blocks = plane_seeds()
    data = [build(n, r, blocks)
            for r, lo, hi in [(9, 28, 39), (10, 62, 86), (11, 128, 167)]
            for n in range(lo, hi+1)]
    for item in data:
        check(item)
    Path(__file__).with_suffix(".json").write_text(json.dumps(data, indent=2) + "\n")
    print(len(data), "pure distance-three examples")
