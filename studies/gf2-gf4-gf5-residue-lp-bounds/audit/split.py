"""Independent test of split character sums and the projective pencil partition."""

from pathlib import Path
import runpy
from math import comb

helpers = runpy.run_path(str(Path(__file__).with_name("exhaustive.py")))
echelon, wt, point, check = (
    helpers[key] for key in ("echelon", "wt", "point", "check")
)


def kr(q, n, w, j):
    return sum(
        comb(n - w, j - t) * comb(w, t) * (q - 1) ** (j - t) * (-1) ** t
        for t in range(j + 1)
    )


for q, L in ((2, 6), (4, 4), (5, 4)):
    total = 0
    for n in range(1, L + 1):
        for k in range(2, n + 1):
            for rows in echelon(q, n, k):
                F = [[0, 0, 0, 0], [0, 1, 2, 3], [0, 2, 3, 1], [0, 3, 1, 2]]

                def plus(c, a, x):
                    return tuple(
                        y ^ F[a][z] if q == 4 else (y + a * z) % q for y, z in zip(c, x)
                    )

                C = [(0,) * n]
                for row in rows:
                    C.extend([plus(c, a, row) for c in C for a in range(1, q)])
                d = min(map(wt, C[1:]))
                for x in C:
                    if not point(x):
                        continue
                    w = wt(x)
                    if (q - 1) * w >= q * d:
                        continue
                    total += 1
                    L0 = set(plus(C[0], a, x) for a in range(q))
                    counts = {}
                    for c in C:
                        t = sum(int(y != 0) for y, z in zip(c, x) if not z)
                        v = wt(c) - t
                        counts[v, t] = counts.get((v, t), 0) + 1
                        if c in L0:
                            continue
                        W = [wt(plus(c, a, x)) for a in range(q)]
                        check(
                            min(W) >= d and sum(W) == (q - 1) * w + q * t and t > 0,
                            "pencil",
                        )
                    for i in range(w + 1):
                        for j in range(n - w + 1):
                            S = sum(
                                m * kr(q, w, v, i) * kr(q, n - w, t, j)
                                for (v, t), m in counts.items()
                            )
                            check(S >= 0 and S % len(C) == 0, "split transform")
    print("split PASS", q, total)
