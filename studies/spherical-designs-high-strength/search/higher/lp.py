import os

os.environ["OPENBLAS_NUM_THREADS"] = "1"
from scipy.optimize import linprog
import numpy as np
import json
from math import comb
from pathlib import Path


def attempt(d, t, m):
    p = max(2000, m * 200)
    x = np.cos(np.arange(p + 1) * np.pi / p)
    G = [np.ones(len(x)), x]
    for k in range(1, m):
        G.append(((2 * k + d - 2) * x * G[-1] - k * G[-2]) / (k + d - 2))
    active = np.arange(1, m + 1)
    Z = np.asarray(G[1:]).T
    result = linprog(
        -np.ones(m),
        -Z,
        np.ones(len(x)),
        bounds=[(None, None)] * t + [(None, 0)] * (m - t),
        options={"dual_feasibility_tolerance": 1.0e-9, "primal_feasibility_tolerance": 1.0e-9},
    )
    if not result.success:
        return
    LB = 2 * comb(d - 1 + t // 2, d - 1)
    print(d, t, LB, 1 - result.fun, list(active[t:][result.x[t:] < 0]), flush=True)
    if 1 - result.fun > LB + 0.001:
        out = [int(round(x * 10**10)) for x in result.x]
        while out and not out[-1]:
            out.pop()
        c0 = 10**10 + (500000 if t <= 19 else (1500000 if t <= 27 else 10000000))
        record = {"d": d, "t": t, "coefficients": [c0] + out, "bound": 1 - (-sum(out) // c0)}
        Path(f"tmp/ok{d}_{t}.json").write_text(json.dumps(record) + "\n")


if __name__ == "__main__":
    Path("tmp").mkdir(exist_ok=True)
    for d in (4, 5):
        for t in (
            [7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47]
            if d == 4
            else [7, 9, 11, 13]
        ):
            attempt(d, t, 78 if t == 41 else t * 2 + 8)
