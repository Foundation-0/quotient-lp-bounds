"""Split a dual code at every possible minimum weight."""

import split
from lp import json, K, comb, Path, sys


def test(q, n, k, d):
    split.q = q
    K.cache_clear()
    split.a.lp.setup(q)
    h = n - k
    U = n * (q - 1) * q ** (h - 1) // (q**h - 1)
    terms = []
    for w in range(1, U + 1):
        if sum(comb(n - w, i) * (q - 1) ** i for i in range((d + 1) // 2)) > q ** (
            h - 1
        ):
            continue
        co = split.search(n, h, w, [], [], max(d + 1, 6), dual_distance=d)
        if not co:
            print("failed", q, n, k, d, w, flush=True)
            return
        terms.append([w, co])
        print("covered", q, n, k, d, w, len(co), flush=True)
    return ["dualsplit", terms]


if __name__ == "__main__":
    q, n, k, d = 9, 128, 122, 5
    z = test(q, n, k, d)
    if z:
        (Path(sys.argv[1]) / f"dualsplit{q}.jsonl").write_text(
            json.dumps([n, k, d, z]) + "\n"
        )
