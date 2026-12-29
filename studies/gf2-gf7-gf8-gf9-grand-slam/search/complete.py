"""Reconstruct missing LP pairs from consecutive-distance simplex runs."""

import lp
from lp import sys, json, Path
import subprocess


def finish(q, p):
    lp.setup(q)
    wanted = {}
    with (p / f"base{q}.jsonl").open() as f:
        for (a, k, b), line in zip(lp.gaps(), f, strict=True):
            n, y, d, z = json.loads(line)
            if (a, k, b) != (n, y, d):
                raise ValueError("base order")
            if q == 2 and d % 2:
                n, d = n + 1, d + 1
            if not z:
                wanted.setdefault(n, {})[d] = k
    methods = ["advance", "tableau"] if q == 2 else ["advance", "precise", "tableau"]
    for name in methods:
        good = bad = 0
        with (p / f"{name}{q}.jsonl").open("w") as out:
            for n, missing in sorted(wanted.items()):
                if not missing:
                    continue
                t = subprocess.run(
                    [
                        str(p / name),
                        str(q),
                        str(n),
                        str(min(missing)),
                        str(max(missing)),
                    ],
                    stdout=subprocess.PIPE,
                    text=True,
                )
                for l in t.stdout.splitlines():
                    ds, xx, yy = l.split(":")
                    d = int(ds.split()[0])
                    if d not in missing:
                        continue
                    k = missing[d]
                    X, Y = sorted(map(int, xx.split())), sorted(map(int, yy.split()))
                    z = lp.exact(n, k, d, [], 0, X, Y)
                    if not isinstance(z, str):
                        good += 1
                        print(json.dumps([n, k, d, z], separators=(",", ":")), file=out)
                        del missing[d]
                bad += len(missing)
                print(name, q, n, good, bad, list(missing), flush=True)
                out.flush()
        print("TOTAL", name, q, good, bad, flush=True)

    if bad:
        raise ArithmeticError("missing exact pairs")


if __name__ == "__main__":
    finish(int(sys.argv[1]), Path(sys.argv[2]).resolve())
