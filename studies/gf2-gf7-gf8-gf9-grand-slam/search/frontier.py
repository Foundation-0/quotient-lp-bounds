"""Compress or recover the ordinary LP sweep for the separate audit/sweep.py check."""

import gzip
import json
import sys
from pathlib import Path

root = Path(__file__).resolve().parents[1]


def encode(z):
    # Degenerate solutions can have unequal numbers of positive coordinates.
    x, y = sorted(map(int, z[2])), sorted(map(int, z[4]))
    return [x, y] if len(x) == len(y) else z


def pack(q, work, out):
    extra = {}
    for method in ["advance", "precise", "tableau"]:
        path = work / f"{method}{q}.jsonl"
        if path.exists():
            with path.open() as f:
                for n, k, d, z in map(json.loads, f):
                    extra[n, d] = z
    data = []
    with (work / f"base{q}.jsonl").open() as f:
        for n, k, d, z in map(json.loads, f):
            a, b = (n + 1, d + 1) if q == 2 and d % 2 else (n, d)
            data.append([n, k, d, encode(z or extra[a, b])])
    path = out / f"basis{q}.jsonl.gz"
    path.write_bytes(
        gzip.compress(
            "".join(
                json.dumps(row, separators=(",", ":")) + "\n" for row in data
            ).encode(),
            mtime=0,
        )
    )
    print("packed", q, len(data), path.stat().st_size)


def lift(q, out):
    import lp

    lp.setup(q)
    src = root / f"certificates/basis{q}.jsonl.gz"
    with gzip.open(src, "rt") as g, (out / f"base{q}.jsonl").open("x") as f:
        for target, row in zip(lp.gaps(), g, strict=True):
            n, k, d, z = json.loads(row)
            if (n, k, d) != target:
                raise ValueError(target)
            if len(z) == 2:
                a, b = (n + 1, d + 1) if q == 2 and d % 2 else (n, d)
                z = lp.exact(a, k, b, [], 0, *z)
                if isinstance(z, str):
                    raise ArithmeticError((q, n, k, d, z))
            print(json.dumps([n, k, d, z], separators=(",", ":")), file=f)
    print("lifted", q, flush=True)


if __name__ == "__main__":
    mode = sys.argv[1]
    if mode == "pack":
        for q in (2, 7, 8, 9):
            pack(q, Path(sys.argv[2]), Path(sys.argv[3]))
    elif mode == "lift":
        lift(int(sys.argv[2]), Path(sys.argv[3]))
    else:
        raise SystemExit("expected pack or lift")
