"""Try dyadic exchange at the (d,c) rows of a CSV. Independent verification still required."""
import argparse
import csv
import json
import sys
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as Q
from math import comb, lcm
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from kissing import exchange


def ordinary(d, n):
    """Coefficients of the normalized basis, including zero entries."""
    basis = [[Q(1)], [Q(0), Q(1)]]
    for k in range(1, n):
        basis.append([((2*k+d-2)*a - k*b) / (k+d-2)
                      for a, b in zip([0]+basis[-1], basis[-2]+[Q(0), Q(0)])])
    return basis


def screen_sign(basis, a, c):
    """Bernstein test on [-1,c] before export. Clear all denominators."""
    n = len(a)-1
    coeff = [sum(a[i]*basis[i][j] for i in range(j, n+1)) for j in range(n+1)]
    shifted = [sum(coeff[i]*comb(i, j)*(-1)**(i-j) for i in range(j, n+1))
               * (1+c)**j / comb(n, j) for j in range(n+1)]
    scale = lcm(*(v.denominator for v in shifted))
    q = [int(scale*v) for v in shifted]
    initial = [sum(comb(i, j)*q[j] for j in range(i+1)) for i in range(n+1)]
    stack = [(initial, 0)]
    while stack:
        row, depth = stack.pop()
        if max(row) <= 0:
            continue
        if depth >= 76 or row[0] > 0 or row[-1] > 0:
            return False
        left, right = [], []
        while row:
            left.append(row[0] << (len(row)-1))
            right.append(row[-1] << (len(row)-1))
            row = [x+y for x, y in zip(row, row[1:])]
        stack.extend([(left, depth+1), (right[::-1], depth+1)])
    return True


def screen_atoms(d, c, basis, a, atoms):
    upper = Q(sum(a), a[0])
    lower = 1 + sum(w for t, w in atoms)
    if not (int(upper) <= lower <= upper and upper-lower < Q(1, 10**18)):
        return False
    if any(t < -1 or t > c or w <= 0 for t, w in atoms):
        return False
    # Common-denominator power moments for direct integration of the basis.
    tx = lcm(*(t.denominator for t, _ in atoms))
    wx = lcm(*(w.denominator for _, w in atoms))
    pts = [(int(tx*t), int(wx*w)) for t, w in atoms]
    moments = [Q(sum(w*t**j for t, w in pts), wx*tx**j) for j in range(33)]
    if any(sum(b*m for b, m in zip(row, moments)) < -1 for row in basis[1:32]):
        return False
    # Expand E[(t^2+(1-t^2)Z^2)^16] in these same moments.
    z, tail = Q(1), Q(0)
    for j in range(17):
        tail += z*comb(16, j)*sum((-1)**i*comb(j, i)*moments[32-2*j+2*i]
                                  for i in range(j+1))
        z *= Q(2*j+1, 2*j+d-1)
    return tail <= 1


def solve(args):
    d, c, degree = args
    if not degree:
        degree = 12 if c <= Q(1, 5) else 18 if c <= Q(2, 5) else 26
    try:
        a, atoms = exchange(d, degree, c)
    except (ArithmeticError, ValueError):
        return None
    basis = ordinary(d, max(31, len(a)-1))
    if not screen_sign(basis, a, c):
        return None
    item = dict(d=d, c=str(c), gegenbauer=a, bound=sum(a)//a[0])
    if screen_atoms(d, c, basis, a, atoms):
        item['atoms'] = [[str(t), str(w)] for t, w in atoms]
    return item


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--workers", type=int, default=1)
    parser.add_argument("--degree", type=int, default=0,
                        help="trial degree (0 selects 12, 18 or 26 by cutoff)")
    args = parser.parse_args()
    if args.workers < 1 or args.degree < 0:
        parser.error("invalid worker count or degree")
    with args.input.open(encoding="utf-8", newline="") as source:
        tasks = list(dict.fromkeys((int(r["d"]), Q(r["c"]), args.degree)
                                   for r in csv.DictReader(source)))
    if any(d < 3 or not 0 <= c < 1 for d, c, _ in tasks):
        parser.error("expected d>=3 and 0<=c<1")
    rows = []
    with ProcessPoolExecutor(args.workers) as pool:
        for (d, c, _), item in zip(tasks, pool.map(solve, tasks)):
            if item is None:
                print("skip", d, c, file=sys.stderr, flush=True)
                continue
            print(d, c, len(item["gegenbauer"])-1, item["bound"],
                  len(item.get("atoms", [])), flush=True)
            rows.append(item)
    args.output.write_text(json.dumps(rows, indent=2)+"\n", encoding="ascii")
    print(f"Accepted {len(rows)}/{len(tasks)}. Measures {sum('atoms' in i for i in rows)}.")


if __name__ == "__main__":
    main()
