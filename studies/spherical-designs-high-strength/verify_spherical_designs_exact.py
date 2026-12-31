#!/usr/bin/env python3
"""Offline proof of equal-weight designs on the two-sphere. No search imports."""

import argparse
import csv
from fractions import Fraction as Q
from hashlib import sha256
import json
from math import comb, factorial, isqrt
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
DATA = ROOT / "results"
COORD_BITS = 128
VALUE_BITS = 128
J_BITS = 40
D = 1 << COORD_BITS
V = 1 << VALUE_BITS


def check(ok, msg):
    if not ok:
        raise ValueError(msg)


def times(f, g):
    h = [0] * (len(f) + len(g) - 1)
    for i, x in enumerate(f):
        if x:
            for j, y in enumerate(g):
                if y:
                    h[i + j] += x * y
    return h


def vertex_power(l, h):
    # Restrict the sum over vertex lines to the complex null cone.
    if h == 2 and l == 3:
        # 4i xyz on the null cone
        return [0, -1, 0, 0, 0, 1, 0]
    if h in (2, 4):
        p = [0] * (2 * l + 1)
        p[l] = 2**l
        for j in range(l + 1):
            p[2 * j] += comb(l, j) * ((-1) ** j + (-1) ** (l // 2))
    else:
        p = [0] * (2 * l + 1)
        p[l] = 5 ** (l // 2)
        for i in range(l + 1):
            for j in range(l - i + 1):
                if (i - j) % 5 == 0:
                    p[l + i - j] += 5 * comb(l, i) * comb(l - i, j) * (-1) ** j
    return p


def bracket(p, q):
    # Jacobian in the two spinor variables. Index is degree in the first variable.
    r = [0] * (len(p) + len(q) - 3)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            coeff = x * y * (i * (len(q) - 1) - j * (len(p) - 1))
            if coeff:
                r[i + j - 1] += coeff
    return r


def invariant_dimension(l, h):
    # Trace average on harmonics. The order-five classes are summed together.
    half = (-1) ** l
    third = [1, 0, -1][l % 3]
    if h == 2:
        count = 2 * l + 1 + 3 * half + 8 * third
        order = 12
    elif h == 4:
        count = 2 * l + 1 + 9 * half + 8 * third + 6 * [1, 1, -1, -1][l % 4]
        order = 24
    else:
        count = 2 * l + 1 + 15 * half + 20 * third + 12 * [2, 1, 0, -1, -2][l % 5]
        order = 60
    check(count % order == 0, "character sum")
    return count // order


def invariants(t, h):
    a, b = {2: (3, 4), 4: (4, 6), 5: (6, 10)}[h]
    p, q = vertex_power(a, h), vertex_power(b, h)
    z = bracket(p, q)
    layers = [[] for _ in range(t + 1)]
    for start in ([1], z):
        x = start
        while len(x) <= 2 * t + 1:
            y = x
            while len(y) <= 2 * t + 1:
                l = len(y) // 2
                check(
                    all(y[l - m] == (-1) ** (l + m) * y[l + m] for m in range(l + 1)),
                    "real structure",
                )
                check(
                    all((i - l) % h == 0 or v == 0 for i, v in enumerate(y)),
                    "axial character",
                )
                layers[l].append(
                    [
                        (m, l % 2, (2 if m else 1) * y[l + m])
                        for m in range(0, l + 1, h)
                        if y[l + m]
                    ]
                )
                y = times(y, q)
            x = times(x, p)
    for l, forms in enumerate(layers):
        check(len(forms) == invariant_dimension(l, h), "invariant multiplicity")
        if l:
            for f in forms:
                yield l, f


def equations(t, h, axial):
    if axial == "D":
        for l in range(1, t + 1):
            for m in range(0, l + 1, h):
                if m or l % 2 == 0:
                    yield l, [(m, l % 2, 1)]
        return
    if not axial:
        yield from invariants(t, h)
        return
    for l in range(2, t + 1, 2):
        for m in range(0, l + 1, h):
            for component in range(1 + (m > 0)):
                yield l, [(m, component, 1)]


def prepare(t, h, axial):
    # Divide each row by a bound on its sup norm using the addition theorem.
    adj = [[[] for _ in range(t + 1)] for _ in range(t + 1)]
    fac = [factorial(i) for i in range(2 * t + 1)]
    norm = []
    for k, (l, row) in enumerate(equations(t, h, axial)):
        den = 0
        for m, part, c in row:
            den += abs(c) * (1 + isqrt(fac[l - m] * fac[l + m] - 1) // fac[l])
            adj[m][l].append((k, part, c))
        check(den > 0, "zero form")
        norm.append(den)
    return norm, adj


def separate(xy, rbits, h, axial):
    # All possible heights are projections onto the orbit of the north pole.
    grid = D
    delta = (3 * grid >> rbits) + 100
    root = isqrt(5 * grid * grid)
    axes = []
    if h == 5 and not axial:
        for j, sign in ((0, 0), (1, 1), (2, 1), (2, -1), (1, -1)):
            c = [grid, (root - grid) // 4, (-grid - root) // 4][j]
            s = sign * isqrt(grid * grid - c * c)
            axes.append((2 * c, 2 * s, grid))
    zs = []
    for a, b in xy:
        length = a * a + b * b
        check(D * D >> 30 <= length <= 2 * D * D, "chart range")
        denom = D * D + length
        x, y, z = (
            2 * a * D * grid // denom,
            2 * b * D * grid // denom,
            (D * D - length) * grid // denom,
        )
        zs.append(abs(z))
        if not axial:
            if h in (2, 4):
                zs.extend((abs(x), abs(y)))
            else:
                zs.extend(abs((u * x + v * y + w * z) // root) for u, v, w in axes)
    zs.sort()
    check(
        zs[0] > delta
        and zs[-1] + delta < grid
        and all(y - x > 2 * delta for x, y in zip(zs, zs[1:])),
        "height overlap",
    )
    return 2 * h * len(zs)


def sample(a, b, t, h, adj, nrows):
    # Integer fixed point evaluation. See the error analysis in S2.md.
    prec = 2 * t + 210
    W = 1 << prec
    sh = 2 * prec - VALUE_BITS
    length = a * a + b * b
    den = D * D + length
    X, Y, Z = 2 * a * D * W // den, 2 * b * D * W // den, (D * D - length) * W // den
    sums = [0] * nrows
    da, db = [0] * nrows, [0] * nrows
    u, v = W, 0
    for m in range(t + 1):
        if m % h == 0:
            prev = 0
            q = comb(2 * m, m) << (prec - m)
            for l in range(m, t + 1):
                zq = (Z * q) >> prec
                beta = ((l * l - m * m) * prev // l) if l else 0
                target = adj[m][l]
                if target:
                    radial = l * zq - beta
                    real, imag = (q * u) >> sh, (q * v) >> sh
                    dr, di = (radial * u) >> sh, (radial * v) >> sh
                    for k, part, c in target:
                        val, rad, ang = (
                            (imag, di, m * real) if part else (real, dr, -m * imag)
                        )
                        sums[k] += c * val
                        da[k] += c * (a * rad - b * ang)
                        db[k] += c * (b * rad + a * ang)
                prev, q = q, ((2 * l + 1) * zq - beta) // (l + 1)
        u, v = (X * u - Y * v) >> prec, (X * v + Y * u) >> prec
    return sums, da, db, length


def system(t, h, axial, xy, fixed):
    norm, adj = prepare(t, h, axial)
    n = len(norm)
    check(n == 2 * len(xy) - int(fixed >= 0), "nonsquare system")
    j = [[] for _ in norm]
    total = [0] * n
    for i, (a, b) in enumerate(xy):
        f, da, db, len2 = sample(a, b, t, h, adj, n)
        for k, d in enumerate(norm):
            total[k] += f[k]
            div = len2 * d
            if fixed != 2 * i:
                j[k].append((da[k] << J_BITS) // div)
            if fixed != 2 * i + 1:
                j[k].append((db[k] << J_BITS) // div)
    # D=V. Coordinate divisions in the Jacobian thus have no extra scale.
    error = max(Q(abs(x), d * V) for x, d in zip(total, norm)) + Q(len(xy), 1 << 98)
    return j, error


def pack(values, width):
    return int.from_bytes(
        b"".join(x.to_bytes(width, "little") for x in values), "little"
    )


def unpack(value, width, n, offset):
    raw = value.to_bytes(n * width, "little")
    return [
        int.from_bytes(raw[i : i + width], "little") - offset
        for i in range(0, len(raw), width)
    ]


def propose(j, bits):
    # Approximate only. Even carry or masking errors here are harmless.
    n = len(j)
    width = 14
    stride = 8 * width
    offset = 1 << 59
    scale = 1 << bits
    low = 2 * offset - 1
    each = ((1 << (stride * 2 * n)) - 1) // ((1 << stride) - 1)
    data = [
        pack((v + offset for v in row), width)
        + (offset * (each >> (stride * n)) << (stride * n))
        + (scale << (stride * (n + i)))
        for i, row in enumerate(j)
    ]
    for k in range(n):
        ix = max(range(k, n), key=lambda i: abs((data[i] & low) - offset))
        data[k], data[ix] = data[ix], data[k]
        p = (data[k] & low) - offset
        check(p != 0, "zero pivot")
        each >>= stride
        mask = each * low
        bias = each * offset
        pivot = unpack(data[k] >> stride, width, 2 * n - k - 1, offset)
        norm = pack(((offset + ((x << bits) // p)) & low for x in pivot), width)
        row = norm - bias
        for i, a in enumerate(data):
            f = (a & low) - offset
            data[i] = ((a >> stride) - ((f * row) >> bits)) & mask
        data[k] = norm
    return [unpack(row, width, n, offset) for row in data]


def audit(j, a, bits):
    n = len(j)
    scale = 1 << bits
    mg = max(sum(map(abs, r)) for r in a)
    maxj = max(max(map(abs, r)) for r in j)
    width = ((maxj * mg + scale**2).bit_length() + 8) // 8
    step = 8 * width
    b = 1 << (step - 1)
    repeat = ((1 << (step * n)) - 1) // ((1 << step) - 1)
    cols = [pack((v + b for v in r), width) - b * repeat for r in j]
    worst = 0
    for i, row in enumerate(a):
        value = (
            b * repeat + sum(map(int.__mul__, row, cols)) - ((scale**2) << (i * step))
        )
        worst = max(worst, sum(map(abs, unpack(value, width, n, b))))
    return Q(mg, scale), Q(worst, scale**2)


def verify(box):
    g, t, n, xy, fixed, rb = (
        box[k] for k in ("group", "t", "n", "ab", "fixed", "radius_bits")
    )
    check(
        set(box) == {"group", "t", "n", "ab", "fixed", "radius_bits", "bits"}, "fields"
    )
    check(
        all(type(x) is int for x in (t, n, fixed, rb, box["bits"]))
        and 1 <= t <= 200
        and 1 <= rb <= COORD_BITS
        and box["bits"] == COORD_BITS,
        "scales",
    )
    check(
        xy and all(len(p) == 2 and all(type(x) is int for x in p) for p in xy), "chart"
    )
    h = {"T": 2, "D5": 5, "I": 5, "O": 4, "C3i": 3, "C5i": 5, "C7i": 7}.get(g)
    check(h is not None, "unknown group")
    axial = "D" if g == "D5" else g.startswith("C")
    check(
        (0 <= fixed < 2 * len(xy)) if g.startswith("C") else fixed == -1, "fixed slice"
    )
    check(separate(xy, rb, h, axial) == n, "orbit size")
    j, e = system(t, h, axial, xy, fixed)
    q, eta = inclusion(j, e, t, len(xy), rb)

    def up(x):
        return -((-x.numerator * 10**12) // x.denominator)

    return [t, n, g, len(xy), len(j), up(q), up(eta), up(q + eta)]


def inclusion(j, e, t, ngen, rb):
    check(all(len(row) == len(j) > 0 for row in j), "matrix shape")
    norm, defect = audit(j, propose(j, J_BITS), J_BITS)
    r = Q(1, 1 << rb)
    H = 48 * ngen * (t + 1) ** 3
    q = defect + norm * (Q(2 * len(j), 1 << J_BITS) + r * H)
    eta = norm * e / r
    check(q < 1 and q + eta < 1, "contraction test")
    return q, eta


TABLE_SHA = "2b75c0f5bb70ec38cf67026bd750f7663b09368d825ab09b87511006cedf7623"
INPUT_SHA = "f9cfd4ff15cf7449678581771164050da8e47642a180ba87429ba8c5ab0c0770"


def integrity(raw, expected):
    check(sha256(raw).hexdigest() == expected, "input digest")
    return raw


def no_real(token):
    raise ValueError("noninteger JSON number")


def inputs():
    lines = (
        integrity((DATA / "s2_inputs.sha256").read_bytes(), INPUT_SHA)
        .decode()
        .splitlines()
    )
    files = {line.split()[1]: line.split()[0] for line in lines}
    check(set(files) == {p.name for p in DATA.glob("s2_*.json")}, "file set")
    return files


def read(name, digest):
    box = json.loads(
        integrity((DATA / name).read_bytes(), digest),
        parse_float=no_real,
        parse_constant=no_real,
    )
    check(name == f"s2_{box['t']:03d}.json", "strength")
    return box


def table():
    data = integrity((ROOT / "sources/s2_tables.csv").read_bytes(), TABLE_SHA)
    records = list(csv.reader(data.decode().splitlines()))[1:]
    check([int(row[0]) for row in records] == list(range(1, 181)), "table coverage")
    best = {}
    for t, ss, sf, g, ref, tri in reversed(records):
        k = int(t)
        best[k] = min([int(x) for x in (ss, sf, g) if x] + [best.get(k + 1, 10**9)])
        check(best[k] == int(ref) and int(tri) == k * (k + 1) // 2, "table minimum")
    return best


def mutations(files):
    count = 0

    def reject(fn, *args):
        nonlocal count
        try:
            fn(*args)
        except ValueError:
            count += 1
            return
        raise RuntimeError("accepted mutation")

    for name, digest in files.items():
        b = read(name, digest)
        reject(verify, dict(b, n=b["n"] - 1))
        reject(verify, dict(b, group="O" if b["group"] == "I" else "I"))
        reject(verify, dict(b, radius_bits=1))
        reject(verify, dict(b, ab=b["ab"][1:2] + b["ab"][1:]))
        z = b["ab"][0][0]
        raw = (DATA / name).read_bytes()
        reject(integrity, raw.replace(str(z).encode(), str(z + 1).encode(), 1), digest)
    b = read("s2_054.json", files["s2_054.json"])
    a, c = b["ab"][0]
    reject(verify, dict(b, ab=[[a + (D >> 30), c]] + b["ab"][1:]))
    reject(verify, dict(b, radius_bits=127))
    reject(verify, dict(b, radius_bits=30))
    reject(verify, dict(b, t=60))
    j, e = system(54, 5, False, b["ab"], -1)
    reject(inclusion, j, e + Q(1, 10**12), 54, 25, 67)
    j[0] = j[1][:]
    reject(inclusion, j, e, 54, 25, 67)
    return count


def task(name):
    cmd = [sys.executable, "-I", "-B"]
    if sys.flags.optimize:
        cmd.append("-O")
    if "error" in sys.warnoptions:
        cmd += ["-W", "error"]
    out = subprocess.check_output(cmd + [str(Path(__file__).resolve()), "--box", name])
    return json.loads(out, parse_float=no_real)


def screen():
    # Necessary conditions for full free orbits and a full-row-rank moment map.
    # Sweep through order t. Larger axial orders are ruled out by height rank.
    tested = 0
    for t in range(49, 181):
        goal = t * (t + 1) // 2

        def require_size(order, equations, gauge=0, levels=1):
            nonlocal tested
            floor = order * max(levels, (equations + gauge + 1) // 2)
            check(floor >= goal, "sub-triangular regular family")
            tested += 1

        for h, order in ((2, 12), (4, 24), (5, 60)):
            a = [invariant_dimension(l, h) for l in range(1, t + 1)]
            require_size(order, sum(a))
            require_size(2 * order, sum(a[1::2]))
        heights = t // 4 + 1
        check(2 * (t + 1) * heights >= goal, "large axial order")
        for m in range(1, t + 1):
            allm = even = dh = dd = 0
            for l in range(1, t + 1):
                k = l // m
                allm += k
                if l % 2 == 0:
                    even += k
                for s in (0, 1):
                    allowed = (k + (l % 2)) // 2 if (m + s) % 2 else (0 if l % 2 else k)
                    if s:
                        dd += allowed
                    else:
                        dh += allowed
            gauge = 3 if m == 1 else 1
            require_size(m, t + 2 * allm, gauge, heights)
            require_size(2 * m, t // 2 + 2 * even, gauge, heights)
            if m > 1:
                require_size(2 * m, t // 2 + allm, 0, heights)
                require_size(4 * m, t // 2 + dh, 0, heights)
                require_size(4 * m, t // 2 + dd, 0, heights)
    return tested


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--box")
    parser.add_argument("--jobs", type=int, default=6)
    parser.add_argument("--mutations", action="store_true")
    args = parser.parse_args()
    files = inputs()
    if args.box:
        print(json.dumps(verify(read(args.box, files[args.box]))))
        return
    from concurrent.futures import ThreadPoolExecutor

    best = table()
    check(args.jobs > 0, "worker count")
    names = sorted(
        files, key=lambda name: len(read(name, files[name])["ab"]), reverse=True
    )
    with ThreadPoolExecutor(args.jobs) as pool:
        rows = sorted(pool.map(task, names))
    print("S2 t n group orbits dim q12 eta_over_radius12 sum12 comparator")
    for row in rows:
        t, n = row[:2]
        check(n < best[t] and row[-1] < 10**12, "no strict result")
        print("S2", *row, best[t])
    print(
        "S2 verified N1=" + str(len(rows)),
        "below_triangular=" + str(sum(2 * r[1] < r[0] * (r[0] + 1) for r in rows)),
    )
    print("S2 OBSTRUCTION regular full-orbit screen t=49..180 cases=" + str(screen()))
    if args.mutations:
        print("S2 mutations rejected=" + str(mutations(files)))


if __name__ == "__main__":
    main()
