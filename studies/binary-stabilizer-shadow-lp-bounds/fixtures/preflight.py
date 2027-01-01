"""Build explicit stabilizer tests from elementary generators and enumerate both cosets."""

import json
from math import comb
from pathlib import Path


def check(ok, message):
    if not ok:
        raise ValueError(message)


def wt(v):
    return len(v) - v.count("I")


def packed(v):
    return sum(("IXZY".index(a) & 1) << i | ("IXZY".index(a) >> 1) << (i + len(v))
               for i, a in enumerate(v))


def unpacked(a, n):
    return "".join("IXZY"[(a >> i & 1) + 2 * (a >> (i + n) & 1)] for i in range(n))


def solve(rows, n):
    # Reduce the symplectic equations <u,g> = wt(g) modulo two.
    m = (1 << n) - 1
    pivots = {}
    for g in rows:
        a = packed(g)
        eq = (a >> n) | ((a & m) << n)
        check(all((eq & packed(h)).bit_count() % 2 == 0 for h in rows), "commutation")
        b = wt(g) % 2
        while eq:
            j = eq.bit_length() - 1
            if j not in pivots:
                pivots[j] = (eq, b)
                break
            v, c = pivots[j]
            eq ^= v
            b ^= c
        check(eq, "rank")

    def lift(v, affine):
        for j, (eq, b) in sorted(pivots.items()):
            v |= (((v & eq).bit_count() + affine * b) % 2) << j
        return v

    return [lift(1 << i, 0) for i in range(2 * n) if i not in pivots], lift(0, 1)


def span(basis):
    a = 0
    yield a
    for i in range(1, 1 << len(basis)):
        a ^= basis[(i & -i).bit_length() - 1]
        yield a


def build(name, n, k, d, pure, rows):
    check(len(rows) == n - k and all(len(g) == n for g in rows), "lengths")
    basis, s = solve(rows, n)
    M = 1 << (n - k)
    m = (1 << n) - 1

    def weight(a):
        return ((a | (a >> n)) & m).bit_count()

    C = set(span(list(map(packed, rows))))
    A, B, S = ([0] * (n + 1) for _ in range(3))
    for a in C:
        A[weight(a)] += 1
        check(((a >> n & s).bit_count() + (a & (s >> n)).bit_count()) % 2 == weight(a) % 2,
              "parity character")
    best = n + 1
    for a in span(basis):
        j = weight(a)
        B[j] += 1
        S[weight(a ^ s)] += 1
        if j < best and a not in C:
            best, witness = j, a
    check(best == d and (sum(A[1:d]) == 0) == pure, "distance or purity")
    check(len(C) == M and sum(B) == sum(S) == 1 << (n + k), "mass")
    even = not any(A[1::2])
    check(sum(A[::2]) == (M if even else M // 2), "even count")
    check((S == B) == even, "even branch")
    check(sum((-1) ** (n + j) * z for j, z in enumerate(S)) == 1 << n, "signed mass")
    for j in range(n + 1):
        row = [sum((-1) ** t * 3 ** (j-t) * comb(i, t) * comb(n-i, j-t)
                   for t in range(j+1)) for i in range(n+1)]
        check(sum(a * r for a, r in zip(A, row)) == B[j] * M, "MacWilliams")
        check(sum((-1) ** i * a * row[i] for i, a in enumerate(A)) == S[j] * M,
              "shadow")
    print(name, "even" if even else "mixed", f"A={A} B={B} S={S}")
    return dict(name=name, n=n, k=k, d=d, pure=pure, rows=rows, logical=unpacked(witness, n))


def css(xs):
    return xs + [r.replace("X", "Z") for r in xs]


def cases():
    five = ["XZZXI", "IXZZX", "XIXZZ", "ZXIXZ"]
    seven = css(["XXXXIII", "XXIIXXI", "XIXIXIX"])
    shor = ["I" * i + "ZZ" + "I" * (7-i) for i in (0, 1, 3, 4, 6, 7)]
    shor += ["XXXXXXIII", "IIIXXXXXX"]
    # Pairs (a, x a) indexed by F_8, with x^3 = x+1.
    eight = ["X" * 8, "Z" * 8]
    for i in range(3):
        eight.append("".join("IXZY"[(a >> i & 1) + 2 * (((2*a) ^ (11 if a >= 4 else 0)) >> i & 1)]
                             for a in range(8)))
    yield build("Five", 5, 1, 3, True, five)
    yield build("Steane", 7, 1, 3, True, seven)
    yield build("Shor", 9, 1, 3, False, shor)
    yield build("Eight", 8, 3, 3, True, eight)

    # Attach a |+> qubit to Steane and control X on site 1 and Z on site 2.
    mixed = [g + ("Z" if (g[0] in "YZ") != (g[1] in "XY") else "I") for g in seven]
    mixed += ["XZIIIIIX"]
    yield build("Controlled Steane", 8, 1, 3, True, mixed)
    yield build("Five with ancilla", 6, 1, 3, False, [g+"I" for g in five]+["IIIIIZ"])

    # Concatenate with the two-qubit repetition code on one or on all sites.
    for t, d in ((1, 3), (5, 4)):
        enc = dict(I="II", X="XX", Z="ZI")
        reps = ["I" * i + "ZZ" + "I" * (3+t-i) for i in range(0, 2*t, 2)]
        reps += ["".join(enc[a] for a in g[:t]) + g[t:] for g in five]
        yield build(f"Five with {t} repetition blocks", 5+t, 1, d, False, reps)

    # Punctured Reed-Muller. X checks are the four linear monomials,
    # Z checks are the degree-one and degree-two squarefree monomials.
    rm = ["".join("IX"[(a >> i) & 1] for a in range(1, 16)) for i in range(4)]
    rm = css(rm) + ["".join("IZ"[(a >> i) & (a >> j) & 1] for a in range(1, 16))
                    for i in range(4) for j in range(i)]
    yield build("Reed-Muller", 15, 1, 3, True, rm)

    # Take two cyclic seeds, four shifts and their GF(4) scalar multiples.
    # A transvection on sites 1,2,4 lowers the distance to five. We verify
    # the output directly, without using the input distance as a premise.
    seeds = ["IYZXYXXXZZXXXYXZY", "IXXZXZYYXXYYZXZXX"]
    cyc = [g[t:] + g[:t] for g in seeds for t in range(4)]
    cyc += [g.translate(str.maketrans("XZY", "ZYX")) for g in cyc]
    target = packed("YYIZ" + "I" * 13)
    transformed = []
    for g in cyc:
        x = packed(g)
        if ((x >> 17 & target).bit_count() + (x & (target >> 17)).bit_count()) % 2:
            x ^= target
        transformed.append(unpacked(x, 17))
    yield build("Transformed cyclic", 17, 1, 5, True, transformed)


if __name__ == "__main__":
    data = list(cases())
    Path(__file__).with_name("codes.json").write_text(json.dumps(data, indent=2) + "\n")
