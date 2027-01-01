"""Two exact structure screens. These do not produce certificate files."""

from fractions import Fraction
from itertools import combinations
from pathlib import Path
from math import ceil


def signed_lines():
    g = sum(1 << k for k in (0, 1, 5, 6, 7, 9, 11))
    words = []
    for j in range(4096):
        v = 0
        for k in range(12):
            if j >> k & 1:
                v ^= g << k
        if v.bit_count() == 7:
            words.append(([23 * ((v >> k) & 1) - 7 for k in range(23)], 1))
    for k in range(23):
        words.append(([46 * (k == i) - 2 for i in range(23)], -3))

    def dot(u, v):
        return sum(x * y for x, y in zip(u[0], v[0])) + 69 * u[1] * v[1]

    if len(words) != 276 or any(sum(v[0]) or dot(v, v) != 2645 for v in words):
        raise ValueError("wrong line data")
    if any(abs(dot(v, w)) != 529 for v, w in combinations(words, 2)):
        raise ValueError("wrong angles")
    return 2 * len(words), Fraction(529, 2645)


def multiply(a, b):
    product = 0
    for j in range(5):
        if b >> j & 1:
            product ^= a
        a <<= 1
        if a & 32:
            a ^= 0b100101
    return product


def quadratic():
    cube = [multiply(x, multiply(x, x)) for x in range(1, 32)]
    words = {
        sum(
            ((((a & x) ^ (b & h)).bit_count()) & 1) << (x - 1)
            for x, h in enumerate(cube, 1)
        )
        for a in range(32)
        for b in range(32)
    }
    if len(words) != 1024 or 0 not in words:
        raise ValueError("wrong code size")
    weight = min(x.bit_count() for x in words if x)
    return len(words), Fraction(31 - 2 * weight, 31)


def screen():
    table = {}
    for line in (
        (Path(__file__).parents[1] / "prior_art/cohn.txt").read_text().splitlines()
    ):
        d, n, t, *_ = line.split(",")
        if 25 <= int(d) <= 32:
            table[int(d), int(n)] = Fraction(t)

    def compare(d, n, t):
        p = min(k for dd, k in table if dd == d and k >= n)
        before = 10**12 * table[d, p]
        delta = before - ceil(10**12 * t)
        print(d, n, t, p, delta)
        if delta > 0:
            raise ValueError("promising control requires attention")

    print("d N max_cos source_N tick_drop")
    size, t = signed_lines()
    for d in range(25, 33):
        compare(d, size + 2 * (d - 23), t)
    size, t = quadratic()
    for d in (31, 32):
        compare(d, size, t)


if __name__ == "__main__":
    screen()
