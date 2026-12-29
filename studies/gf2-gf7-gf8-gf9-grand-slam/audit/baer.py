"""Check Baer incidences and deficit identities on an explicit GF9 arc."""

from itertools import product


def check(ok):
    if not ok:
        raise ArithmeticError


def add(a, b):
    return (a % 3 + b % 3) % 3 + 3 * ((a // 3 + b // 3) % 3)


def prod9(a, b):
    return (a % 3 * (b % 3) - a // 3 * (b // 3)) % 3 + 3 * (
        (a % 3 * (b // 3) + b % 3 * (a // 3)) % 3
    )


def cross(L, v):
    a, b, c = L
    x, y, z = v
    return add(add(prod9(a, x), prod9(b, y)), prod9(c, z)) == 0


F = range(9)
inf = {(0, 1, 0)} | {(1, t, 0) for t in F}
pg = inf | {(x, y, 1) for x, y in product(F, repeat=2)}
lines = [{v for v in pg if cross(L, v)} for L in pg]
B0 = {(0, 1, 0)} | {(1, t, 0) for t in range(3)}
S = {(0, 1, 0), (1, 0, 0), (1, 1, 0), (0, 0, 1), (0, 1, 1)}
for v in sorted(pg - inf - S):
    if all(len((S | {v}) & L) <= 3 for L in lines):
        S.add(v)
for x in pg:
    check(sum(3 - len(S & L) for L in lines if x in L) == 30 - len(S) - 9 * int(x in S))
for u in (1, 3, 4, 5):
    for x, y in product(F, repeat=2):
        B = B0 | {
            (add(x, prod9(a, u)), add(y, prod9(b, u)), 1)
            for a, b in product(range(3), repeat=2)
        }
        ext = [L for L in lines if len(L & B) == 4]
        check(len(B) == len(ext) == 13)
        check(all(sum(v in L for L in ext) == 1 + 3 * int(v in B) for v in pg))
        check(sum(len(S & L) for L in ext) == len(S) + 3 * len(S & B) <= 39)
for n in (0, 1, 2, 3):
    check((3 - n) % 3 == (3 - n if n else 0))
print("PASS GF9 Baer incidences", len(S), 324)
