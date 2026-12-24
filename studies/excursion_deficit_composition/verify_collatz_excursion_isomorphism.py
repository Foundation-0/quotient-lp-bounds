"""Exact checks: the 3x+1 map as an instance of the L-step excursion program.

Python standard library only. Integers and Fractions only, no floats, no bare asserts.
Run in three modes; the output must be byte-identical:
    python3 -I -B FILE ; python3 -I -O -B FILE ; python3 -I -B -W error FILE

Weights live in the exact ordered group {x*log 3 + y*log 2 : x, y integers}, stored as (x, y).
The sign of (x, y) is the sign of 3^x * 2^y - 1, decided by integer comparison.
Shortcut map T(n) = (3n+1)/2 (n odd), n/2 (n even).
  odd step  : weight -log(3/2) = (-1, 1)   (negative edge: the size bound fails)
  even step : weight  log 2    = ( 0, 1)
A run of negative edges is a run of odd steps, that is a block of trailing 1s of the iterate.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
import hashlib
import sys

LINES = []


class CheckFailed(Exception):
    pass


def need(ok, label):
    if not ok:
        raise CheckFailed(label)


def say(text):
    LINES.append(text)


def must_reject(label, thunk):
    """A planted false claim: the checker has to refuse it."""
    try:
        thunk()
    except CheckFailed:
        return
    raise CheckFailed("planted false claim accepted: " + label)


def T(n):
    return (3 * n + 1) // 2 if n % 2 else n // 2


def TQ(x):
    """T on rationals with odd denominator; parity is the parity of the numerator."""
    need(x.denominator % 2 == 1, "odd denominator")
    return (3 * x + 1) / 2 if x.numerator % 2 else x / 2


def t_ones(n):
    """Number of trailing 1 bits."""
    c = 0
    while n & 1:
        c, n = c + 1, n >> 1
    return c


# --- exact ordered group ------------------------------------------------------------------------
ZERO, ODD, EVEN = (0, 0), (-1, 1), (0, 1)


def add(u, v):
    return u[0] + v[0], u[1] + v[1]


@lru_cache(maxsize=None)
def sign(w):
    x, y = w
    num = 3 ** max(x, 0) * 2 ** max(y, 0)
    den = 3 ** max(-x, 0) * 2 ** max(-y, 0)
    return (num > den) - (num < den)


def less(u, v):
    return sign((u[0] - v[0], u[1] - v[1])) < 0


def total(word, odd=ODD):
    a = sum(word)
    return a * odd[0], a * odd[1] + (len(word) - a)


# --- quotient graph mod 2^k ----------------------------------------------------------------------
def quotient_edges(k, step=T, odd=ODD):
    """Edges (class, class', weight) left by positive integers; two lifts per class suffice."""
    M = 2 ** k
    E = set()
    for s in range(M):
        for j in range(1, 9):
            n = s + j * M
            if k == 0 or n % 2 == s % 2:
                E.add((s, step(n) % M, odd if n % 2 else EVEN))
    return sorted(E)


def lifted(E, L):
    out = []
    for a, b, w in E:
        neg = sign(w) < 0
        for i in range(L + 1):
            j = i + 1 if neg else 0
            if j <= L:
                out.append(((a, i), (b, j), w))
    return out


def negative_cycle(edges):
    """Bellman-Ford over the exact group. Returns a negative closed walk or None (with potential)."""
    dist, pred = {}, {}
    for a, b, _ in edges:
        dist[a] = dist[b] = ZERO
    hit = None
    for _ in range(len(dist) + 1):
        hit = None
        for a, b, w in edges:
            c = add(dist[a], w)
            if less(c, dist[b]):
                dist[b], pred[b], hit = c, (a, w), b
        if hit is None:
            return None, dist
        # early exit: a cycle in the predecessor graph is a negative cycle
        seen, v = {}, hit
        while v in pred and v not in seen:
            seen[v] = True
            v = pred[v][0]
        if v in seen:
            walk, u = [], v
            while True:
                a, w = pred[u]
                walk.append((a, u, w))
                u = a
                if u == v:
                    break
            walk.reverse()
            return walk, None
    raise CheckFailed("Bellman-Ford did not settle")


def check_potential(edges, phi):
    for a, b, w in edges:
        need(not less(add(phi[a], w), phi[b]), "potential inequality fails")


def cyclic_run(word):
    """Longest run of 1s in word repeated forever; None if it is all 1s."""
    if all(word):
        return None
    best = cur = 0
    for b in word + word:
        cur = cur + 1 if b else 0
        best = max(best, cur)
    return best


def check_refuting(edges_set, walk, L, bound):
    need(walk, "empty cycle")
    need(all(e in edges_set for e in walk), "cycle uses a missing edge")
    n = len(walk)
    need(all(walk[i][1] == walk[(i + 1) % n][0] for i in range(n)), "cycle is not closed")
    w = ZERO
    for e in walk:
        w = add(w, e[2])
    need(sign(w) < 0, "cycle weight is not negative")
    run = cyclic_run([1 if sign(e[2]) < 0 else 0 for e in walk])
    need(run is not None and run <= L, "repetitions exceed the cap")
    need(n <= bound, "cycle longer than (L+1)*|V|")
    return n


def shadow_walk(k, x):
    """Closed walk mod 2^k of a rational periodic point x with odd denominator."""
    M = 2 ** k

    def cls(q):
        return q.numerator * pow(q.denominator, -1, M) % M if M > 1 else 0

    out, y = [], x
    while True:
        z = TQ(y)
        out.append((cls(y), cls(z), ODD if y.numerator % 2 else EVEN))
        y = z
        if y == x:
            return out


def periodic_point(word):
    """The unique rational x whose T-parities repeat `word`; x = rho/(2^l - 3^a)."""
    p, r = Q(1), Q(0)
    for b in word:
        p, r = (3 * p / 2, (3 * r + 1) / 2) if b else (p / 2, r / 2)
    return r / (1 - p)


# --- the checks -----------------------------------------------------------------------------------
def c1_shift_graph():
    """Walks mod 2^k are exactly parity words: the class graph is the k-bit shift graph."""
    for k in range(1, 10):
        M = 2 ** k
        code = {}
        for s in range(M):
            n, w = s + M, []
            for _ in range(k):
                w.append(n % 2)
                n = T(n)
            code[s] = tuple(w)
        need(len(set(code.values())) == M, "parity words separate classes")
        E = quotient_edges(k)
        need(len(E) == 2 * M, "two edges leave each class")
        need(all(code[a][1:] == code[b][:-1] for a, b, _ in E), "edges are shifts")
    say("C1 class graph mod 2^k = k-bit shift graph for k=1..9 (2^k classes, 2^(k+1) edges)")


def c2_threshold():
    """The L-step program is feasible exactly for L <= 1, on every quotient tested."""
    for k in range(0, 6):
        E = quotient_edges(k)
        loop = (2 ** k - 1, 2 ** k - 1, ODD)
        need(loop in E, "loop at -1")
        for L in range(0, 6):
            LE = lifted(E, L)
            walk, phi = negative_cycle(LE)
            bound = (L + 1) * 2 ** k
            if L <= 1:
                need(walk is None, "program should be feasible for L <= 1")
                check_potential(LE, phi)
                check_potential(LE, {(v, i): (ZERO if i == 0 else ODD)
                                     for v in range(2 ** k) for i in range(L + 1)})
            else:
                need(walk is not None, "program should be infeasible for L >= 2")
                down = [(a[0], b[0], w) for a, b, w in walk]
                check_refuting(set(E), down, L, bound)
                three = shadow_walk(k, Q(-5))
                need(check_refuting(set(E), three, L, bound) == 3, "cycle -5,-7,-10 has 3 edges")
            must_reject("loop at -1 refutes a finite cap",
                        lambda: check_refuting(set(E), [loop], L, bound))
    short = [w for n in (1, 2) for w in product((0, 1), repeat=n)
             if cyclic_run(list(w)) is not None and sign(total(w)) < 0]
    need(short == [], "no refuting cycle has fewer than 3 edges")
    say("C2 k=0..5, L=0..5: feasible iff L<=1; for L>=2 the 3-edge cycle -5,-7,-10 refutes, "
        "3 <= (L+1)*2^k always; loop at -1 refutes no finite L; 3 edges is minimal")


def c3_ones_runs():
    """2^m - 1 takes exactly m odd steps, T^i = 3^i 2^(m-i) - 1; it leaves the scope of any L < m."""
    for m in range(1, 200):
        n = 2 ** m - 1
        for i in range(m):
            need(n == 3 ** i * 2 ** (m - i) - 1 and n % 2 == 1, "closed form on the run")
            n = T(n)
        need(n == 3 ** m - 1 and n % 2 == 0, "the run stops after m steps")
    say("C3 orbit of 2^m-1: exactly m odd steps, T^i=3^i*2^(m-i)-1, m=1..199")


def c4_rational_cycles():
    """Refuting cyclic words <-> negative rational periodic points of T."""
    count, by_cap = 0, {}
    for n in range(1, 13):
        for w in product((0, 1), repeat=n):
            x = periodic_point(w)
            y = x
            for b in w:
                need(y.numerator % 2 == b, "parity word of the periodic point")
                y = TQ(y)
            need(y == x, "periodic")
            need((sign(total(w)) < 0) == (x < 0), "negative weight iff negative point")
            count += 1
            primitive = all(w != w[:d] * (n // d) for d in range(1, n) if n % d == 0)
            if x < 0 and primitive and w == max(w[i:] + w[:i] for i in range(n)):
                run = cyclic_run(list(w))
                if run is not None:
                    by_cap[(n, run <= 2)] = by_cap.get((n, run <= 2), 0) + 1
    need(periodic_point((1,)) == -1 and periodic_point((1, 1, 0)) == -5, "-1 and -5")
    w17 = (1, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0)
    need(periodic_point(w17) == -17 and cyclic_run(list(w17)) == 4, "-17 has cap 4")
    w28 = (1, 0, 1, 1, 1)
    need(periodic_point(w28) == Q(-103, 49) and cyclic_run(list(w28)) == 4, "L28 word")
    cap2 = [by_cap.get((n, True), 0) for n in range(1, 13)]
    need([i + 1 for i, c in enumerate(cap2) if c] == [3, 11], "cap 2: lengths 3 and 11 only, up to 12")
    points = set()
    for i in range(3, 60):  # (110)^i 10 : infinitely many refuting cycles already at cap 2
        w = [1, 1, 0] * i + [1, 0]
        need(cyclic_run(w) == 2 and sign(total(w)) < 0, "(110)^i 10 refutes at cap 2")
        x = periodic_point(w)
        need(x < 0, "negative periodic point")
        points.add(x)
    need(len(points) == 57, "different periodic points")
    need(sign(total([1, 1, 0] * 2 + [1, 0])) > 0, "(110)^2 10 does not refute")
    say("C4 %d words of length <=12: weight<0 iff periodic point <0; -1 (cap inf), -5 (cap 2), "
        "-17 (cap 4), L28 word 10111 = -103/49 (cap 4)" % count)
    say("C4 primitive refuting cycles with runs <=2, by length 1..12: %s; "
        "(110)^i 10 refutes for i=3..59, not for i=2" % cap2)


def c5_l27():
    """L27(i) at alpha = 1: gauge cancels because start and end lie in class -1; threshold sharp."""
    tested = 0
    for tau in range(0, 5):
        for win in range(1, 6):
            t0 = win + max(tau, 1)
            for t in range(t0, t0 + 3):
                for u in range(0, 6):
                    n = 2 ** t - 1 + 2 ** (t + 1) * u
                    need(t_ones(n) == t, "t(n)")
                    e = n
                    for _ in range(win):
                        need(e % 2 == 1 and T(e) % 2 == 1, "Syracuse block = one T step")
                        e = T(e)
                    need(e % 2 ** tau == n % 2 ** tau == 2 ** tau - 1, "gauge factors cancel")
                    need(Q(e, n) > Q(3, 2) ** win, "size ratio exceeds (3/2)^window")
                    tested += 1
            if tau >= 1:  # one bit less: the window can leave the class -1 mod 2^tau
                n = 2 ** (t0 - 1) - 1 + 2 ** t0
                e = n
                for _ in range(win):
                    e = T(e)
                need(e % 2 ** tau != 2 ** tau - 1, "threshold is sharp")
    say("C5 L27(i): window = walk around the loop at -1, gauge cancels, %d cases; "
        "threshold L+max(tau,1) sharp for tau>=1" % tested)


def c6_shadow_growth():
    """Runs <= 2 do not bound growth: T^(3i)(8^m*u-5) = 9^i 8^(m-i) u - 5."""
    for m in range(1, 60):
        for u in (1, 3):
            n = 8 ** m * u - 5
            run = 0
            for i in range(m):
                need(n == 9 ** i * 8 ** (m - i) * u - 5, "closed form")
                for want in (1, 1, 0):
                    need(n % 2 == want, "parity word (110)^m")
                    run = run + 1 if want else 0
                    need(run <= 2, "run cap 2")
                    n = T(n)
            need(n == 9 ** m * u - 5, "end point")
    say("C6 orbit of 8^m*u-5: m turns with runs <=2, size ratio -> (9/8)^m, m=1..59")


def rising_point(n, steps, W, size):
    """Last minimiser of size(x)*gauge over the orbit; if it is W steps before the end every
    window of length 1..W starting there raises the potential."""
    xs = [n]
    for _ in range(steps):
        xs.append(T(xs[-1]))
    vals = [size(x) for x in xs]
    low = min(vals)
    i = max(j for j, v in enumerate(vals) if v == low)
    need(i + W <= steps, "segment too short for this gauge and window bound")
    need(all(vals[i + j] > vals[i] for j in range(1, W + 1)), "all windows rise")
    return i


def c7_any_window():
    """Bounded gauge, any window rule with windows <= W (it may depend on n): refuted on shadows."""
    gauges = [("mod 8 table", lambda x: Q(1 + (5 * x) % 8, 3)),
              ("mod 32 table", lambda x: Q(1 + (x * x + 7 * x) % 32, 5)),
              ("run counter t, theta=5", lambda x: Q(1, 5 ** min(t_ones(x), 6))),
              ("adversarial bounded", lambda x: Q(1 + (x // 3) % 40))]
    worst = 0
    for name, g in gauges:
        for W in (1, 5, 40):
            m = 60
            while True:
                try:
                    rising_point(8 ** m - 5, 3 * m, W, lambda x: x * g(x))
                    break
                except CheckFailed:
                    m += 30
                    need(m <= 600, "no witness found for " + name)
            worst = max(worst, m)
    # L28 straddle: gauges g(t(n)) are bounded on the shadow of -103/49, so windows <= W fail there.
    w28 = (1, 0, 1, 1, 1)
    m = 40
    x = periodic_point(w28)
    M = 2 ** (5 * m + 8)
    n = x.numerator * pow(x.denominator, -1, M) % M + M
    rising_point(n, 5 * m, 60, lambda y: y * Q(7) ** t_ones(y))
    need([T(T(T(T(T(105))))), T(T(T(T(T(T(T(T(105))))))))] == [(81 * 105 + 103) // 32, 101],
         "105: five steps reach 269 > 210, eight steps reach 101 < 105")
    say("C7 bounded gauges with any window rule of length <=W: rising point found for 4 gauges, "
        "W in {1,5,40}, m<=%d; g(t(n)) with g=7^t dies on the shadow of -103/49, W=60" % worst)


def c8_cap_one():
    """Orbits without two consecutive odd steps drop every <= 2 steps and reach 1."""
    good = []
    for n in range(1, 20001):
        x, ok = n, True
        while x != 1:
            if x % 2 and T(x) % 2:
                ok = False
                break
            y = T(x) if x % 2 == 0 else T(T(x))
            need(y < x, "descent within two steps")
            x = y
        if ok:
            good.append(n)
    need(good[:8] == [1, 2, 4, 5, 8, 10, 13, 16], "first members")
    need(3 not in good and 7 not in good, "3 and 7 have a run of length 2 or more")
    say("C8 cap L=1: %d of the first 20000 integers qualify, each reaches 1 by descent within 2 steps"
        % len(good))


def cooldown_edges(L, R):
    """States ('o', j): j odd steps so far in the run. ('e', i): i even steps so far, i = R free."""
    E = [(("e", R), ("e", R), EVEN), (("e", R), ("o", 1), ODD)]
    for j in range(1, L + 1):
        if j < L:
            E.append((("o", j), ("o", j + 1), ODD))
        E.append((("o", j), ("e", 1), EVEN))
    for i in range(1, R):
        E.append((("e", i), ("e", i + 1), EVEN))
    return E


def c9_cooldown():
    """Repair: runs <= L followed by >= R even steps. Feasible iff 3^L < 2^(L+R)."""
    rows = []
    for L in range(1, 9):
        rmin = next(R for R in range(1, 20) if 3 ** L < 2 ** (L + R))
        for R in range(1, rmin + 2):
            walk, phi = negative_cycle(cooldown_edges(L, R))
            need((walk is None) == (R >= rmin), "threshold 3^L < 2^(L+R)")
            if walk is None:
                check_potential(cooldown_edges(L, R), phi)
            else:
                need(sign(total((1,) * L + (0,) * R)) < 0, "refuting word 1^L 0^R")
        cut = max((3 ** j - 2 ** j) // (2 ** (j + rmin) - 3 ** j) for j in range(1, L + 1))
        for j in range(1, L + 1):
            d, e = 2 ** (j + rmin) - 3 ** j, 3 ** j - 2 ** j
            mod = 2 ** (j + rmin)
            n0 = next(n for n in range(1, mod) if n % 2 ** j == 2 ** j - 1 and
                      (3 ** j * (n + 1) // 2 ** j - 1) % 2 ** rmin == 0)
            for u in range(0, 50):
                n = n0 + mod * u
                x = n
                for want in (1,) * j + (0,) * rmin:
                    need(x % 2 == want, "block parity")
                    x = T(x)
                need((x < n) == (n * d > e), "exact descent threshold")
        rows.append((L, rmin, cut))
    say("C9 runs <=L then >=R even steps: certificate iff 3^L<2^(L+R); (L, least R, descent for n>N): %s"
        % rows)


def c10_l21():
    """L21 counts, and the same counts with a run cap: the never-dipped set survives cap 2."""
    def survivors(k, cap):
        f = {(0, 0): 1}
        for i in range(1, k + 1):
            g = {}
            for (a, run), c in f.items():
                for b in (0, 1):
                    a2, r2 = a + b, run + 1 if b else 0
                    if 3 ** a2 > 2 ** i and (cap is None or r2 <= cap):
                        g[(a2, r2)] = g.get((a2, r2), 0) + c
            f = g
        return sum(f.values())
    need(survivors(20, None) == 27328 and survivors(40, None) == 6402835000, "L21 anchors")
    need([survivors(k, 1) for k in range(1, 5)] == [1, 0, 0, 0], "cap 1 leaves no class at level 2")
    caps = [(L, survivors(20, L), survivors(40, L)) for L in (2, 3, 4)]
    need(all(a > 0 and b > 0 for _, a, b in caps), "cap 2 leaves never-dipped classes")
    say("C10 L21 anchors N3(20)=27328, N3(40)=6402835000; with cap 1 none from level 2 on; "
        "(cap, count at 20, at 40): %s" % caps)


def c11_controls():
    """Planted false claims and a sibling map."""
    E = quotient_edges(3)
    phi = {(v, i): (ZERO if i == 0 else ODD) for v in range(8) for i in range(3)}
    must_reject("cap-1 potential reused at L=2", lambda: check_potential(lifted(E, 2), phi))
    must_reject("10 as a refuting cycle",
                lambda: check_refuting(set(E), shadow_walk(3, periodic_point((1, 0))), 5, 99))
    must_reject("-5 cycle at cap 1", lambda: check_refuting(set(E), shadow_walk(3, Q(-5)), 1, 99))
    broken = shadow_walk(3, Q(-5))[:2]
    must_reject("open walk", lambda: check_refuting(set(E), broken, 2, 99))
    # Control map 5x+1: an odd step then an even step gives 5/4 > 1, so cap 1 is already refuted.
    need(5 > 2 ** 2 and 3 < 2 ** 2, "5x+1 differs from 3x+1 at the word 10")
    # 3x-1: same weights, so the same threshold; there -5 becomes the positive cycle 5,7,10.
    def mirror(n):
        return (3 * n - 1) // 2 if n % 2 else n // 2
    need([5, mirror(5), mirror(7), mirror(10)] == [5, 7, 10, 5], "3x-1 has the cycle 5,7,10")
    walk, _ = negative_cycle(lifted(quotient_edges(3, step=mirror), 2))
    need(walk is not None, "3x-1 refuted at cap 2 as well")
    say("C11 controls: 4 planted claims rejected; 5x+1 fails at cap 1; 3x-1 has the same threshold "
        "and there the refuting cycle is the real cycle 5,7,10")


def main():
    for check in (c1_shift_graph, c2_threshold, c3_ones_runs, c4_rational_cycles, c5_l27,
                  c6_shadow_growth, c7_any_window, c8_cap_one, c9_cooldown, c10_l21, c11_controls):
        check()
    body = "\n".join(LINES)
    print(body)
    print("receipt sha256 " + hashlib.sha256(body.encode()).hexdigest())
    print("ALL CHECKS PASSED")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except CheckFailed as exc:
        print("FAILED: %s" % exc, file=sys.stderr)
        sys.exit(1)
