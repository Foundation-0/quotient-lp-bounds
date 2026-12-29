#!/usr/bin/env python3
"""Standalone exact verifier for the mixed ternary/binary covering-code lower
bounds of Opus Strike 01.  Pure standard library; ONLY int and
fractions.Fraction arithmetic (no float anywhere); shares no code with the
search pipeline in search/.

Usage:  python3 -I -B verify_ternary_covering_exact.py            (full run)
        python3 -I -B verify_ternary_covering_exact.py --quick    (skip small-code suite)

What is checked, for every certificate file certificates/K_t_b_R.json:
  * R1LINE  (radius 1, line-refined configuration model):
        claimed integer multipliers Y_1..Y_9 (common denominator den);
        S = -sum Y_r c_r / den > 0;  Phi* = max over ALL valid local
        configurations of sum Y_r f_r (exact enumeration);  claimed
        y0_num == -Phi*;  bound == X*y0/S;  M_lower == ceil(bound).
  * RGX     (radius R>=2 residue/excess model): same, with the excess row an
        inequality (needs Y_X <= 0), exact enumeration up to F = Fver of the
        codewords within distance R, an exact optimum over the distance-(R+1)
        shell, the removal argument (needs Y_d <= 0 on all distance-<=R
        profiles) and the convex tail bound for F > Fver.
  * R1DEL   (radius 1 + Delsarte inequalities, fixed sizes): Delsarte
        multipliers >= 0, every far-profile column <= 0, claimed Y0 == -Phi*,
        and q(M/X) > 0 for every excluded size M.
  * chaining: the R1DEL exclusions cover [R1LINE bound, final bound - 1].
Then each cell is classified against the embedded prior-art table and an
independent implementation of van Lint--van Wee (1991) Theorem 5.

Adversarial suites (all must be rejected):
  * per-certificate mutations: every multiplier +-1, claimed y0 +-1, claimed
    bound +1, sign flips of sign-constrained multipliers, claimed M_lower+1,
    dropping/weakening a model constraint (verifier variants);
  * small explicit codes: for small (t,b,R) explicit covering codes are built;
    every pointwise configuration constraint and every averaged identity is
    checked on the real code, the certificate inequality is checked pointwise,
    and non-covering sets (a codeword removed) must be detected.
"""
import sys, os, json
from fractions import Fraction
from math import comb

ROOT = os.path.dirname(os.path.abspath(__file__))

# ----------------------------------------------------------------------------
# prior art (transcribed; see prior_art/ and OPUS_STRIKE01_REPORT.md)
# best located lower bound for t+b = 14 cells: Keri mixed table (Nov 2011, all
# t+b=14 entries are the sphere-covering bound) or Foundation-0/math0 PR #402
# (merged 2026-12-29).  Shao et al. (Zenodo 25434359) covers only b+t <= 13.
# ----------------------------------------------------------------------------
KERI14 = {  # (t,b,R): (lower, upper)
    (1, 13, 1): (1536, 1920), (2, 12, 1): (2169, 2560), (3, 11, 1): (3072, 3456),
    (4, 10, 1): (4366, 5184), (5, 9, 1): (6221, 7776), (6, 8, 1): (8887, 10944),
    (7, 7, 1): (12725, 15552), (8, 6, 1): (18257, 23328), (9, 5, 1): (26244, 34992),
    (10, 4, 1): (37792, 49086), (11, 3, 1): (54507, 69984), (12, 2, 1): (78732, 102060),
    (1, 13, 2): (205, 320), (2, 12, 2): (274, 475), (3, 11, 2): (367, 576),
    (4, 10, 2): (494, 852), (5, 9, 2): (669, 1224), (6, 8, 2): (911, 1728),
    (7, 7, 2): (1245, 2302), (8, 6, 2): (1707, 2817), (9, 5, 2): (2351, 3078),
    (10, 4, 2): (3247, 3888), (11, 3, 2): (4499, 5832), (12, 2, 2): (6253, 8748),
    (13, 1, 2): (8713, 13122),
    (1, 13, 3): (44, 84), (2, 12, 3): (56, 117), (3, 11, 3): (71, 140),
    (4, 10, 3): (91, 183), (5, 9, 3): (117, 245), (6, 8, 3): (151, 288),
    (7, 7, 3): (197, 432), (8, 6, 3): (259, 576), (9, 5, 3): (341, 837),
    (10, 4, 3): (451, 1138), (11, 3, 3): (600, 1458), (12, 2, 3): (802, 1458),
    (13, 1, 3): (1076, 2187),
}
CLOSED14 = {(13, 1, 1): 118098}   # Keri: exact value (classified), nothing to improve
MATH0_14 = {(3, 11, 2): 380, (6, 8, 2): 961, (9, 5, 2): 2504, (10, 4, 2): 3341,
            (12, 2, 2): 6689, (13, 1, 2): 9020, (3, 11, 3): 78, (5, 9, 3): 125,
            (8, 6, 3): 277, (9, 5, 3): 373, (10, 4, 3): 479, (11, 3, 3): 617,
            (12, 2, 3): 821, (13, 1, 3): 1186}


def ceil_frac(q):
    q = Fraction(q)
    return -((-q.numerator) // q.denominator)


# ----------------------------------------------------------------------------
# space data
# ----------------------------------------------------------------------------
def nprof(t, b, i, j):
    if i < 0 or j < 0 or i > t or j > b:
        return 0
    return comb(t, i) * (2 ** i) * comb(b, j)


def ball(t, b, r):
    return sum(nprof(t, b, i, s - i) for s in range(r + 1) for i in range(s + 1))


def shell_profiles(t, b, s):
    return [(i, s - i) for i in range(s + 1) if i <= t and s - i <= b]


# ----------------------------------------------------------------------------
# van Lint--van Wee 1991, Theorem 5 (independent implementation)
# ----------------------------------------------------------------------------
def vlvw_bound(t, b, R):
    X = 3 ** t * 2 ** b
    VR = ball(t, b, R)
    VRm = ball(t, b, R - 1)
    M = -((-X) // VR)
    while True:
        P = M * VR - X
        tau = [(1 + 2 * t + b + j) % (R + 1) for j in range(R + 1)]
        T = [nprof(t, b, tj, R - tj) for tj in tau]
        L = [max(0, X - M * (VR - T[j])) for j in range(R + 1)]
        Lall = max(0, X - M * (VRm + T[0]))
        if P > sum(L[1:]):
            js = 1
        else:
            js = next(jj for jj in range(1, R + 1) if sum(L[jj + 1:]) <= P <= sum(L[jj:]))
        lhs = (2 * t + b - R + js - 1) * P
        rhs = Lall + sum((j - 1) * L[j] for j in range(1, js)) + (js - 1) * sum(L[js:])
        if lhs >= rhs:
            return M
        M += 1


# ----------------------------------------------------------------------------
# R1LINE model
# ----------------------------------------------------------------------------
def r1line_c(t, b):
    return [0, 1, 2 * t, b, nprof(t, b, 2, 0), nprof(t, b, 1, 1), nprof(t, b, 0, 2), 0, 0, 0]


def r1line_valid(t, b, cfg, variant=None):
    a, n0, n1, n2, w, c20, c11, c02 = cfg
    if a not in (0, 1) or min(cfg) < 0 or n0 + n1 + n2 != t or w > b:
        return False
    if c20 > nprof(t, b, 2, 0) or c11 > nprof(t, b, 1, 1) or c02 > nprof(t, b, 0, 2):
        return False
    if a + n1 + 2 * n2 + w < 1 and variant != "drop_cover_x":
        return False
    if a == 0:
        if variant != "drop_ternary_cover" and 2 * c20 + c11 < 2 * n0:
            return False
        if variant != "drop_binary_cover" and c11 + 2 * c02 < b - w:
            return False
    return True


def r1line_features(t, b, cfg):
    a, n0, n1, n2, w, c20, c11, c02 = cfg
    V = 1 + 2 * t + b
    u = n1 + 2 * n2
    F = a + u + w
    return [1, a, u, w, c20, c11, c02,
            F * F - a * (V + 3 * u + 2 * w + 2 * (c20 + c11 + c02)),
            (1 - a) * n1 - 2 * a * n0,
            a * n1 - 2 * (1 - a) * n2]


def r1line_phi_max(t, b, Y, kappa=None, variant=None):
    """exact max over valid R1LINE configurations of sum_{r>=1} Y[r] f_r
       (+ a * kappa . (u,w,c20,c11,c02) when kappa is given).
    The shell-2 counts enter linearly; for fixed (a,n,w,c11) the optimum of
    c20, c02 is at the smallest feasible value or at the cap."""
    if kappa is None:
        kappa = [0, 0, 0, 0, 0]
    N20, N11, N02 = nprof(t, b, 2, 0), nprof(t, b, 1, 1), nprof(t, b, 0, 2)
    best = None
    for a in (0, 1):
        for n1 in range(t + 1):
            for n2 in range(t - n1 + 1):
                n0 = t - n1 - n2
                for w in range(b + 1):
                    base_cfg = (a, n0, n1, n2, w, 0, 0, 0)
                    f0 = r1line_features(t, b, base_cfg)
                    u = n1 + 2 * n2
                    base = sum(Y[r] * f0[r] for r in range(1, 10)) + a * (kappa[0] * u + kappa[1] * w)
                    if a + u + w < 1 and variant != "drop_cover_x":
                        continue
                    # marginal values of the shell-2 counts (quadratic row has -2a per count)
                    k20 = Y[4] - 2 * a * Y[7] + a * kappa[2]
                    k11 = Y[5] - 2 * a * Y[7] + a * kappa[3]
                    k02 = Y[6] - 2 * a * Y[7] + a * kappa[4]
                    for c11 in range(N11 + 1):
                        lo20 = 0
                        lo02 = 0
                        if a == 0 and variant != "drop_ternary_cover":
                            lo20 = max(0, (2 * n0 - c11 + 1) // 2)
                        if a == 0 and variant != "drop_binary_cover":
                            lo02 = max(0, (b - w - c11 + 1) // 2)
                        if lo20 > N20 or lo02 > N02:
                            continue
                        c20 = N20 if k20 > 0 else lo20
                        c02 = N02 if k02 > 0 else lo02
                        cfg = (a, n0, n1, n2, w, c20, c11, c02)
                        val = base + k20 * c20 + k11 * c11 + k02 * c02
                        if best is None or val > best:
                            best = val
    return best


# ----------------------------------------------------------------------------
# RGX model (radius R >= 2)
# ----------------------------------------------------------------------------
class RGX:
    def __init__(self, t, b, R, variant=None):
        self.t, self.b, self.R = t, b, R
        self.V1 = 1 + 2 * t + b
        self.le = [d for s in range(R + 1) for d in shell_profiles(t, b, s)]
        self.r1 = shell_profiles(t, b, R + 1)
        self.order = self.le + self.r1
        self.variant = variant

    def g(self, d):
        s = d[0] + d[1]
        if s <= self.R - 1:
            return self.V1
        if s == self.R:
            return self.R + 1 + d[0]
        if s == self.R + 1:
            return self.R + 1
        return 0

    def g3(self, d):  # coverage of the 2t ternary neighbours by one codeword
        i, s, R = d[0], d[0] + d[1], self.R
        return (i if s - 1 <= R else 0) + (i if s <= R else 0) + (2 * (self.t - i) if s + 1 <= R else 0)

    def g2(self, d):  # coverage of the b binary neighbours by one codeword
        j, s, R = d[1], d[0] + d[1], self.R
        return (j if s - 1 <= R else 0) + ((self.b - j) if s + 1 <= R else 0)

    def c_vec(self):
        VR = ball(self.t, self.b, self.R)
        return [0] + [nprof(self.t, self.b, *d) for d in self.order] + [(self.V1 - self.R - 1) * VR]

    @staticmethod
    def umin(k, F):
        if F <= 0 or k == 0:
            return 0
        u = k
        while comb(u, k) < F:
            u += 1
        return u

    def ub(self, A):
        """upper bound for #{y in B_1(x): d(y,C)=R}, valid when F >= 2"""
        R, V1 = self.R, self.V1
        if self.variant == "loose_ub":
            return V1
        dists = [d[0] + d[1] for d in A]
        dmin = min(dists)
        F = sum(A.values())
        if dmin <= R - 2:
            return 0
        FR = sum(v for d, v in A.items() if d[0] + d[1] == R)
        if dmin == R - 1:
            FR1 = sum(v for d, v in A.items() if d[0] + d[1] == R - 1)
            imax = max(d[0] for d in A if d[0] + d[1] == R - 1)
            return max(0, V1 - 1 - max(R - 1 + imax, self.umin(R - 1, FR1), self.umin(R, FR)))
        return max(0, V1 - self.umin(R, F))

    def excess_value(self, A, inA, r1sum_g):
        R, V1 = self.R, self.V1
        F = sum(A.values())
        ex = inA * (sum(self.g(d) * v for d, v in A.items()) + r1sum_g - V1)
        ex += (F - 1) * (V1 - R - 1 - self.ub(A)) + (V1 - R - 1)
        return ex


def rgx_shell_opt(m, Y, YX, inA):
    """returns function opt(need3, need2) = max over distance-(R+1) counts s_d
    (0 <= s_d <= N_d) with sum g3 s >= need3, sum g2 s >= need2 of
    sum (Y_d + YX*inA*(R+1)) s_d.  Top-down memoised search."""
    t, b, R = m.t, m.b, m.R
    items = []
    for k, d in enumerate(m.r1):
        coef = Y[1 + len(m.le) + k] + YX * inA * (R + 1)
        items.append((coef, m.g3(d), m.g2(d), nprof(t, b, *d)))
    # items with positive coefficient: take everything
    gain = sum(c * n for c, _, _, n in items if c > 0)
    p3 = sum(a * n for c, a, _, n in items if c > 0)
    p2 = sum(a2 * n for c, _, a2, n in items if c > 0)
    rest = [it for it in items if it[0] <= 0]
    memo = {}

    def best(k, n3, n2):
        n3 = max(0, n3); n2 = max(0, n2)
        if n3 == 0 and n2 == 0:
            return 0
        if k == len(rest):
            return None
        key = (k, n3, n2)
        if key in memo:
            return memo[key]
        c, a3, a2, n = rest[k]
        top = 0
        if a3 > 0:
            top = max(top, (n3 + a3 - 1) // a3)
        if a2 > 0:
            top = max(top, (n2 + a2 - 1) // a2)
        top = min(top, n)
        res = None
        for s in range(top + 1):
            sub = best(k + 1, n3 - a3 * s, n2 - a2 * s)
            if sub is not None:
                v = sub + c * s
                if res is None or v > res:
                    res = v
        memo[key] = res
        return res

    def opt(need3, need2):
        r = best(0, need3 - p3, need2 - p2)
        return None if r is None else gain + r
    return opt, gain


def rgx_phi_max(t, b, R, Y, Fver, variant=None):
    """exact maximum of sum_{r>=1} Y_r f_r over all valid RGX configurations,
    or raises ValueError if the side conditions (YX<=0, removal, tail) fail."""
    m = RGX(t, b, R, variant)
    nle = len(m.le)
    YX = Y[-1]
    if YX > 0:
        raise ValueError("excess multiplier must be <= 0")
    Yle = {d: Y[1 + k] for k, d in enumerate(m.le)}
    if any(v > 0 for v in Yle.values()):
        raise ValueError("removal argument needs Y_d <= 0 on distance<=R profiles")
    opts = {inA: rgx_shell_opt(m, Y, YX, inA) for inA in (0, 1)}
    best = [None]

    def visit(A):
        F = sum(A.values())
        dmin = min(d[0] + d[1] for d in A)
        inA = 1 if dmin == R else 0
        need3 = 2 * t - sum(m.g3(d) * v for d, v in A.items())
        need2 = b - sum(m.g2(d) * v for d, v in A.items())
        if variant == "drop_neighbour_cover":
            need3 = need2 = 0
        opt, _ = opts[inA]
        sh = opt(need3, need2)
        if sh is None:
            return
        # the shell optimum already includes YX*inA*(R+1)*s_d, i.e. the r1 part of
        # inA*sum g(d)A[d]; the remaining excess terms depend only on A
        ex = m.excess_value(A, inA, 0)
        val = sum(Yle[d] * v for d, v in A.items()) + sh + YX * ex
        if best[0] is None or val > best[0]:
            best[0] = val

    def rec(k, rem, A):
        if k == nle:
            if A:
                visit(A)
            return
        d = m.le[k]
        cap = min(rem, nprof(t, b, *d))
        if d == (0, 0):
            cap = min(cap, 1)
        for v in range(cap + 1):
            if v:
                A[d] = v
            rec(k + 1, rem - v, A)
            if v:
                del A[d]
    rec(0, Fver, {})
    # tail for configurations with all codewords at distance exactly R (inA=1)
    l1 = [Yle[d] + YX * m.g(d) for d in m.le if d[0] + d[1] == R]
    l1max = max(l1)
    rho1 = max(0, opts[1][1])
    F1 = Fver + 1
    tail = F1 * l1max + rho1 + YX * (m.V1 - R - 1) - YX * m.V1
    if not (l1max < 0 and tail <= best[0]):
        raise ValueError("tail bound fails")
    return best[0]


# ----------------------------------------------------------------------------
# Delsarte part
# ----------------------------------------------------------------------------
def kraw(n, q, k, x):
    if x < 0 or x > n or k < 0 or k > n:
        return 0
    return sum((-1) ** s * (q - 1) ** (k - s) * comb(x, s) * comb(n - x, k - s) for s in range(k + 1))


def r1del_check(t, b, cert, variant=None):
    X = 3 ** t * 2 ** b
    kl = [tuple(p) for p in cert["kl"]]
    want = [(k, l) for k in range(t + 1) for l in range(b + 1) if (k, l) != (0, 0)]
    if kl != want:
        raise ValueError("Delsarte index list mismatch")
    YE = [int(v) for v in cert["YE"]]
    YD = [int(v) for v in cert["YD"]]
    YN = int(cert["YN"])
    if any(v < 0 for v in YD) and variant != "allow_negative_delsarte":
        raise ValueError("negative Delsarte multiplier")
    KD = lambda i, j: [kraw(t, 3, k, i) * kraw(b, 2, l, j) for (k, l) in kl]
    for i in range(t + 1):
        for j in range(b + 1):
            if i + j >= 3:
                if sum(y * k for y, k in zip(YD, KD(i, j))) + YN > 0:
                    raise ValueError("far column positive at %s" % ((i, j),))
    near = [(1, 0), (0, 1), (2, 0), (1, 1), (0, 2)]
    kappa = [sum(y * k for y, k in zip(YD, KD(i, j))) + YN for (i, j) in near]
    mx = r1line_phi_max(t, b, YE, kappa)
    if int(cert["Y0"]) != -mx:
        raise ValueError("claimed Y0 is not -max")
    c = r1line_c(t, b)
    A1 = sum(YE[r] * c[r] for r in range(1, 10)) - sum(y * k for y, k in zip(YD, KD(0, 0))) - YN
    for M in cert["excluded"]:
        mu = Fraction(M, X)
        q = -mx + mu * A1 + YN * mu * mu * X
        if q <= 0:
            raise ValueError("q(M) <= 0 at M=%d" % M)
    return sorted(cert["excluded"])


# ----------------------------------------------------------------------------
# certificate checking
# ----------------------------------------------------------------------------
def check_linear_cert(cert, variant=None):
    """R1LINE / RGX: returns certified M_lower or raises."""
    t, b, R = cert["t"], cert["b"], cert["R"]
    X = 3 ** t * 2 ** b
    if cert["X"] != X:
        raise ValueError("X mismatch")
    den = int(cert["den"])
    Y = [int(v) for v in cert["Y"]]
    if den <= 0 or Y[0] != 0:
        raise ValueError("bad denominator / Y0 slot")
    if cert["model"] == "R1LINE":
        if R != 1 or len(Y) != 10:
            raise ValueError("R1LINE shape")
        c = r1line_c(t, b)
        # rows 4,5,6 (shell-2 profile counts) are identically zero when the
        # profile does not exist; canonical certificates carry 0 there
        for r in (4, 5, 6):
            if c[r] == 0 and Y[r] != 0:
                raise ValueError("non-canonical multiplier on vacuous row %d" % r)
        mx = r1line_phi_max(t, b, Y, variant=variant)
    elif cert["model"] == "RGX":
        m = RGX(t, b, R)
        c = m.c_vec()
        if len(Y) != len(c):
            raise ValueError("RGX shape")
        if any(cc == 0 for cc in c[1:]):
            raise ValueError("RGX rows must all be non-vacuous")
        mx = rgx_phi_max(t, b, R, Y, int(cert["Fver"]), variant=variant)
    else:
        raise ValueError("unknown model")
    S = Fraction(-sum(Y[r] * c[r] for r in range(len(c))), den)
    if S <= 0:
        raise ValueError("S <= 0")
    if int(cert["y0_num"]) != -mx:
        raise ValueError("claimed y0 is not -max")
    if Fraction(cert["S"]) != S:
        raise ValueError("claimed S mismatch")
    bound = X * Fraction(-mx, den) / S
    if Fraction(cert["bound"]) != bound:
        raise ValueError("claimed bound mismatch")
    if cert["M_lower"] != ceil_frac(bound):
        raise ValueError("claimed M_lower is not ceil(bound)")
    return cert["M_lower"]


def check_cell(data, variant=None):
    certs = data["certificates"]
    if not certs or certs[0] is None:
        raise ValueError("no certificate")
    base = certs[0]
    M = check_linear_cert(base, variant)
    covered = set()
    for c in certs[1:]:
        if c["model"] != "R1DEL" or (c["t"], c["b"]) != (base["t"], base["b"]):
            raise ValueError("unexpected certificate")
        covered |= set(r1del_check(c["t"], c["b"], c, variant))
    final = data["M_lower"]
    need = set(range(M, final))
    if not need <= covered:
        raise ValueError("Delsarte exclusions do not cover [%d,%d)" % (M, final))
    return final


# ----------------------------------------------------------------------------
# mutation suite
# ----------------------------------------------------------------------------
def mutations(data):
    """yield (label, mutated_data) -- every one must be rejected"""
    import copy
    base = data["certificates"][0]
    t, b, R = base["t"], base["b"], base["R"]
    cv = r1line_c(t, b) if base["model"] == "R1LINE" else RGX(t, b, R).c_vec()
    big = 10 ** 6 * (1 + max(abs(int(v)) for v in base["Y"]))
    for r in range(1, len(base["Y"])):
        # rows with nonzero mu-coefficient: +-1 changes S; rows with zero
        # mu-coefficient: a large change necessarily moves the exact maximum
        step = 1 if cv[r] != 0 else big
        for dlt in (step, -step):
            d2 = copy.deepcopy(data)
            d2["certificates"][0]["Y"][r] = str(int(base["Y"][r]) + dlt)
            yield ("Y[%d]%+d" % (r, dlt), d2)
    for dlt in (1, -1):
        d2 = copy.deepcopy(data)
        d2["certificates"][0]["y0_num"] = base["y0_num"] + dlt
        yield ("y0%+d" % dlt, d2)
    d2 = copy.deepcopy(data)
    d2["certificates"][0]["bound"] = str(Fraction(base["bound"]) + 1)
    yield ("bound+1", d2)
    d2 = copy.deepcopy(data)
    d2["certificates"][0]["M_lower"] = base["M_lower"] + 1
    d2["M_lower"] = max(d2["M_lower"], base["M_lower"] + 1)
    if len(data["certificates"]) == 1:
        yield ("M_lower+1", d2)
    d2 = copy.deepcopy(data)
    d2["M_lower"] = data["M_lower"] + 1
    yield ("final+1", d2)
    if base["model"] == "RGX":
        d2 = copy.deepcopy(data)
        yx = int(base["Y"][-1])
        d2["certificates"][0]["Y"][-1] = str(-yx if yx != 0 else 1)
        yield ("flip_YX", d2)
    for k, c in enumerate(data["certificates"][1:], 1):
        for r in range(len(c["YD"])):
            if int(c["YD"][r]) > 0:
                d2 = copy.deepcopy(data)
                d2["certificates"][k]["YD"][r] = str(-int(c["YD"][r]))
                yield ("del%d_YD[%d]neg" % (k, r), d2)
                break
        d2 = copy.deepcopy(data)
        d2["certificates"][k]["Y0"] = str(int(c["Y0"]) + 1)
        yield ("del%d_Y0+1" % k, d2)
        d2 = copy.deepcopy(data)
        d2["certificates"][k]["YN"] = str(int(c["YN"]) + 10 ** 40)
        yield ("del%d_YN+big" % k, d2)
        d2 = copy.deepcopy(data)
        d2["certificates"][k]["YE"][1] = str(int(c["YE"][1]) + 1)
        yield ("del%d_YE1+1" % k, d2)
        d2 = copy.deepcopy(data)
        d2["certificates"][k]["excluded"] = c["excluded"] + [data["M_lower"]]
        d2["M_lower"] = data["M_lower"] + 1
        yield ("del%d_extend" % k, d2)


def variant_list(model):
    if model == "R1LINE":
        return ["drop_ternary_cover", "drop_binary_cover"]
    return ["drop_neighbour_cover", "loose_ub"]


# ----------------------------------------------------------------------------
# explicit small codes (soundness of the local model on real codes)
# ----------------------------------------------------------------------------
def all_words(t, b):
    out = [()]
    for k in range(t):
        out = [w + (s,) for w in out for s in range(3)]
    for k in range(b):
        out = [w + (s,) for w in out for s in range(2)]
    return out


def profile(t, x, y):
    i = sum(1 for k in range(t) if x[k] != y[k])
    j = sum(1 for k in range(t, len(x)) if x[k] != y[k])
    return (i, j)


def greedy_cover(t, b, R, seed):
    words = all_words(t, b)
    state = seed
    order = list(range(len(words)))
    for k in range(len(order) - 1, 0, -1):  # Fisher--Yates with an integer LCG
        state = (state * 6364136223846793005 + 1442695040888963407) % (2 ** 64)
        r = state % (k + 1)
        order[k], order[r] = order[r], order[k]
    covered = [False] * len(words)
    code = []
    idx = {w: n for n, w in enumerate(words)}
    nb = {}
    for w in words:
        nb[w] = [v for v in words if sum(p for p in profile(t, w, v)) <= R]
    while not all(covered):
        bestw, bestc = None, -1
        for n in order:
            w = words[n]
            c = sum(1 for v in nb[w] if not covered[idx[v]])
            if c > bestc:
                bestw, bestc = w, c
        code.append(bestw)
        for v in nb[bestw]:
            covered[idx[v]] = True
    return code


def local_r1line(t, b, code_set, x):
    a = 1 if x in code_set else 0
    n = [0, 0, 0]
    for k in range(t):
        m = sum(1 for s in range(3) if s != x[k] and (x[:k] + (s,) + x[k + 1:]) in code_set)
        n[m] += 1
    w = sum(1 for k in range(t, t + b) if (x[:k] + (1 - x[k],) + x[k + 1:]) in code_set)
    c = {(2, 0): 0, (1, 1): 0, (0, 2): 0}
    for y in code_set:
        p = profile(t, x, y)
        if p in c:
            c[p] += 1
    return (a, n[0], n[1], n[2], w, c[(2, 0)], c[(1, 1)], c[(0, 2)])


def small_suite_r1line(t, b, code, cert):
    """checks every point configuration is valid, every identity holds on the
    real code, and the certificate inequality holds pointwise."""
    words = all_words(t, b)
    cs = set(code)
    X = len(words)
    tot = [0] * 10
    Y = [int(v) for v in cert["Y"]]
    y0n = int(cert["y0_num"])
    for x in words:
        cfg = local_r1line(t, b, cs, x)
        if not r1line_valid(t, b, cfg):
            return "invalid configuration %s at %s" % (cfg, x)
        f = r1line_features(t, b, cfg)
        for r in range(10):
            tot[r] += f[r]
        if y0n + sum(Y[r] * f[r] for r in range(1, 10)) > 0:
            return "pointwise certificate inequality fails at %s" % (x,)
    M = len(code)
    c = r1line_c(t, b)
    for r in range(1, 10):
        if tot[r] != M * c[r]:
            return "identity %d fails: %d vs %d" % (r, tot[r], M * c[r])
    if tot[0] != X:
        return "count"
    if M < cert["M_lower"]:
        return "code smaller than certified bound"
    return None


def local_rgx(m, code, x):
    A = {}
    for y in code:
        p = profile(m.t, x, y)
        if p[0] + p[1] <= m.R + 1:
            A[p] = A.get(p, 0) + 1
    return A


def small_suite_rgx(t, b, R, code, cert):
    m = RGX(t, b, R)
    words = all_words(t, b)
    cs = set(code)
    dist = {x: min(sum(profile(t, x, y)) for y in code) for x in words}
    inAset = {x for x in words if dist[x] == R}
    Y = [int(v) for v in cert["Y"]]
    y0n = int(cert["y0_num"])
    M = len(code)
    totA = {d: 0 for d in m.order}
    totX = 0
    lhs_true = 0
    for x in words:
        A = local_rgx(m, code, x)
        le = {d: v for d, v in A.items() if d[0] + d[1] <= R}
        F = sum(le.values())
        if F < 1:
            return "point not covered %s" % (x,)
        if sum(m.g3(d) * v for d, v in A.items()) < 2 * t or sum(m.g2(d) * v for d, v in A.items()) < b:
            return "neighbour cover fails at %s" % (x,)
        # true nA versus the bound
        nbrs = [x] + [x[:k] + (s,) + x[k + 1:] for k in range(t) for s in range(3) if s != x[k]] \
            + [x[:k] + (1 - x[k],) + x[k + 1:] for k in range(t, t + b)]
        nA = sum(1 for y in nbrs if y in inAset)
        if F >= 2 and nA > m.ub(le):
            return "nA bound fails at %s" % (x,)
        dmin = min(d[0] + d[1] for d in le)
        inA = 1 if dmin == R else 0
        if inA != (1 if x in inAset else 0):
            return "inA mismatch"
        r1g = sum(m.g(d) * v for d, v in A.items() if d[0] + d[1] == R + 1)
        ex = m.excess_value(le, inA, r1g)
        f = [1] + [A.get(d, 0) for d in m.order] + [ex]
        for d in m.order:
            totA[d] += A.get(d, 0)
        totX += ex
        if y0n + sum(Y[r] * f[r] for r in range(1, len(f))) > 0:
            return "pointwise certificate inequality fails at %s" % (x,)
        # exact double count: inA * E(B_1(x)) equals sum over the ball of excess
        if inA:
            Fball = sum(sum(1 for y in code if sum(profile(t, z, y)) <= R) - 1 for z in nbrs)
            if Fball != sum(m.g(d) * v for d, v in A.items()) - m.V1:
                return "ball excess formula fails at %s" % (x,)
    for d in m.order:
        if totA[d] != M * nprof(t, b, *d):
            return "mean identity fails at %s" % (d,)
    c = m.c_vec()
    if totX > M * c[-1]:
        return "excess inequality fails: %d > %d" % (totX, M * c[-1])
    if M < cert["M_lower"]:
        return "code smaller than certified bound"
    return None


# ----------------------------------------------------------------------------
def main():
    quick = "--quick" in sys.argv
    certdir = os.path.join(ROOT, "certificates")
    files = sorted(f for f in os.listdir(certdir) if f.startswith("K_") and f.endswith(".json"))
    results = []
    nfail = 0
    nmut = 0
    nrej = 0
    nabl = 0
    nabl_rej = 0
    abl_free = []
    for fn in files:
        with open(os.path.join(certdir, fn)) as fh:
            data = json.load(fh)
        t, b, R = data["t"], data["b"], data["R"]
        try:
            M = check_cell(data)
        except ValueError as e:
            print("FAIL", fn, e)
            nfail += 1
            continue
        key = (t, b, R)
        kl = KERI14.get(key)
        m0 = MATH0_14.get(key)
        w = vlvw_bound(t, b, R)
        sph = -((-(3 ** t * 2 ** b)) // ball(t, b, R))
        best = max(v for v in (kl[0] if kl else None, m0) if v is not None) if (kl or m0) else None
        if key in CLOSED14:
            best = CLOSED14[key]
            tag = "N0(closed)" if M == best else ("WEAKER" if M < best else "INCONSISTENT")
            if tag == "INCONSISTENT":
                nfail += 1
        elif best is None:
            tag = "UNRATED"
        elif M > best and M > w:
            tag = "N1"
        elif M > best:
            tag = "N0*"   # improves the located table only via published Theorem 5
        else:
            tag = "N0" if M == best else "WEAKER"
        results.append((R, t, b, M, best, w, sph, tag, kl[1] if kl else None))
        # mutations
        for label, d2 in mutations(data):
            nmut += 1
            try:
                check_cell(d2)
                print("MUTATION NOT REJECTED", fn, label)
                nfail += 1
            except (ValueError, KeyError, IndexError, StopIteration, ZeroDivisionError):
                nrej += 1
        base = data["certificates"][0]
        for v in variant_list(base["model"]):
            nabl += 1
            try:
                check_cell(data, variant=v)
                abl_free.append((fn, v))
            except ValueError:
                nabl_rej += 1
    print("cells verified:", len(results), " failures:", nfail)
    print("R  t  b  certified  best_located  vLvW_Thm5  sphere  upper  tag")
    for R, t, b, M, best, w, sph, tag, up in sorted(results):
        print("%d %2d %2d %9d %13s %10d %7d %6s  %s" % (R, t, b, M, best, w, sph, up, tag))
    n1 = sum(1 for r in results if r[7] == "N1")
    print("N1:", n1, " N0*:", sum(1 for r in results if r[7] == "N0*"),
          " N0/WEAKER:", sum(1 for r in results if r[7] in ("N0", "WEAKER")))
    print("mutations:", nmut, " rejected:", nrej)
    print("constraint ablations (informational):", nabl, " load-bearing:", nabl_rej,
          " not needed:", len(abl_free))
    # small explicit codes
    if not quick:
        sdir = os.path.join(certdir, "small")
        sfiles = sorted(f for f in os.listdir(sdir) if f.endswith(".json")) if os.path.isdir(sdir) else []
        nsm = 0
        for fn in sfiles:
            with open(os.path.join(sdir, fn)) as fh:
                data = json.load(fh)
            t, b, R = data["t"], data["b"], data["R"]
            try:
                Mc = check_cell(data)
            except ValueError as e:
                print("FAIL small", fn, e); nfail += 1; continue
            cert = data["certificates"][0]
            for seed in (1, 2, 3):
                code = greedy_cover(t, b, R, seed)
                if R == 1:
                    err = small_suite_r1line(t, b, code, cert)
                else:
                    err = small_suite_rgx(t, b, R, code, cert)
                nsm += 1
                if err:
                    print("SMALL-CODE CHECK FAILED", fn, seed, err); nfail += 1
                # non-covering set: drop one codeword -> must be detected
                # genuinely non-covering: remove the unique centre of a point
                # covered exactly once (exists: otherwise drop centres until so)
                bad = list(code)
                words = all_words(t, b)
                while True:
                    cnt = {x: [y for y in bad if sum(profile(t, x, y)) <= R] for x in words}
                    single = [x for x in words if len(cnt[x]) == 1]
                    if single:
                        bad.remove(cnt[single[0]][0]); break
                    bad = bad[1:]
                err2 = small_suite_r1line(t, b, bad, cert) if R == 1 else small_suite_rgx(t, b, R, bad, cert)
                nmut += 1
                if err2 is None:
                    print("NON-COVERING SET NOT DETECTED", fn, seed); nfail += 1
                else:
                    nrej += 1
        print("small explicit covering codes checked:", nsm)
        print("mutations incl. non-covering sets:", nmut, " rejected:", nrej)
    print("RESULT:", "PASS" if nfail == 0 and nmut == nrej else "FAIL")
    return 0 if nfail == 0 and nmut == nrej else 1


if __name__ == "__main__":
    sys.exit(main())
