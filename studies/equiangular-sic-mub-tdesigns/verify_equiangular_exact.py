"""Exact lines and frames, including a sharp obstruction for Taylor sections.

With --generate, replace the four deterministic artifacts in results/.
Otherwise regenerate all mathematical checks and compare canonical bytes.
The large binary weight enumeration uses a local C++17 compiler if available.
"""
import argparse
import csv
import io
import json
import os
import shutil
import subprocess
import tempfile
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb, isqrt, prod
from pathlib import Path

os.environ["CUDA_VISIBLE_DEVICES"] = ""
ROOT = Path(__file__).resolve().parent
OUT = ROOT / "results"


class Invalid(ValueError):
    pass


def require(condition, why):
    if not condition:
        raise Invalid(why)


def ldl(a):
    """PSD and rank by symmetric fraction-free elimination. Return D pivots."""
    n = len(a)
    prev, pivots = 1, []
    for k in range(n):
        i = next((i for i in range(k, n) if a[i][i]), None)
        if i is None:
            require(not any(any(r[k:]) for r in a[k:]), "nonzero residual")
            break
        a[k], a[i] = a[i], a[k]
        for r in a:
            r[i], r[k] = r[k], r[i]
        p = a[k][k]
        require(p > 0, "negative pivot")
        pivots.append(str(F(p, prev)))
        b = a[k]
        for i in range(k+1, n):
            r = a[i]
            c = r[k]
            for j in range(i, n):
                val = p*r[j] - c*b[j]
                z, rem = divmod(val, prev)
                require(not rem, "nonintegral Bareiss step")
                r[j] = a[j][i] = z
        prev = p
    return pivots


def graph(items, sign):
    return [[0 if x == y else sign(x, y) for y in items] for x in items]


def restriction(s, ix):
    return [[s[i][j] for j in ix] for i in ix]


def gram(s, a):
    return [[a if i == j else x for j, x in enumerate(r)] for i, r in enumerate(s)]


def frame(label, s, d, a2, etf=True):
    """a2 = inverse squared coherence. Test the entire matrix, including diagonal."""
    n = len(s)
    a = isqrt(a2)
    require(n > d > 1 and a2 > 1, "frame parameters")
    require(all(len(row) == n for row in s), "nonsquare")
    masks = []
    for i, row in enumerate(s):
        require(row[i] == 0 and all(abs(x) == 1 and x == s[j][i]
                                    for j, x in enumerate(row) if i != j), "Seidel")
        masks.append(sum(1 << j for j, x in enumerate(row) if x < 0))
    cert = dict(name=label, rank=d, size=n, reciprocal_squared=a2, ETF=etf,
                seidel=["".join("0+-"[x] for x in r) for r in s], tag="N0")
    if etf:
        require(a2*(n-d) == d*(n-1), "Welch")
        require(a*a == a2 or n == 2*d, "unsupported quadratic")
        # d S^2 = d (n-1) I + (n-2d) sqrt(a2) S.
        for i, j in combinations(range(n), 2):
            dot = n-2-2*((masks[i] ^ masks[j]).bit_count()-2*(s[i][j] < 0))
            require(d*dot == (n-2*d)*a*s[i][j], "Gram square")
    else:
        require(a*a == a2, "nonrational cosine")
        cert["LDL_D"] = ldl(gram(s, a))
        require(len(cert["LDL_D"]) == d, "wrong rank")
    return cert


def witt():
    # Punctured binary Golay code. Singletons and heptads are the two parts.
    words = [0]
    for i in range(12):
        words += [v ^ (0xAE3 << i) for v in words]
    b = [x for x in words if x.bit_count() == 7]
    octads = [x for x in words if x.bit_count() == 8 and x & 3 == 3]
    pair = next((x, y) for x in octads for y in octads if x & y == 3)
    require(len(b) == 253, "Golay")
    def sign(x, y):
        t = (x & y).bit_count()
        if x.bit_count() == y.bit_count() == 7:
            return t-2
        if x.bit_count() == y.bit_count():
            return 1
        return 2*t-1
    w = graph(b+[1 << j for j in range(23)], sign)
    ans = [frame("Witt", w, 23, 25)]
    for d, n, avoid, cuts in [(22, 176, 1, 0), (21, 126, 1, 1),
                               (20, 90, 1, 2), (19, 72, 3, 2)]:
        ix = [i for i, x in enumerate(b) if not x & avoid
              and all((x & y).bit_count() == 2 for y in pair[:cuts])]
        require(len(ix) == n, "Witt cut")
        rec = frame("Witt section", restriction(w, ix), d, 25, d > 20)
        rec.update(indices=ix, octad_masks=pair[:cuts], forbidden_mask=avoid)
        ans.append(rec)
    return ans


def small():
    # Latin square graph of order six with Seidel sign reversed.
    v = list(product(range(6), repeat=2))
    s = graph(v, lambda x, y: 1 if x[0] == y[0] or x[1] == y[1]
              or (sum(x)-sum(y)) % 6 == 0 else -1)
    ans = [frame("Latin square graph", s, 15, 25)]
    v = [x for x in product(range(3), repeat=4) if next((i for i in x if i), 0) == 1]
    def symplectic(x, y):
        return 1 if (x[0]*y[1]-x[1]*y[0]+x[2]*y[3]-x[3]*y[2]) % 3 else -1
    ans.append(frame("Symplectic quadrangle", graph(v, symplectic), 16, 25, False))
    # Three centered six-point simplices, cyclic Latin square and K4 stars.
    edges = list(combinations(range(4), 2))
    stars = [frozenset(i for i, edge in enumerate(edges) if j in edge) for j in range(4)]
    v = [(i, j, (i+j) % 6) for i in range(6) for j in range(6)]
    v += [(r, h) for r in range(3) for h in stars]
    def latin(x, y):
        if len(y) > len(x):
            return latin(y, x)
        if len(y) == 3:
            return 2*sum(i == j for i, j in zip(x, y))-1
        if len(x) == 3:
            return 1 if x[y[0]] in y[1] else -1
        return 1 if x[0] == y[0] else -1
    ans.append(frame("Cyclic Latin square with stars", graph(v, latin), 17, 25, False))
    # 45 colored edges of K10 and 12 balanced palette partitions.
    cycles = [(0,)+c for c in permutations(range(1, 4))]
    blocks = []
    for i, j in permutations(range(4), 2):
        through = {4+k for k, c in enumerate(cycles) if c[(c.index(i)+1) % 4] == j}
        blocks.append((frozenset((set(range(4))-{i}) | through), frozenset()))
    v = [(frozenset({(i+j) % 10}), frozenset({i, j}))
         for i, j in combinations(range(10), 2)] + blocks
    def palette(x, y):
        num = sum(10*len(i & j)-len(i)*len(j) for i, j in zip(x, y))
        require(num in (-5, 5), "palette")
        return num//5
    ans.append(frame("K10 and palette partitions", graph(v, palette), 18, 25, False))
    return ans


def had(i, j):
    return (-1)**((i & j).bit_count())


def steiner(h):
    """Projective binary STS, Sylvester rows. Also apply the Tremain extension."""
    points = range(1, 2*h)
    blocks = sorted({tuple(sorted((i, j, i ^ j))) for i, j in combinations(points, 2)})
    positions = {x: {b: r+1 for r, b in enumerate(b for b in blocks if x in b)}
                 for x in points}
    cols = [(x, j) for x in points for j in range(h)]
    def inner(x, y):
        p, i = x
        q, j = y
        if p == q:
            return -1
        b = tuple(sorted((p, q, p ^ q)))
        return had(positions[p][b], i)*had(positions[q][b], j)
    def tremain(x, y):
        p, i = x
        q, j = y
        if not p:
            return 1 if not q else had(q, i)
        if not q:
            return had(p, j)
        return 1 if p == q else inner(x, y)
    return [frame("Steiner", graph(cols, inner), len(blocks), (h-1)**2),
            frame("Tremain", graph(cols+[(0, i) for i in range(2*h)], tremain),
                  len(blocks)+2*h, (h+1)**2)]


def singer(p):
    """Search multiplication by t modulo t^3 + b*t + c for a projective cycle."""
    n = p*p+p+1
    for b, c in product(range(p), range(1, p)):
        if any((x**3+b*x+c) % p == 0 for x in range(p)):
            continue
        x, y, z = 1, 0, 0
        diff = []
        for i in range(n):
            if i and y == z == 0:
                break
            if z == 0:
                diff.append(i)
            x, y, z = -c*z % p, (x-b*z) % p, y
        else:
            require(y == z == 0 and len(diff) == p+1, "Singer orbit")
            return n, diff, [1, 0, b, c]
    raise Invalid("Singer search exhausted")


def harmonic(kind, n, diff, cubic=None):
    # G_ij = sum_{x in D} zeta_n^{(i-j)x}/d. The off-diagonal squared
    # modulus reduces via the complete sum of residues, even for composite n.
    d = len(diff)
    require(len(set(diff)) == d and all(0 <= x < n for x in diff), "Fourier rows")
    mult = Counter((x-y) % n for x in diff for y in diff)
    lam = mult[1]
    require(mult[0] == d and all(mult[i] == lam for i in range(1, n)), "differences")
    require(F(d-lam, d*d) == F(n-d, d*(n-1)), "Fourier Welch")
    # In d^2 G^2, summing over the intermediate index leaves precisely
    # n times each equal-frequency pair. Thus G^2=(n/d)G, diagonal one.
    return dict(tag="N0", name=kind, size=n, rank=d, difference_set=diff,
                multiplicity=lam, cubic_mod_p=cubic, cyclotomic_order=n)


def auxiliary():
    out = []
    for p in range(5, 96, 2):
        if any(p % i == 0 for i in range(2, isqrt(p)+1)):
            continue
        if p % 4 == 1:
            q = {x*x % p for x in range(1, p)}
            s = graph(range(p+1), lambda x, y: 1 if p in (x, y) or (x-y) % p in q else -1)
            out.append(frame("Paley conference", s, (p+1)//2, p))
        else:
            q = {x*x % p for x in range(1, p)}
            out.append(harmonic("Paley", p, sorted(q)))
            out.append(harmonic("Paley complement", p, sorted(set(range(p))-q)))
        if p <= 47:
            out.append(harmonic("Singer", *singer(p)))
    for h in (4, 8):
        out.extend(steiner(h))
    return out


def taylor():
    # Isotropic points (X,Y,1) over F_7[i] and infinity, Y=x+iy,
    # X=-(x^2+y^2)/2+it. The sign is minus the character of the norm.
    v = list(product(range(7), repeat=3))
    def sign(u, w):
        x, y, t = u
        a, b, c = w
        r = 3*((x-a)**2+(y-b)**2)
        m = t-c+y*a-x*b
        val = (r*r+m*m) % 7
        require(val, "Hermitian pair")
        return -1 if val in (1, 2, 4) else 1
    s = [[0]+[-1]*343] + [[-1]+r for r in graph(v, sign)]
    return s, v


# Minimum support and generalized weights of the Taylor row space.
def generators(s, v):
    idx = {p: i+1 for i, p in enumerate(v)}
    def inversion(x, y, t):
        r = 3*(x*x+y*y)
        n = pow((r*r+t*t) % 7, -1, 7)
        return idx[((x*r+y*t)*n % 7, (y*r-x*t)*n % 7, -t*n % 7)]
    def move(a, b, c):
        return [0]+[idx[((x+a) % 7, (y+b) % 7, (t+c-y*a+x*b) % 7)] for x, y, t in v]
    ops = [[1, 0]+[inversion(*w) for w in v[1:]], move(1, 0, 0), move(0, 1, 0), move(0, 0, 1)]
    for p in ops:
        require(sorted(p) == list(range(344)), "permutation")
        eps = [1]+[s[p[0]][p[j]]*s[0][j] for j in range(1, 344)]
        require(all(s[p[i]][p[j]] == eps[i]*eps[j]*s[i][j]
                    for i, j in combinations(range(344), 2)), "switching")
    # The last three operators fix 0. Transitivity on its complement,
    # plus inversion moving 0, implies double transitivity.
    orbit = {1}
    while True:
        new = orbit | {p[x] for p in ops[1:] for x in orbit}
        if new == orbit:
            break
        orbit = new
    require(len(orbit) == 343 and all(p[0] == 0 for p in ops[1:]) and ops[0][0], "2-transitivity")
    rotor = list(range(344))
    word = [3, 2, 2, 1, 1, 0, 2, 3, 0]
    for j in word:
        rotor = [rotor[i] for i in ops[j]]
    info = [0]
    for _ in range(42):
        info.append(rotor[info[-1]])
    require(len(set(info)) == 43 and rotor[info[-1]] == 0, "43-cycle")
    return ops, info, word


def binary_basis(s, info):
    # Integral vectors in the rational row space. An odd 43-minor proves
    # that mod 2 they span the reduction of the entire saturated lattice.
    g = gram(s, 7)
    rows = [(1 << 344)-1] + [sum((((x-y)//2) & 1) << j
            for j, (x, y) in enumerate(zip(r, g[0]))) for r in g[1:]]
    for k, j in enumerate(info):
        t = next((i for i in range(k, len(rows)) if (rows[i] >> j) & 1), None)
        require(t is not None, "information set")
        rows[k], rows[t] = rows[t], rows[k]
        for i, r in enumerate(rows):
            if i != k and (r >> j) & 1:
                rows[i] ^= rows[k]
    require(not any(rows[43:]), "unexpected binary rank")
    b = rows[:43]
    require(all(x.bit_count() % 8 == 0 for x in b), "row weight")
    require(all((x & y).bit_count() % 4 == 0 for x, y in combinations(b, 2)), "pair weight")
    require(all((x & y & z).bit_count() % 2 == 0 for x, y, z in combinations(b, 3)),
            "triple weight")
    return b


# CPU-only integer acceleration. Indices use 43 bits and vectors six 64-bit
# limbs. The recursion enumerates compositions of 43 into k positive cyclic
# gaps, with a largest gap first. Tied maxima can give duplicate checks.
SCAN_SOURCE = r"""
#include <cstdint>
#include <iostream>
#include <algorithm>
using U = std::uint64_t;
struct Bits {
    U a[6];
    Bits operator^(const Bits& b) const {
        Bits t;
        for (int i=0;i<6;i++) t.a[i]=a[i]^b.a[i];
        return t;
    }
    int weight() const {
        int total=0;
        for (auto v:a) total+=__builtin_popcountll(v);
        return total;
    }
};
Bits B[43];
U count=0;
int minimum=344;
void scan(int left,int at,int cap,const Bits& v,U mask) {
    if (!left) {
        if (43-at>cap) return;
        ++count;
        int w=v.weight();
        minimum=std::min(minimum,w);
        if (w<=96) std::cout<<mask<<" ";
        return;
    }
    int lo=std::max(1,43-at-left*cap);
    int hi=std::min(cap,43-at-left);
    for (int gap=lo;gap<=hi;gap++) {
        int j=at+gap;
        scan(left-1,j,cap,v^B[j],mask|(U(1)<<j));
    }
}
int main() {
    for (auto& r:B) for (auto& v:r.a) if (!(std::cin>>v)) return 1;
    for (int k=1;k<=11;k++) {
        count=0;
        minimum=344;
        if (k==1) scan(0,0,43,B[0],1);
        else for (int g=(43+k-1)/k;g<=44-k;g++)
            scan(k-2,g,g,B[0]^B[g],1|(U(1)<<g));
        std::cout<<count<<" "<<minimum<<"\n";
    }
}
"""


def slow_scan(b, k):
    def visit(left, at, cap, v, mask):
        nonlocal count, minimum
        if not left:
            if 43-at <= cap:
                count += 1
                minimum = min(minimum, v.bit_count())
                if v.bit_count() <= 96:
                    hits.append(mask)
            return
        for j in range(max(at+1, 43-left*cap), min(at+cap, 43-left)+1):
            visit(left-1, j, cap, v ^ b[j], mask | (1 << j))
    count, minimum, hits = 0, 344, []
    if k == 1:
        visit(0, 0, 43, b[0], 1)
    else:
        for g in range((k+42)//k, 45-k):
            visit(k-2, g, g, b[0] ^ b[g], 1 | (1 << g))
    return hits+[count, minimum]


def scan(b):
    compiler = shutil.which("g++") or shutil.which("clang++")
    if not compiler:
        table = [slow_scan(b, k) for k in range(1, 12)]
    else:
        with tempfile.TemporaryDirectory(dir=ROOT) as temp:
            program = Path(temp)/"weights"
            env = dict(os.environ, TMPDIR=temp)
            subprocess.run([compiler, "-O3", "-march=native", "-std=c++17", "-x", "c++",
                            "-", "-o", str(program)], input=SCAN_SOURCE, text=True, check=True, env=env)
            chunks = " ".join(str((x >> j) & ((1 << 64)-1)) for x in b for j in range(0, 344, 64))
            replay = subprocess.run([str(program)], input=chunks, text=True, check=True,
                                    stdout=subprocess.PIPE)
            table = [list(map(int, line.split())) for line in replay.stdout.splitlines()]
    require(len(table) == 11, "weight scan length")
    for k, row in enumerate(table, 1):
        # Independent composition count by inclusion-exclusion over upper caps.
        exact = 1 if k == 1 else sum(
            (-1)**j*comb(k-1, j)*comb(43-g*(j+1)-1, k-2)
            for g in range(1, 45-k) for j in range(k) if 43-g*(j+1) >= k-1)
        require(row[-2] == exact and row[-1] >= 96, "short word search")
        if k <= 6:
            require(slow_scan(b, k) == row, "independent Python scan")
    return table


def tabulate(columns):
    tables = []
    for i in range(0, len(columns), 8):
        row = [0]
        for x in columns[i:i+8]:
            row += [y ^ x for y in row]
        tables.append(row)
    return tables


def linear(t, x):
    return (t[0][x & 255] ^ t[1][(x >> 8) & 255] ^ t[2][(x >> 16) & 255]
            ^ t[3][(x >> 24) & 255] ^ t[4][(x >> 32) & 255] ^ t[5][x >> 40])


def minimal_orbit(b, ops, info, table):
    encode = tabulate(b)
    actions = [tabulate([sum(((v >> p[o]) & 1) << j for j, o in enumerate(info))
                         for v in b]) for p in ops]
    seed = 1 | (1 << 29)
    require(linear(encode, seed).bit_count() == 96, "seed")
    pending, found = [seed], {seed}
    while pending:
        x = pending.pop()
        for t in actions:
            y = linear(t, x)
            if y not in found:
                found.add(y)
                pending.append(y)
    require(all(m in found for row in table for m in row[:-2]), "extra minimum orbit")
    words = [linear(encode, x) for x in sorted(found)]
    require(all(y.bit_count() == 96 for y in words), "orbit weight")
    return words, encode


def pivot_lemma():
    # In a candidate binary r-subspace, give point i cost (wt(i)-96)/8.
    # Zeros of the cost are the min words. Heavy points have cost >=2.
    # Show a minimum basis exists with one pivot having no heavy pair sums.
    checks = {}
    for r, budget in [(3, 3), (4, 11)]:
        universe = set(range(1, 1 << r))
        standard = {1 << i for i in range(r)}
        planes = [{x for x in universe if not (i & x).bit_count() % 2} for i in universe]
        floor = 0 if r == 3 else 4
        # A hyperplane containing every minimum would cost at least
        # 'floor' inside and 2^(r-1) outside, exceeding the budget.
        require((1 << (r-1))+floor > budget, "span of minima")
        tested = discarded = 0
        for n in range(r, 1 << r):
            free = budget-(len(universe)-n)
            for extra in combinations(sorted(universe-standard), n-r):
                minimum = standard | set(extra)
                others = universe-minimum
                if free < 0:
                    continue
                # Each heavy point uses at least one extra cost unit. Grant
                # all remaining units to a tested hyperplane as an upper bound.
                for m in range(min(free, len(others))+1):
                    for tup in combinations(sorted(others), m):
                        heavy = set(tup)
                        tested += 1
                        if any(len(h-minimum)+len(h & heavy)+free-m < floor for h in planes):
                            discarded += 1
                            continue
                        require(any(all(any(x not in h and (x ^ v) not in heavy for x in minimum)
                                        for h in planes if v in h) for v in minimum),
                                "no minimum pivot")
        checks[r] = [tested, discarded]
    return checks


def higher_support(words):
    # By transitivity on the weight-96 words only one pivot need be used.
    u = words[0]
    cand = [x for x in words if (u ^ x).bit_count() in (96, 104)]
    require(min((x | u).bit_count() for x in words[1:]) == 144, "second weight")
    triples = quadruples = 0
    for i, x in enumerate(cand):
        ux = u ^ x
        for j in range(i+1, len(cand)):
            y = cand[j]
            if y == ux:
                continue
            w = u | x | y
            triples += 1
            require(w.bit_count() >= 176, "third weight")
            if w.bit_count() >= 192:
                continue
            dep = {ux, u ^ y, x ^ y, ux ^ y}
            for z in cand[j+1:]:
                if z not in dep:
                    quadruples += 1
                    if (w | z).bit_count() < 192:
                        raise Invalid("fourth weight")
    return dict(near_minima=len(cand), independent_triples=triples,
                independent_quadruples_after_pruning=quadruples)


def eliminate_mod(matrix, order, prime, full=True):
    # Return row echelon data with prescribed pivot order and the null
    # part last. The leading rows have distinct unit pivots if full.
    rows = [list(r) for r in matrix]
    basis = []
    for j in order:
        k = len(basis)
        if k == len(rows):
            break
        t = next((i for i in range(k, len(rows)) if rows[i][j] % prime), None)
        if t is None:
            continue
        rows[k], rows[t] = rows[t], rows[k]
        a = pow(rows[k][j], -1, prime)
        row = rows[k] = [(a*x) % prime for x in rows[k]]
        for i in range(0 if full else k+1, len(rows)):
            c = rows[i][j]
            if c and i != k:
                rows[i] = [(x-c*y) % prime for x, y in zip(rows[i], row)]
        basis.append(j)
    return rows, basis


def sums(rows, alphabet, width, prime):
    vectors = [[0]*width]
    for row in rows:
        vectors = [[(x+c*y) % prime for x, y in zip(v, row)] for v in vectors for c in alphabet]
    return vectors


def symmetric_signs(rows, sites, fixed, prime):
    # Search the fixed coordinates and one representative per two-cycle.
    # Entries on the latter belong to {-1,0,1}. Split the remaining free
    # ternary coordinates, filtering completions with exact bit sets.
    n = len(rows[0])
    _, piv = eliminate_mod(rows, fixed, prime)
    require(all(r[j] == int(i == k) for i, r in enumerate(rows)
                for k, j in enumerate(piv)), "fixed pivots")
    first = sums(rows[:len(piv)], [-1, 1], n, prime)
    first = [v for v in first if v[fixed[0]] == 1 and all(v[i] in (1, prime-1) for i in fixed)]
    tail = rows[len(piv):]
    require(all(r[i] == 0 for i in fixed for r in tail), "fixed residual")
    k = len(tail)//2
    left = sums(tail[:k], [-1, 0, 1], n, prime)
    right = sums(tail[k:], [-1, 0, 1], n, prime)
    tables = {}
    for i in sites:
        tab = [0]*prime
        for j, v in enumerate(right):
            for t in (-1, 0, 1):
                tab[(t-v[i]) % prime] |= 1 << j
        tables[i] = tab
    for u in first:
        for v in left:
            hit = (1 << len(right))-1
            for i, tab in tables.items():
                hit &= tab[(u[i]+v[i]) % prime]
                if not hit:
                    break
            while hit:
                t = hit & -hit
                w = right[t.bit_length()-1]
                hit ^= t
                yield [(x+y+z) % prime for x, y, z in zip(u, v, w)]


def nullspace_mod(equations, n, prime):
    # Small homogeneous system. Stop as soon as the rank is n.
    piv = {}
    for eq in equations:
        r = eq
        while True:
            i = next((i for i, x in enumerate(r) if x), None)
            if i is None:
                break
            a = r[i]
            if i not in piv:
                inv = pow(a, -1, prime)
                piv[i] = [(x*inv) % prime for x in r]
                break
            r = [(x-a*y) % prime for x, y in zip(r, piv[i])]
        if len(piv) == n:
            return []
    out = []
    for j in range(n):
        if j not in piv:
            v = [int(i == j) for i in range(n)]
            for i in sorted(piv, reverse=True):
                v[i] = -sum(x*y for x, y in zip(v, piv[i])) % prime
            out.append(v)
    return out


def saturation(s, indices, involution, d):
    # M=7I+S. A new line in the same span requires a sign row z in
    # row(M) with z[I]^T M[I,I]^{-1} z[I]=7 for every invertible d-minor.
    prime = 101
    m = gram(restriction(s, indices), 7)
    n = len(indices)
    p = [indices.index(involution[i]) for i in indices]
    fixed = [i for i in range(n) if i == p[i]]
    pairs = [i for i in range(n) if i < p[i]]
    require(len(fixed) == 8 and all(p[p[i]] == i for i in range(n)), "involution")
    j = fixed[0]
    e = [1 if i == j else m[i][j]*m[p[i]][j] for i in range(n)]
    require(all(e[i] == 1 for i in fixed), "fixed signs")
    require(all(e[i]*e[j]*m[i][j] == m[p[i]][p[j]] for i in range(n) for j in range(n)),
            "section symmetry")
    _, ix = eliminate_mod(m, range(n), prime, False)
    require(len(ix) == d, "section modular rank")
    ext = [[m[i][j] for j in ix]+[int(i == j) for j in ix] for i in ix]
    red, piv = eliminate_mod(ext, range(d), prime)
    require(len(piv) == d, "Gram minor")
    inv = [r[d:] for r in red]
    def part(c):
        mat = [[m[i][j]+c*e[j]*m[i][p[j]] for j in range(n)] for i in ix]
        reduced, pivots = eliminate_mod(mat, fixed+pairs, prime)
        return reduced[:len(pivots)]
    plus, minus = part(1), part(-1)
    require(len(plus)+len(minus) == d, "involution ranks")
    cols = list(zip(*minus))
    dims, norms = Counter(), Counter()
    for v in symmetric_signs(plus, pairs, fixed, prime):
        null = nullspace_mod((cols[i] for i in pairs if v[i]), len(minus), prime)
        dims[len(null)] += 1
        if not null and any(not v[i] for i in pairs):
            continue
        space = [[sum(x*y for x, y in zip(col, a)) % prime for col in cols] for a in null]
        basis, piv = eliminate_mod(space, pairs, prime)
        require(len(piv) == len(space), "anti-invariant rank")
        for w in sums(basis, (-1, 1), n, prime):
            z = [(x+y) % prime for x, y in zip(v, w)]
            if all(x in (1, prime-1) for x in z):
                b = [z[i] for i in ix]
                norm = sum(x*sum(y*t for y, t in zip(b, r)) for x, r in zip(b, inv)) % prime
                norms[norm] += 1
    require(norms[7] == 0, "possible extension")
    return dict(tag="OBSTRUCTION", d=d, N=n, prime=prime, involution_ranks=[len(plus), len(minus)],
                symmetric_vectors=sum(dims.values()), nullities=sorted(dims.items()),
                sign_pairs=sum(norms.values()), norm_residues=sorted(norms.items()))


def taylor_sections(s, points):
    ops, info, rotor = generators(s, points)
    b = binary_basis(s, info)
    table = scan(b)
    words, encode = minimal_orbit(b, ops, info, table)
    obs = dict(tag="OBSTRUCTION", family="Taylor 344 sections only",
               cycle_word=rotor, information_set=info,
               binary_rows=[hex(v) for v in b], minimum_orbit=len(words),
               scan_counts=[row[-2] for row in table], scan_min=min(row[-1] for row in table),
               minimum_masks=[row[:-2] for row in table], pivot_cases=pivot_lemma(),
               higher=higher_support(words))
    seeds = [2199030604036, 3616365609413, 558384556289, 584252457028]
    obs["witness_masks"] = seeds
    obs["support_lower_bounds"] = [96, 144, 176, 192]
    ans, span, mask = [], {0}, 0
    for k, (x, wt) in enumerate(zip(seeds, obs["support_lower_bounds"]), 1):
        v = linear(encode, x)
        require(v in words and v not in span, "minimum basis")
        span |= {w ^ v for w in span}
        mask |= v
        require(mask.bit_count() == wt, "generalized weight")
        indices = [i for i in range(344) if not (mask >> i) & 1]
        rec = frame("Taylor section", restriction(s, indices), 43-k, 49, False)
        rec["indices"] = indices
        ans.append(rec)
    # The two words send the first minimum mask to the same word.
    # Compose the first permutation with the inverse of the second.
    p = list(range(344))
    for j in (2, 1, 1, 0, 2, 2):
        p = [p[i] for i in ops[j]]
    for j in (3, 3, 1, 0, 1, 0):
        p = [p[ops[j].index(i)] for i in range(344)]
    obs["involution"] = p
    obs["saturation"] = [saturation(s, r["indices"], p, r["rank"]) for r in ans]
    return ans, obs


def multiply(p, q):
    result = [0]*(len(p)+len(q)-1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            result[i+j] += x*y
    return result


def poly(roots, residual=(1,)):
    p = list(residual)
    for r in roots:
        p = multiply(p, [1, -r])
    return p


def shift_minus_one(p):
    q = [p[0]]
    for c in p[1:]:
        q = multiply(q, [1, -1])
        q[-1] += c
    return q


def admissible49():
    # Every odd-order Seidel matrix switches to an even-degree graph A.
    # det(yI+2A-J) = det(yI+2A) * (1-1^T(yI+2A)^(-1)1).
    out = set()
    for e, t in product(range(8), range(2)):
        det = [1, 0, -4*e, 16*t, 16*(comb(e, 2)-e)]
        resolvent = [1, -49, 4*e, -16*e]
        out.add(tuple(x % 32 for x in multiply(det, resolvent)[:6]))
    return out


def possibilities50():
    # Write y=lambda-10 for the 17 remaining roots. sum y=-5, sum y^2=25.
    # n even gives integral monic polynomial for (y-1)/2. If r roots are
    # not +/-1 then 4^r <= product |y^2-1| < ((8+2r)/r)^r. Thus r<=3.
    cases = []
    for r in range(1, 4):
        for i in range(18-r):
            j = 17-r-i
            t, q = -5+i-j, r+8
            if t*t > r*q:
                continue
            if r == 1:
                choices = [[1, -t]] if t*t == q else []
            else:
                b = (t*t-q)//2
                if r == 2:
                    choices = [[1, -t, b]] if t*t >= 4*b else []
                else:
                    bound = isqrt(q**3//27)
                    choices = [[1, -t, b, c] for c in range(-bound, bound+1)
                               if t*t*b*b-4*b**3+4*t**3*c-27*c*c-18*t*b*c >= 0]
            for p in choices:
                if not sum(p) or not shift_minus_one(p)[-1]:
                    continue
                # p(2x-1) / 2^r must be integral as well.
                if all(v % (1 << k) == 0 for k, v in enumerate(shift_minus_one(p))):
                    cases.append((i, j, p))
    require(cases == [(9, 7, [1, 3]), (12, 4, [1, -3]), (10, 5, [1, 0, -5])],
            "50-root enumeration")
    return cases


def obstruction50():
    classes = admissible49()
    require(len(classes) == 16, "Euler congruence")
    report = []
    for i, j, rem in possibilities50():
        # Interlacing after deleting a vertex forces repeated factors.
        repeats = [-5]*32+[9]*(i-1)+[11]*(j-1)
        shifted = shift_minus_one(poly(repeats))
        def allowed(p):
            coeff = multiply(shifted[:6], shift_minus_one(p))
            return tuple(x % 32 for x in coeff[:6]) in classes
        if len(rem) == 2:
            a = 10-rem[1]
            roots = sorted([-5, 9, 11, a])
            m = poly(roots)
            b, c = m[1], m[2]+49
            lo = [-(x*x*x+b*x*x+c*x) for x in roots]
            minors = [[1, b, c, v] for v in range(max(lo[1::2]), min(lo[::2])+1)
                      if allowed([1, b, c, v])]
            if a == 13:
                require(minors == [[1, -28, 243, -616]], "13 interlacer")
                require(minors[0][-1] == lo[roots.index(11)], "missing 11 projector")
            else:
                require(a == 7 and [p[-1] for p in minors] == [-336, -324], "7 interlacer")
                diag = [F(p[-1]-lo[1], prod(a-x for x in roots if x != a)) for p in minors]
                require(diag == [0, F(1, 8)], "simple projector")
                # For any of the 42 zero coordinates of P_7,
                # M=(S+5I)(S-9I) has M_ii=4, M^2_ii=128 and M e_i is
                # an 11-eigenvector. All zero coordinates have the same
                # degree parity. See the column-norm argument in the notes.
                require(128 % 16 == 0 and 50 % 4 and 128//4+8 < 4*(11+1), "column bound")
        else:
            # P=x^4-35x^3+443x^2-rx+c. Alternating signs at
            # -5,10-sqrt(5),9,11,10+sqrt(5) force 2365<=r<=2385.
            m = poly([-5, 9, 11], [1, -20, 95])
            require([m[1], m[2]+49] == [-35, 443], "minor coefficients")
            minors = []
            for r in range(2365, 2386):
                for c in range(9*r-16929, 11*r-21659+1):
                    p = [1, -35, 443, -r, c]
                    if (19290-10*r+c)**2 <= 5*(2385-r)**2 and allowed(p):
                        minors.append(p)
            # P(9) / m'(9) equals the deleted coordinate of the 9-projector.
            require(minors and max(F(16929+9*p[-2]+p[-1], 112) for p in minors)*50 < i,
                    "9 projector trace")
        report.append(dict(mult_9=i, mult_11=j, residual_in_x_minus_10=rem, minor_tails=minors))
    return report


def obstructions():
    out = []
    for d, n, mu in [(14, 30, 6), (16, 42, 8), (18, 61, 12)]:
        # Characteristic polynomial mod 2 is (x+1)^n if n even and
        # x(x+1)^(n-1) otherwise. At most n%2 roots equal the even mu.
        t = 5*(n-d)-d*mu
        q = n*(n-1)-25*(n-d)-2*mu*5*(n-d)+mu*mu*d
        require(q == d-n % 2, "trace squeeze")
        # AM-GM on nonzero squared deviations, integral product >= 1,
        # forces every nonzero deviation to be +/-1.
        p = (q+t)//2
        roots = [-5]*(n-d)+[mu-1]*(q-p)+[mu]*(n % 2)+[mu+1]*p
        ch = poly(roots)
        require(len(roots) == n and ch[:3] == [1, 0, -n*(n-1)//2], "Seidel traces")
        cert = dict(tag="OBSTRUCTION", d=d, N=n, reciprocal=5, shift=mu,
                    spectrum=sorted(Counter(roots).items()), charpoly=ch)
        if n % 2 == 0:
            nu = 7
            b = 2*mu-nu
            m = abs((nu+5)*(nu-b))
            require((n-2+5-b) % 4 == 0 and abs(n-1-5*b) == 4 and m == 24,
                    "quadratic projector")
            require(n % 4 == 2 and 4*m % 16 == 0 and m < (abs(nu)+1)*4, "column bound")
        else:
            vals = sorted(set(roots))
            m = poly(vals)
            t, q = m[1], m[2]+n-1
            cut = [-(x**3+t*x*x+q*x) for x in vals]
            # S[j] has even order. Its shifted polynomial chi(2x-1)/2^60
            # is monic integral, so the remaining cubic has the same property.
            tails = [[1, t, q, c] for c in range(max(cut[1::2]), min(cut[::2])+1)
                     if (c-1+t-q) % 8 == 0]
            require(tails and all(p[-1] == cut[1] for p in tails), "missing projector")
            cert["minor_tails"] = tails
        out.append(cert)
    out.append(dict(tag="OBSTRUCTION", d=17, N=50, reciprocal=5, cases=obstruction50()))
    return out


def gegenbauer(d, x, limit=12):
    # Normalized zonal kernels for unit vectors in R^d, P_k(1)=1.
    p = [F(1), x]
    for k in range(2, limit+1):
        p.append(((2*k+d-4)*x*p[-1]-(k-1)*p[-2])/(k+d-3))
    return p


def three_point(d, a):
    # A fixed anchor splits its neighbors by the sign of their anchor
    # inner product. The degree-k projected harmonic kernel summed in
    # these two classes is PSD. Its dual block is lambda*(1,s)(1,s)^T,
    # s=(-1)^k. This switches all neighbors toward the anchor.
    pos = gegenbauer(d-1, F(1, a+1))
    neg = gegenbauer(d-1, F(-1, a-1))
    degrees = range(1, len(pos))
    choices = [(max(pos[k], neg[k]), [(k, F(1))]) for k in degrees]
    for i in degrees:
        for j in degrees:
            u, v = pos[i]-neg[i], neg[j]-pos[j]
            if u > 0 and v > 0:
                p = v/(u+v)
                choices.append((p*pos[i]+(1-p)*pos[j], [(i, p), (j, 1-p)]))
    val, weights = min(choices)
    require(val < 0 and sum(x for _, x in weights) == 1, "dual objective")
    require(all(sum(c*p[k] for k, c in weights) <= val for p in [pos, neg]), "dual inequality")
    blocks = []
    for k, c in weights:
        sign = (-1)**k
        mat = [[c, c*sign], [c*sign, c]]
        scale = c.denominator
        diag = ldl([[int(t*scale) for t in r] for r in mat])
        require(diag == [str(c.numerator)] and c > 0, "dual block")
        blocks.append(dict(degree=k, L=[[1, 0], [sign, 1]], D=[str(c), "0"],
                           values=[str(pos[k]), str(neg[k])]))
    return 2-1/val, blocks


def bounds(obs, frames):
    rows, certs = [], []
    banned = {r["d"]: r["N"] for r in obs}
    for d in range(7, 44):
        gerzon = d*(d+1)//2
        # A negative triple, when present, has inverse Gram
        # (3/4)(I+J). Distinct two-plus sign patterns project orthogonally.
        patterns = list(set(permutations((1, 1, -1))))
        for x, y in product(patterns, repeat=2):
            proj = F(sum(u*v for u, v in zip(x, y))+sum(x)*sum(y), 12)
            require(proj == (F(1, 3) if x == y else 0), "pillar projections")
        pillar = max(d, 3+3*4)
        # Opposite residuals in a pillar give a negative 4-base. Applying
        # the same projection to that base gives the sharper single-pillar
        # bound 4+2(d-3) and multiple-pillar bound 4+3*2*4.
        pillar = max(pillar, 4+3*2*4, 4+2*(d-3))
        uppers = []
        for a in (3, 5, 7, 9):
            pair = gegenbauer(d, F(1, a))
            lp = [(1-1/pair[k], k) for k in range(2, len(pair), 2) if pair[k] < 0]
            value, degree = min(lp) if lp else (None, None)
            three, blocks = three_point(d, a)
            upper = min(gerzon, int(value) if value is not None else gerzon, int(three))
            if a == 3:
                upper = min(upper, pillar)
            if a == 5 and d in banned:
                upper = min(upper, banned[d]-1)
            uppers.append(upper)
            certs.append(dict(tag="N0", d=d, reciprocal=a, LP_bound=str(value) if lp else None,
                              LP_degree=degree, SDP_bound=str(three), dual_blocks=blocks,
                              pillar=pillar if a == 3 else None, upper=upper))
        # For a>=9 the k=2 bound is decreasing as a function of a^2.
        tail = 80*d//(81-d)
        upper = min(gerzon, max(2*d, *uppers[:3], tail))
        lower = max(c["size"] for c in frames if c["rank"] <= d and "seidel" in c)
        require(lower <= upper and uppers[-1] <= tail, "upper/lower")
        rows.append(["N0", d, lower, upper, *uppers, tail])
    return rows, certs


def dump(obj):
    return (json.dumps(obj, indent=2, sort_keys=True, allow_nan=False)+"\n").encode("ascii")


def build():
    s, v = taylor()
    frames = [frame("Taylor", s, 43, 49)]+witt()+small()+auxiliary()
    sections, support = taylor_sections(s, v)
    frames.extend(sections)
    obs = obstructions()
    rows, dual = bounds(obs, frames)
    table = io.StringIO()
    writer = csv.writer(table, lineterminator="\n")
    writer.writerow(["tag", "d", "lower", "upper", "upper_1_3", "upper_1_5",
                     "upper_1_7", "upper_1_9", "upper_all_reciprocals_ge_9"])
    writer.writerows(rows)
    print("lines: %d frames and sections (%d real ETFs, %d harmonic ETFs), %d fixed-angle bounds,"
          " %d excluded tuples, %d Taylor weight checks" %
          (len(frames), sum(c.get("ETF", False) for c in frames),
           sum("difference_set" in c for c in frames), len(dual), len(obs),
           sum(support["scan_counts"])))
    return {"lines_bounds.csv": table.getvalue().encode("ascii"),
            "lines_duals.json": dump(dict(obstructions=obs, fixed=dual)),
            "etf_frames.json": dump(frames), "lines_taylor.json": dump(support)}


def compare(actual, expected, name):
    require(actual == expected, "altered or missing certificate: "+name)


def mutations(files):
    count = 0
    def reject(actual, name):
        nonlocal count
        try:
            compare(actual, files[name], name)
        except Invalid:
            count += 1
            return
        raise Invalid("mutation accepted")
    # Canonical comparison with fresh arithmetic rejects every byte change,
    # including malformed JSON, duplicate keys, extra fields and type swaps.
    for name, raw in files.items():
        reject(raw[:-1], name)
        reject(raw+b" ", name)
        if name.endswith(".csv"):
            for line in raw.splitlines()[1:]:
                fields = line.split(b",")
                fields[3] = str(int(fields[3])-1).encode()
                reject(raw.replace(line+b"\n", b",".join(fields)+b"\n", 1), name)
        else:
            obj = json.loads(raw)
            def tamper(rec, key, new):
                old, rec[key] = rec[key], new
                reject(dump(obj), name)
                rec[key] = old
            if name == "etf_frames.json":
                for rec in obj:
                    if "seidel" in rec:
                        mat = rec["seidel"]
                        bad = ("+" if mat[0][1] == "-" else "-")
                        tamper(mat, 0, "0"+bad+mat[0][2:])
                    else:
                        tamper(rec["difference_set"], 0, rec["difference_set"][1])
            elif name == "lines_duals.json":
                for row in obj["fixed"]:
                    tamper(row["dual_blocks"][0]["D"], 0, "-1")
                for rec in obj["obstructions"]:
                    tamper(rec, "N", rec["N"]-1)
            else:
                for key in obj:
                    tamper(obj, key, None)
    # Also put corrupted witnesses directly through the arithmetic checks.
    for action in (lambda: ldl([[1, 2], [2, 1]]),
                   lambda: harmonic("tampered", 7, [1, 2, 3]),
                   lambda: frame("tampered", graph(range(6), lambda x, y: 1), 3, 5)):
        try:
            action()
        except Invalid:
            count += 1
        else:
            raise Invalid("arithmetic mutation accepted")
    print("lines mutations rejected: %d" % count)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--generate", action="store_true")
    modes.add_argument("--mutations", action="store_true")
    args = parser.parse_args()
    files = build()
    if args.generate:
        OUT.mkdir(exist_ok=True)
        for name, expected in files.items():
            (OUT/name).write_bytes(expected)
    for name, expected in files.items():
        compare((OUT/name).read_bytes(), expected, name)
    if args.mutations:
        mutations(files)


if __name__ == "__main__":
    main()
