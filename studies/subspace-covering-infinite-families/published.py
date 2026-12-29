"""Exact comparators. Sources and parameter ranges in prior_art/subspace.md."""

from functools import cache
from math import isqrt


def points(q, n):
    return (q**n - 1) // (q - 1)


def leading(q, r, length):
    """Leading S_q(r)-digit, KK Thm. 1."""
    for j in range(r + 1, 1, -1):
        length = (length - (length % q) * points(q, j)) // q
    return length


def sharpen(q, n, k, section):
    """Kiermaier–Kurz Thm. 5, with an upper bound on a point section."""
    total, denom = points(q, n) * section, points(q, k)
    m = total // denom
    while leading(q, k - 1, total - m * denom) < 0:
        m -= 1
    return m


def forbidden(q, r, length):
    """Known exclusions for projective lengths (Kurz §§3, 6, 9)."""
    while r and length > 0:
        if (q, r, length) in {(2, 4, 131), (3, 2, 89)}:
            return True
        if leading(q, r, length) < 0:
            return True
        delta = q**r
        period = q * delta
        t, x = divmod((q - 1) * length, period)
        h = (q - 1) * length + x * (x - period)
        g2 = (q - 1) * (length - 1) + (x + 1) * (x + 1 - period)
        if h < 0 or (t > 0 and g2 < 0):
            return True
        # Maximal H congruent to length mod delta with qH < length.
        # Smaller admissible H can be padded by affine r-spaces.
        length -= (t + 1) * delta
        r -= 1
    return length < 0


@cache
def spread(q, n, k):
    """Partial k-spread cap. Use in the range n >= k > 0."""
    if n < 2 * k:
        return 1
    r = n % k
    ordinary = points(q, n) // points(q, k)
    if r == 0:
        return ordinary
    base = ordinary - q**r
    z = points(q, r) + 1 - k
    if z <= 0:
        return base + 1
    cap = base + 1 + z * (q - 1)  # Kurz, Divisible Codes, 9.7
    for y in range(max(r, 2), k + 1):
        lam = q**y
        rad = 1 + 4 * lam * (lam - (z + y - 1) * (q - 1) - 1)
        cap = min(cap, base + lam - (1 + isqrt(rad)) // 2)  # 9.6
    while forbidden(q, k - 1, points(q, n) - cap * points(q, k)):
        cap -= 1
    return cap


# The two exact binary ILP values from Kurz p. 39 and the seven base
# improvements from KΛRMA Research, Table 1. Recompute the 17 cascades.
BINARY_SEEDS = {
    (6, 4, 3): 77,
    (8, 6, 4): 257,
    (10, 6, 4): 4974,
    (11, 4, 3): 99716,
    (13, 8, 5): 72127,
    (16, 10, 6): 1099523,
    (17, 4, 3): 409035140,
    (17, 8, 5): 18472549,
    (19, 12, 7): 17177612,
}


@cache
def upper(q, n, d, k):
    """Strongest located A_q(n,d;k) comparator for the project grid."""
    if q < 2 or not 0 <= k <= n or d < 4 or d % 2:
        raise ValueError("Expected q>=2, 0<=k<=n and even d>=4")
    k = min(k, n - k)
    if d > 2 * k:
        return 1
    if d == 2 * k:
        return spread(q, n, k)
    if q == 2 and (n, d, k) in BINARY_SEEDS:
        return BINARY_SEEDS[n, d, k]
    u = sharpen(q, n, k, upper(q, n - 1, d, k - 1))
    if 2 * k < n:
        # Apply the same method after taking orthogonal complements.
        u = min(u, sharpen(q, n, n - k, upper(q, n - 1, d, k)))
    return u


def check_sources(data):
    """Cross-check extracted numbers, including the four stale quaternary entries."""
    import csv
    import hashlib
    import io

    if (
        hashlib.sha256(data).hexdigest()
        != "ba24c416a23230e350ffd44c73738f2bf58ae35f67efc8a752e140754fe0e85d"
    ):
        raise ValueError("Altered printed comparator file")
    stale = {
        (4, 8, 6, 3): 1032,
        (4, 9, 6, 4): 1060904,
        (4, 10, 6, 5): 1087426600,
        (4, 11, 6, 3): 66568,
    }
    best = {}
    rows = csv.reader(io.StringIO(data.decode("ascii")))
    next(rows)
    for source, *numbers in rows:
        q, n, d, k, value = map(int, numbers)
        key = q, n, d, k
        best[key] = min(best.get(key, value), value)
    for key, val in best.items():
        if upper(*key) != stale.get(key, val):
            raise ValueError(f"Published bound mismatch for {key}")
    for q in (2, 3, 4, 5, 7, 8, 9, 11, 13, 16):
        if upper(q, 11, 6, 4) != q**14 + q**11 + q**10 + 2 * q**7 + q**6 + q**3 + q**2 - 2 * q + 1:
            raise ValueError("KK Proposition 2 mismatch")
        if sharpen(q, 10, 4, q**6 + q**3 + 1) != q**12 + q**9 + q**8 + q**6 + q**5 + q**4 + 1:
            raise ValueError("KK (10,6,4) evaluation mismatch")
    return len(best)


def main():
    from pathlib import Path

    data = Path(__file__).with_name("prior_art").joinpath("subspace_facts.csv").read_bytes()
    count = check_sources(data)
    try:
        check_sources(data.replace(b",558739\n", b",558740\n", 1))
    except ValueError:
        pass
    else:
        raise ValueError("Accepted a changed comparator")
    print(
        f"Published subspace comparators: 430 printed values, {count} distinct cells, 1 mutation rejected"
    )


if __name__ == "__main__":
    main()
