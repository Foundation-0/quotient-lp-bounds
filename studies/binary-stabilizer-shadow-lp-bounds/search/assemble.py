"""Build deterministic comparison ledger from discovery artifacts."""

from math import comb
from pathlib import Path
import csv, gzip, json, collections

root = Path("certificates")


def get(name):
    z = (root / name).read_bytes()
    return json.loads(gzip.decompress(z) if name.endswith(".gz") else z)


def rows(path):
    return list(csv.reader(Path(path).read_text().splitlines()))[1:]


D = {
    (n, k): (l, h) for n, k, l, h in (map(int, row) for row in rows("data/grassl.csv"))
}
upper = {}


def add(n, k, u, source, tag):
    if u < D[n, k][1]:
        if (n, k) in upper and upper[n, k][0] <= u:
            return
        upper[n, k] = u, source, tag


roots = get("kocupyr.json.gz")
dag = []
for line in rows("prior_art/kocupyr.csv"):
    n, k, u = map(int, line)
    # Prefer a direct root, then a length extension of minimum size.
    i = min(
        (a["n"] - n, k - a["k"], j)
        for j, a in enumerate(roots)
        if a["d"] == u + 1 and a["n"] >= n and a["k"] <= k
    )[2]
    dag.append([n, k, u, i])
    add(n, k, u, "archive-" + str(i), "N0")
(root / "propagation.json").write_text(json.dumps(dag, separators=(",", ":")) + "\n")
field = get("frontier.json")
for j, (n, r, d, *_) in enumerate(field):
    tag = "N0" if (r == 9 and 34 <= n <= 38) or (r == 10 and n in (84, 86)) else "N1"
    add(n, n - r, d - 1, "frontier-" + str(j), tag)
add(99, 0, 34, "state", "N0")
lower = {}
for j, x in enumerate(get("../construction/codes.json")):
    n, k, d = [x[g] for g in ("n", "k", "d")]
    if d > D[n, k][0]:
        lower[n, k] = d, "construction-" + str(j), "N0"


def write(name, header, data):
    with (root / name).open("w") as f:
        t = csv.writer(f, lineterminator="\n")
        t.writerow(header.split())
        t.writerows(data)


out = []
for n, k in sorted(upper.keys() | lower.keys()):
    lo, hi = D[n, k]
    u, s, t = upper.get((n, k), (hi, "", ""))
    l, a, b = lower.get((n, k), (lo, "", ""))
    out.append([n, k, lo, hi, l, u, a, b, s, t, int(l == u)])
write(
    "claims.csv",
    "n k lo hi new_lo new_hi lower_source lower_tag upper_source upper_tag closed",
    out,
)
print(len(out), collections.Counter((z[-1], z[-2], z[-4]) for z in out))


def ball(n, t):
    return sum(3**i * comb(n, i) for i in range(t + 1))


def common(n, t, i):
    # Intersection of the two radius t balls.
    return sum(
        comb(i, x) * comb(i - x, y) * 2 ** (i - x - y) * ball(n - i, t - i + min(x, y))
        for x in range(i + 1)
        for y in range(i - x + 1)
    )


def screen(n, k, d):
    M = 2 ** (n - k)
    t = (d - 1) // 2
    f = (d - 1) % 2
    pure = 4**f * ball(n - f, t) > M
    if k == 0:
        # Multiply by the successive linear factors on the allowed parity.
        vals = [comb(n, i) * 3**i for i in range(n + 1)]
        for j in range(d - 1):
            vals = [a * (n - i - 2 * j) for i, a in enumerate(vals)]
            if sum(vals) < 0:
                return 1, 1
        return int(pure), int(pure)
    if ball(n, t) <= M:
        return int(pure), 0
    for i in range(1, 2 * t + 1):
        bias = sum(
            (-1) ** a * comb(i, a) * ball(n - i, t - a) for a in range(min(i, t) + 1)
        )
        if bias * bias < M * common(n, t, i):
            return int(pure), 0
    return int(pure), 1


scan = []
for (n, k), (l, h) in D.items():
    if l < h:
        a, b = screen(n, k, h)
        scan.append([n, k, l, h, a, b, int((n, k) in upper), int((n, k) in lower)])
write(
    "open.csv",
    "n k lo hi pure_screen general_screen upper_improved lower_improved",
    scan,
)
print(len(scan), collections.Counter((z[4], z[5]) for z in scan))
