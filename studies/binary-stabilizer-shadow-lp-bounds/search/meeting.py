"""Construct matches for strict upper reductions at distances 4 and 5."""

from pathlib import Path
import sys, json, hashlib, re
from datetime import datetime, timezone
from urllib.request import urlopen

sys.path.insert(0, str(Path("construction").resolve()))
from build import exact, columns, ALPHA

seeds = {
    (a["n"], a["k"]): a for a in json.loads(Path("construction/codes.json").read_text())
}
batch = []


def record(n, k, d, rows, name):
    pure, logical = exact(rows, n, k, d)
    batch.append(dict(name=name, n=n, k=k, d=d, pure=pure, logical=logical, rows=rows))


for n, k, b in [(58, 44, 47), (168, 151, 155)]:
    base = seeds[n, b]["rows"].copy()
    # Dependencies of the X columns give commuting all-Z checks.
    pivot = {}
    for j, (x, _) in enumerate(columns(base)):
        m = 1 << j
        while x:
            v = x.bit_length()
            if v not in pivot:
                pivot[v] = (x, m)
                break
            s, z = pivot[v]
            x ^= s
            m ^= z
        if not x:
            base.append("".join("IZ"[(m >> t) & 1] for t in range(n)))
            if len(base) == n - k:
                break
    record(n, k, 4, base, "Expurgated Johnson " + str(n))
url = "https://www.codetables.de/QECC/QECC.php?q=4&n=118&k=100"
with urlopen(url, timeout=40) as f:
    raw = f.read()
stamp = datetime.now(timezone.utc).isoformat(timespec="seconds")
R = []
for x, z in re.findall(r"\[([01 ]+)\|([01 ]+)\]", raw.decode()):
    R.append("".join(ALPHA[int(u) + 2 * int(v)] for u, v in zip(x.split(), z.split())))
record(118, 100, 5, R, "Grassl 118")
Path("data/matrix118.json").write_text(
    json.dumps(
        dict(
            url=url,
            utc=stamp,
            raw_sha256=hashlib.sha256(raw).hexdigest(),
            raw_bytes=len(raw),
        ),
        indent=2,
    )
    + "\n"
)
Path("certificates/meeting.json").write_text(json.dumps(batch, indent=2) + "\n")
