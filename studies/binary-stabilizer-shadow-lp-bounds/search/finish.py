"""Additional local tests and upper certificates to pair with the constructions."""

from pathlib import Path
import sys, json
from cone import D, impurity, holes, sep
from hunt import local
from expand import cut, pure

out = json.loads(Path(sys.argv[1]).read_text())
# Two more exclusions of anomalous table cells are weaker than the archive.
out = [obj for obj in out if tuple(obj[:2]) not in {(252, 36), (113, 40)}]
for n, r, d in [(84, 17, 6), (240, 20, 6)]:
    X = holes(n, r, d, list(range(d, n + 1, 2)))
    E = [
        ["local", n, 0, local(n, r, d, "E", None, X, n)],
        ["end", sep(n, r, d, X[:-1], "E")],
    ]
    M = pure(n, r, d, "M")
    out.append([n, r, d, impurity(n, r, d), E, M])
out.sort(key=lambda u: u[:3])
Path("certificates/frontier.json").write_text(
    json.dumps(out, separators=(",", ":")) + "\n"
)
upper = []
for a in json.loads(Path("construction/codes.json").read_text()):
    n, k, d = (a[s] for s in ("n", "k", "d"))
    if d != D[n, k][1]:
        continue
    v = cut(n, n - k, d + 1, list(range(1, n + 1)), "G", None)
    if v:
        upper.append([n, k, d + 1, v])
    else:
        print("miss", n, k, d)
Path("certificates/matches.json").write_text(
    json.dumps(upper, separators=(",", ":")) + "\n"
)
print(len(out), len(upper))
