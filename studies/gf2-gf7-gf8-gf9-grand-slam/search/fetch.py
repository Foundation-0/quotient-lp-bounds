"""Fetch the whole tables into a fresh directory. Keep only CSV and raw receipts."""

import datetime, hashlib, json, re, subprocess, sys
from pathlib import Path

p = Path(sys.argv[1])
p.mkdir(exist_ok=False, parents=True)
url = "https://www.codetables.de/BKLC/index.html"
raw = subprocess.check_output(
    ["curl", "--max-time", "80", "--retry", "2", "-fsSL", url]
)
utc = datetime.datetime.now(datetime.timezone.utc).isoformat()
fields = list(map(int, re.findall(rb'type=hidden NAME="q"\s+VALUE="(\d+)"', raw)))
maxima = list(map(int, re.search(rb"1&le;n&le;([0-9,]+)", raw)[1].split(b",")))
if fields != [2, 3, 4, 5, 7, 8, 9] or maxima != [256, 243, 256, 130, 100, 130, 130]:
    raise ValueError((fields, maxima))
index = dict(
    url=url,
    utc=utc,
    bytes=len(raw),
    sha256=hashlib.sha256(raw).hexdigest(),
    lengths=dict(zip(fields, maxima, strict=True)),
)
(p / "index.json").write_text(json.dumps(index, indent=2) + "\n")
for q, N in [(7, 100), (8, 130), (9, 130), (2, 256)]:
    url = (
        f"https://www.codetables.de/BKLC/Tables_color.php?q={q}&n0=1&n1={N}&k0=1&k1={N}"
    )
    raw = subprocess.check_output(
        ["curl", "--max-time", "80", "--retry", "2", "-fsSL", url]
    )
    utc = datetime.datetime.now(datetime.timezone.utc).isoformat()
    a = [
        (int(n), int(k), int(s.split("-")[0]), int(s.split("-")[-1]))
        for n, k, s in re.findall(
            rf'BKLC.php\?q={q}&n=(\d+)&k=(\d+)">([^<]*)<', raw.decode("latin1")
        )
    ]
    b = [
        tuple(map(int, [n, k, x, y or x]))
        for n, k, x, y in re.findall(
            r'title="n=(\d+), k=(\d+)"[^>]*>(\d+)(?:-(\d+))?</A>', raw.decode("latin1")
        )
    ]
    if a != b or sorted((n, k) for n, k, x, y in a) != [
        (n, k) for n in range(1, N + 1) for k in range(1, n + 1)
    ]:
        raise ValueError((len(a), len(b)))
    csv = (
        "n,k,lo,hi\n" + "".join(",".join(map(str, t)) + "\n" for t in sorted(a))
    ).encode()
    (p / f"gf{q}.csv").write_bytes(csv)
    r = dict(
        url=url,
        utc=utc,
        q=q,
        bytes=len(raw),
        sha256=hashlib.sha256(raw).hexdigest(),
        csv_sha256=hashlib.sha256(csv).hexdigest(),
    )
    print(r, flush=True)
    with (p / "receipts.jsonl").open("a") as f:
        print(json.dumps(r), file=f)
