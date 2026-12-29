"""Fetch the qubit triangle into memory. Output new CSV and receipt in a fresh directory."""

import hashlib, re, sys, json
from pathlib import Path
from datetime import datetime, timezone
from urllib.request import urlopen

URL = "https://www.codetables.de/QECC/Tables_color.php?q=4&n0=1&n1=256&k0=0&k1=256"


def save(out, raw, utc):
    cells = re.findall(rb'QECC.php\?q=4&n=(\d+)&k=(\d+)">(\d+)(?:-(\d+))?</A>', raw)
    check = re.findall(rb'title="n=(\d+), k=(\d+)"[^>]*>(\d+)(?:-(\d+))?</A>', raw)
    if cells != check or [(int(a), int(b)) for a, b, *_ in cells] != [
        (n, k) for n in range(1, 257) for k in range(n + 1)
    ]:
        raise ValueError("table layout")
    csv = b"n,k,lo,hi\n" + b"".join(
        b",".join([a, b, c, d or c]) + b"\n" for a, b, c, d in cells
    )
    receipt = dict(
        url=URL,
        utc=utc,
        raw_bytes=len(raw),
        raw_sha256=hashlib.sha256(raw).hexdigest(),
        csv_sha256=hashlib.sha256(csv).hexdigest(),
        cells=len(cells),
    )
    out.mkdir(parents=True, exist_ok=True)
    with (out / "grassl.csv").open("xb") as f:
        f.write(csv)
    with (out / "receipt.json").open("x") as f:
        f.write(json.dumps(receipt, indent=2) + "\n")


if __name__ == "__main__":
    with urlopen(URL, timeout=120) as f:
        raw = f.read()
    save(
        Path(sys.argv[1]), raw, datetime.now(timezone.utc).isoformat(timespec="seconds")
    )
