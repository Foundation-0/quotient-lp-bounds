"""One-shot archive builder for the structured lifts."""

import csv
from datetime import datetime, timezone
from pathlib import Path
from urllib.request import urlopen
from hashlib import sha256

base = Path(__file__).resolve().parent / "sources"
base.mkdir(exist_ok=True)


def pin(name, url):
    if (base / name).exists():
        return
    with urlopen(url, timeout=40) as resp:
        b = resp.read()
        date = resp.headers["Date"]
    (base / name).write_bytes(b)
    log = base / "pins.csv"
    start = not log.exists()
    with log.open("a", newline="") as f:
        writer = csv.writer(f, lineterminator="\n")
        if start:
            writer.writerow(["name", "saved_utc", "http_date", "url", "sha256", "bytes"])
        writer.writerow(
            [
                name,
                datetime.now(timezone.utc).isoformat(timespec="seconds"),
                date,
                url,
                sha256(b).hexdigest(),
                len(b),
            ]
        )
    print(name, len(b), flush=True)


if __name__ == "__main__":
    pin("Andw.html", "https://aeb.win.tue.nl/codes/Andw.html")
    pin("cohn.html", "https://spherical-codes.org/code/32/704")
    pin("704.csv", "https://spherical-codes.org/coordinates/32/704")
    pin("steiner.html", "https://web.math.pmf.unizg.hr/~krcko/results/steiner.html")
    pin("steiner.des", "https://web.math.pmf.unizg.hr/~krcko/results/steiner/2-45-5-1.des")
    for n, k in [(46, 9), (48, 10)]:
        pin(f"g{n}.html", f"https://www.codetables.de/BKLC/BKLC.php?q=2&n={n}&k={k}")
    pin(
        "steiner-old.html",
        "https://web.math.pmf.unizg.hr/~krcko/results/steiner-oldoldold.html",
    )
    for name in [
        "i33.5",
        "a34.8.5.52",
        "a38.8.5.66",
        "a38.8.5.67H",
        "a39.8.5.70H",
        "a46.8.5.101H",
        "a47.8.5.103H",
        "a48.8.5.105H",
    ]:
        pin(name, "https://aeb.win.tue.nl/codes/cwc/d8/" + name)
    for n, k in [
        (40, 10),
        (39, 9),
        (36, 8),
        (37, 8),
        (44, 10),
        (42, 8),
        (43, 9),
        (33, 10),
        (34, 9),
        (36, 10),
        (35, 8),
        (41, 9),
    ]:
        pin(f"g{n}-{k}.html", f"https://www.codetables.de/BKLC/BKLC.php?q=2&n={n}&k={k}")
