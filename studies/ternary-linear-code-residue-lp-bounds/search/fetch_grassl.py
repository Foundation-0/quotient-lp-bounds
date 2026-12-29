"""Refresh into a fresh directory to avoid changing an archived receipt."""

import datetime, hashlib, json, pathlib, sys, subprocess

p = pathlib.Path(sys.argv[1])
p.mkdir(exist_ok=False, parents=True)
base = "https://www.codetables.de/"
for name, path in [
    ("index", "BKLC/index.html"),
    ("updates", "updates.html"),
    ("gf3", "BKLC/Tables_color.php?q=3&n0=1&n1=243&k0=1&k1=243"),
]:
    url = base + path
    f = p / (name + ".html")
    subprocess.run(
        [
            "curl",
            "--max-time",
            "70",
            "-fsSL",
            "-D",
            str(p / (name + ".headers")),
            url,
            "-o",
            str(f),
        ],
        check=True,
    )
    data = f.read_bytes()
    info = dict(
        file=f.name,
        url=url,
        utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),
        bytes=len(data),
        sha256=hashlib.sha256(data).hexdigest(),
    )
    print(info, flush=True)
    with (p / "receipts.jsonl").open("a") as out:
        print(json.dumps(info), file=out)
