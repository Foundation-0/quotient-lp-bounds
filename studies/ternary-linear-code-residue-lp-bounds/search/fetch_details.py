import sys, subprocess, datetime, hashlib, json, pathlib, time

folder = pathlib.Path(sys.argv[1])
folder.mkdir(exist_ok=False, parents=True)
for n, k in [
    (57, 6),
    (79, 5),
    (99, 7),
    (108, 7),
    (111, 7),
    (57, 7),
    (79, 6),
    (99, 8),
    (108, 8),
    (111, 8),
    (31, 24),
]:
    url = f"https://www.codetables.de/BKLC/BKLC.php?q=3&n={n}&k={k}"
    f = folder / f"{n}_{k}.html"
    subprocess.run(
        [
            "curl",
            "--max-time",
            "35",
            "-fsSL",
            "-D",
            str(f.with_suffix(".headers")),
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
    with (folder / "receipts.jsonl").open("a") as out:
        print(json.dumps(info), file=out)
    time.sleep(0.3)
