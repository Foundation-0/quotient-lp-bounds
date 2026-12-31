"""Run the portfolio with up to three single-threaded field jobs in parallel."""

import concurrent.futures, subprocess, sys
from pathlib import Path


def run(module, *args):
    subprocess.run([sys.executable, "-B", module, *map(str, args)], check=True)


def field(q):
    if not (work / f"base{q}.jsonl").exists():
        run("search/lp.py", q, work)
    for name in ("layers", "repair", "pencil", "deep"):
        run(f"search/{name}.py", q, work)
    if q == 5:
        run("prior_art/five/qr.py", work / "base5.jsonl", work / "qr.jsonl")


if __name__ == "__main__":
    work = Path(sys.argv[1])
    work.mkdir(parents=True, exist_ok=True)
    with concurrent.futures.ThreadPoolExecutor(3) as pool:
        list(pool.map(field, (2, 4, 5)))
    run("search/assemble.py", work, work / "results")
    changed = []
    for f in sorted((work / "results").iterdir()):
        identical = f.read_bytes() == (Path("certificates") / f.name).read_bytes()
        print(f.name, "matches" if identical else "changed")
        if not identical:
            changed.append(f.name)
    if changed:
        raise SystemExit("Different solver output in " + ", ".join(changed))
