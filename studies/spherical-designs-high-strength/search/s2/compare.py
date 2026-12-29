"""Fetch references. This script is independent of offline verification."""

from pathlib import Path
import re, hashlib, subprocess, datetime, csv, concurrent.futures

w = "https://web.maths.unsw.edu.au/~rsw/Sphere/EffSphDes/"
url = dict(
    ss=w + "ss.html",
    sf=w + "sf.html",
    graef="https://www-user.tu-chemnitz.de/~potts/workgroup/graef/quadrature/index.php.en",
    hardin="https://neilsloane.com/sphdesigns/index.html",
    chen="https://www.polyu.edu.hk/ama/staff/xjchen/sphdesigns.html",
    cfl="https://www.polyu.edu.hk/ama/staff/xjchen/Chen-Frommer-Lang.pdf",
    bannai="https://www.math.unipd.it/~alvise/PHD_2024/LEZIONI/SPHERE/PDF_SPHERE/BANNAI%20Survey.pdf",
    brv="https://arxiv.org/abs/1009.4407",
    womersley="https://arxiv.org/abs/1709.01624",
    atlas="https://wkusner.github.io/atlas/spherical-designs/",
    cw2018="https://www.polyu.edu.hk/ama/staff/xjchen/Chen_Rob2018.pdf",
    an="https://ira.lib.polyu.edu.hk/bitstream/10397/6097/1/An_Spherical_Designs_Two-Sphere.pdf",
)


def fetch(k):
    raw = subprocess.check_output(
        [
            "curl",
            "--retry",
            "2",
            "--retry-all-errors",
            "--max-time",
            "45",
            "-fsSL",
            url[k],
        ]
    )
    return (
        k,
        url[k],
        datetime.datetime.now(datetime.timezone.utc).isoformat(timespec="seconds"),
        hashlib.sha256(raw).hexdigest(),
    ), raw


def main():
    outdir = Path("work/tables")
    outdir.mkdir(parents=True, exist_ok=True)
    with concurrent.futures.ThreadPoolExecutor(5) as pool:
        records = list(pool.map(fetch, url))
    with open(outdir / "s2_retrieval.csv", "w") as f:
        out = csv.writer(f, lineterminator="\n")
        out.writerow(("key", "URL", "retrieved_utc", "sha256"))
        for record, raw in records:
            out.writerow(record)
    tables = []
    for (k, *_), raw in records[:3]:
        pattern = (
            k + r"(\d{3})\.(\d{5})" if k != "graef" else r"S2designs/N(\d+)_M(\d+)"
        )
        table = {}
        for t, n in re.findall(pattern, raw.decode("latin1")):
            t, n = int(t), int(n)
            table[t] = min(n, table.get(t, n))
        tables.append(table)
    with open(outdir / "s2_tables.csv", "w") as f:
        out = csv.writer(f, lineterminator="\n")
        out.writerow(("t", "ss", "sf", "graef", "best_at_least_t", "triangular"))
        for t in range(1, 181):
            out.writerow(
                [t]
                + [tab.get(t, "") for tab in tables]
                + [
                    min(v for tab in tables for s, v in tab.items() if s >= t),
                    t * (t + 1) // 2,
                ]
            )


if __name__ == "__main__":
    main()
