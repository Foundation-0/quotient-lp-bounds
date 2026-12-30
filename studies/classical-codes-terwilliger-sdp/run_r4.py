"""Check isolation, optimization and warnings parity in separate working trees."""

import json
import os
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
from shutil import copyfile, copytree
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
MODES = [("-I", "-B"), ("-I", "-O", "-B"), ("-I", "-B", "-W", "error")]
TASKS = {
    "verify_classical_terwilliger.py": "verification_report.json",
    "independent_recheck.py": "independent_recheck_report.json",
    "mutate_classical_terwilliger.py": "mutation_report.json",
}


def need(ok, reason):
    if not ok:
        raise RuntimeError(reason)


def run_in(directory, mode, script):
    env = dict(os.environ, CUDA_VISIBLE_DEVICES="", PYTHONDONTWRITEBYTECODE="1", LC_ALL="C")
    p = subprocess.run(
        [sys.executable, *mode, script], env=env, check=False, capture_output=True, cwd=directory
    )
    need(p.returncode == 0 and not p.stderr, (script, mode, p.returncode, p.stderr[:2000]))
    report = (directory / TASKS[script]).read_bytes()
    entry = dict(
        mode=list(mode),
        script=script,
        exit=p.returncode,
        stderr_bytes=len(p.stderr),
        stdout=p.stdout.decode("ascii"),
        stdout_sha256=sha256(p.stdout).hexdigest(),
        report_sha256=sha256(report).hexdigest(),
    )
    return entry, p.stdout, report


def main():
    need(
        not (ROOT / "certificates").is_symlink() and not (ROOT / "manifest.json").is_symlink(),
        "symlink in release",
    )
    with TemporaryDirectory() as base:
        with ThreadPoolExecutor(max_workers=9) as pool:
            jobs = []
            for i, mode in enumerate(MODES):
                directory = Path(base) / str(i)
                copytree(ROOT / "certificates", directory / "certificates", symlinks=True)
                for item in [*TASKS, "manifest.json"]:
                    copyfile(ROOT / item, directory / item)
                for script in TASKS:
                    jobs.append(pool.submit(run_in, directory, mode, script))
            results = [j.result() for j in jobs]
    output = {}
    for script, name in TASKS.items():
        group = [(stdout, data) for entry, stdout, data in results if entry["script"] == script]
        need(len(group) == 3 and len(set(group)) == 1, "mode discrepancy for " + script)
        output[name] = group[0][1]
    audit, other, mutations = [json.loads(data) for data in output.values()]
    need(
        audit["manifest"]
        == other["manifest"]
        == sha256((ROOT / "manifest.json").read_bytes()).hexdigest(),
        "manifest mismatch",
    )
    need(
        audit["verified"]
        == other["verified"]
        == len(audit["certificates"])
        == len(other["certificates"]),
        "missing proof",
    )
    fields = "id lp bound upper blocks pivots positive primal_rank orbits minimum".split()
    for x, y in zip(audit["certificates"], other["certificates"]):
        need(all(x[k] == y[k] for k in fields), "audit discrepancy " + x["id"])
        need(y["witness_size"] == (x["upper"] if x["witness"] else 0), "witness discrepancy")
    need(mutations["total"] == mutations["killed"] >= 200 and mutations["survivors"] == [], "survivor")
    for name, data in output.items():
        (ROOT / name).write_bytes(data)
    summary = dict(
        verified=audit["verified"],
        mutations=mutations["total"],
        matched_fields=fields,
        identical_stdout=True,
        identical_reports=True,
        runs=[r[0] for r in results],
        python=sys.version.split()[0],
        manifest=audit["manifest"],
    )
    (ROOT / "R4.json").write_text(
        json.dumps(summary, indent=2, sort_keys=True) + "\n", encoding="ascii"
    )
    print("R4 passed all nine executions, zero stderr, identical outputs in all modes")


if __name__ == "__main__":
    main()
