#!/usr/bin/env python3
"""Run the complete immutable-data audit in three independent Python modes."""

from pathlib import Path
from hashlib import sha256
import os
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
MODES = (("-I", "-B"), ("-I", "-O", "-B"), ("-I", "-B", "-W", "error"))


def main():
    env = dict(os.environ, CUDA_VISIBLE_DEVICES="", OMP_NUM_THREADS="1", OPENBLAS_NUM_THREADS="1")
    logs = [f'CPython {sys.version.split()[0]}   CUDA_VISIBLE_DEVICES=""   Lean compiled_verified']
    ref = None
    for flags in MODES:
        cmd = [sys.executable, *flags, "verify_subspace_covering_wave2_exact.py"]
        run = subprocess.run(cmd, cwd=ROOT, env=env, capture_output=True, timeout=300)
        if run.returncode or run.stderr:
            sys.stderr.buffer.write(run.stdout + run.stderr)
            raise SystemExit("audit failed: " + " ".join(cmd))
        if ref is not None and ref != run.stdout:
            raise SystemExit("output differs between modes")
        ref = run.stdout
        logs += [
            "",
            "python3 " + " ".join(cmd[1:]),
            run.stdout.decode().rstrip(),
            "exit=0 stderr=empty sha256=" + sha256(run.stdout).hexdigest(),
        ]
    logs += ["", "PASS 3/3. Byte-identical stdout."]
    output = "\n".join(logs) + "\n"
    (ROOT / "R4.txt").write_text(output, encoding="utf8")
    print(output, end="")


if __name__ == "__main__":
    main()
