"""Replay all archived audits without writing to the sealed project."""

from hashlib import sha256
import os
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parents[1]
env = dict(
    os.environ, CUDA_VISIBLE_DEVICES="", OMP_NUM_THREADS="1", OPENBLAS_NUM_THREADS="1"
)
for variant, flags in [
    ("base", ["-I", "-B"]),
    ("optimized", ["-I", "-O", "-B"]),
    ("warnings", ["-I", "-B", "-W", "error"]),
]:
    tasks = [
        ("verify_ternary_duals.py", f"verification/{variant}.log"),
        ("prior_art/literature/compare.py", "verification/prior.log"),
        ("audit/peel.py", "verification/mechanisms.csv"),
    ]
    tasks.extend(
        (f"audit/check_{name}.py", f"audit/{name}.log")
        for name in ("gauss", "fourier", "extra")
    )
    for program, output in tasks:
        result = subprocess.run(
            [sys.executable, *flags, program],
            cwd=root,
            env=env,
            stdout=subprocess.PIPE,
            check=True,
        )
        if result.stdout != (root / output).read_bytes():
            raise ValueError("replay mismatch " + program)
        if program.startswith("verify"):
            print(" ".join(flags), sha256(result.stdout).hexdigest(), flush=True)
    print(variant, "six checks PASS", flush=True)
