#!/usr/bin/env python3
"""Three fresh isolated processes per proof suite. Standard library only."""

import argparse
import ast
from hashlib import sha256
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
SUITES = ("verify_spherical_designs_exact.py", "verify_higher_spheres_sic_exact.py")
MODES = (("-I", "-B"), ("-I", "-O", "-B"), ("-I", "-B", "-W", "error"))


def check(ok, message):
    if not ok:
        raise ValueError(message)


def lint():
    for p in list(ROOT.glob("*.py")) + list((ROOT / "search").rglob("*.py")):
        tree = ast.parse(p.read_bytes(), filename=p.name)
        for node in ast.walk(tree):
            check(not isinstance(node, ast.Assert), f"logical assertion in {p.name}")
            if p.name.startswith("verify_"):
                check(
                    not isinstance(node, ast.Constant)
                    or type(node.value) not in (float, complex),
                    f"noninteger literal in {p.name}",
                )
                check(
                    not (
                        isinstance(node, ast.Call)
                        and isinstance(node.func, ast.Name)
                        and node.func.id in ("float", "complex")
                    ),
                    f"conversion in {p.name}",
                )


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument(
        "--write", action="store_true", help="refresh R4.txt after successful parity"
    )
    args = ap.parse_args()
    outputs = [b""] * len(MODES)
    for suite in SUITES:
        for i, mode in enumerate(MODES):
            print("Checking", suite, *mode, file=sys.stderr, flush=True)
            cmd = [sys.executable, *mode, suite, "--mutations"]
            run = subprocess.run(cmd, cwd=ROOT, stdout=subprocess.PIPE, check=True)
            check(run.stdout.endswith(b"\n"), "missing receipt")
            outputs[i] += run.stdout
            check(outputs[0] == outputs[i], f"parity failure in {suite}")
    lint()
    digest = sha256(outputs[0]).hexdigest()
    data = (
        outputs[0]
        + b"\n"
        + "".join(" ".join(mode) + "  " + digest + "\n" for mode in MODES).encode()
    )
    data += b"PASS  three byte-identical proof and mutation receipts\n"
    receipt = ROOT / "R4.txt"
    if args.write:
        receipt.write_bytes(data)
    check(data == receipt.read_bytes(), "archived receipt mismatch")
    sys.stdout.buffer.write(data)


if __name__ == "__main__":
    main()
