"""Seal or check the nine-file spherical-code verification bundle."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import stat
import subprocess
import sys
import tempfile


RECEIPT = "BUNDLE_RECEIPT.json"
MANIFEST = "SHA256SUMS.txt"
AUDIT = "mutate_spherical_tightenings.py"
PAYLOAD = ("CERTIFICATES.json", "MANUSCRIPT.md", "README.md", "independent_oracle.py",
           AUDIT, "verify_bundle.py", "verify_spherical_tightenings.py")
INVENTORY = tuple(sorted((*PAYLOAD, RECEIPT, MANIFEST)))


class BundleError(Exception):
    pass


def require(condition, message):
    if not condition:
        raise BundleError(message)


def reject_float(token):
    raise BundleError("float in engine output")


def safe_paths(path):
    absolute = Path(os.path.abspath(path))
    current = Path(absolute.anchor)
    for part in absolute.parts[1:]:
        current = current.joinpath(part)
        require(not stat.S_ISLNK(os.lstat(current).st_mode), "root path contains a symlink")
    require(stat.S_ISDIR(os.lstat(absolute).st_mode), "root must be a directory")
    root = absolute.resolve()
    for name in ("TMPDIR", "TEMP", "TMP"):
        value = os.getenv(name)
        if value:
            require(not Path(value).resolve().is_relative_to(root), "temporary directory inside root")
    temp = Path(tempfile.gettempdir()).resolve()
    require(not temp.is_relative_to(root), "temporary directory inside root")
    return root, temp


def read_inventory(root, sealing=False):
    actual = {entry.name for entry in root.iterdir()}
    require(set(PAYLOAD) <= actual <= set(INVENTORY), "bundle file inventory")
    require(sealing or actual == set(INVENTORY), "sealed file inventory")
    contents = {}
    for name in sorted(actual):
        file = root.joinpath(name)
        require(stat.S_ISREG(os.lstat(file).st_mode), "not a regular file " + name)
        contents[name] = file.read_bytes()
        require(b"\r" not in contents[name], "carriage return in " + name)
        require(contents[name].endswith(b"\n"), "missing final newline in " + name)
    return contents


def manifest(contents):
    return "".join(hashlib.sha256(contents[name]).hexdigest() + "  " + name + "\n"
                   for name in INVENTORY if name != MANIFEST).encode("ascii")


def audit_read_only(contents, temp):
    with tempfile.TemporaryDirectory(dir=temp, prefix="sphere-readonly-") as scratch:
        stage = Path(scratch)
        for name, content in contents.items():
            file = stage.joinpath(name)
            file.write_bytes(content)
            file.chmod(0o444)
        stage.chmod(0o555)
        try:
            require(stat.S_IMODE(os.lstat(stage).st_mode) == 0o555
                    and all(stat.S_IMODE(os.lstat(stage.joinpath(name)).st_mode) == 0o444
                            for name in contents), "read-only permissions")
            command = [sys.executable, "-I", "-B", *["-O"]*sys.flags.optimize,
                       *["-W" + option for option in sys.warnoptions],
                       str(stage.joinpath(AUDIT)), "--root", str(stage)]
            process = subprocess.run(command, cwd=stage, capture_output=True, check=False, timeout=300)
            require(process.returncode == 0 and not process.stderr, "mathematical audit failed "
                    + repr(process.stdout[:800] + process.stderr[:800]))
            require(read_inventory(stage, sealing=True) == contents, "read-only execution changed files")
        finally:
            stage.chmod(0o700)
    return json.loads(process.stdout, parse_float=reject_float)


def receipt(audit):
    counts = ("semantic_pairs", "semantic_mutants", "certificate_mutants",
              "certificate_rejections", "crash_controls", "crash_as_kill",
              "ast_scanned", "ast_controls", "symlink_controls")
    require(set(audit) == {*counts, "proofs"}
            and audit["semantic_pairs"] >= 12
            and audit["semantic_mutants"] == 2*audit["semantic_pairs"]
            and audit["certificate_mutants"] >= 8
            and audit["certificate_rejections"] == 2*audit["certificate_mutants"]
            and audit["crash_controls"] >= 12 and audit["crash_as_kill"] == 0
            and audit["ast_scanned"] == 4 and audit["ast_controls"] >= 18
            and audit["symlink_controls"] >= 8,
            "audit coverage")
    require(len(audit["proofs"]["cases"]) == 11
            and audit["proofs"]["cap"]["max_neighbors"] == 15, "proof coverage")
    obj = dict(format=1, files=list(INVENTORY), read_only=dict(files="0444", directory="0555"),
               **audit)
    return (json.dumps(obj, sort_keys=True, indent=2, ensure_ascii=True) + "\n").encode("ascii")


def install(root, name, payload):
    handle, scratch = tempfile.mkstemp(dir=root, prefix=".seal-")
    try:
        with os.fdopen(handle, "wb") as output:
            output.write(payload)
        Path(scratch).chmod(0o644)
        os.replace(scratch, root.joinpath(name))
    finally:
        Path(scratch).unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--write", action="store_true", help="recompute the receipt and manifest")
    action.add_argument("--check", action="store_true", help="verify the sealed bundle without writes")
    parser.add_argument("--root", type=Path, default=Path(__file__).parent)
    args = parser.parse_args()
    try:
        require(sys.version_info >= (3, 10) and os.name == "posix", "unsupported platform")
        root, temp = safe_paths(args.root)
        contents = read_inventory(root, sealing=args.write)
        if args.check:
            require(contents[MANIFEST] == manifest(contents), "SHA-256 manifest mismatch")
        result = audit_read_only(contents, temp)
        new_receipt = receipt(result)
        require(read_inventory(root, sealing=args.write) == contents, "bundle changed during verification")
        if args.write:
            contents[RECEIPT] = new_receipt
            contents[MANIFEST] = manifest(contents)
            install(root, RECEIPT, contents[RECEIPT])
            install(root, MANIFEST, contents[MANIFEST])
            require(read_inventory(root) == contents, "seal readback")
        else:
            require(contents[RECEIPT] == new_receipt, "verification receipt mismatch")
    except (BundleError, OSError, ValueError, subprocess.TimeoutExpired) as exc:
        print("REJECT bundle", exc)
        return 1
    print("PASS 11 strict LP separations and 11 three-point certificates")
    print("PASS dimension 5 cap, at most 15 neighbors at radial square 3/16")
    print("PASS", result["semantic_mutants"], "source mutants,", result["certificate_mutants"],
          "certificate mutants in both engines,", result["crash_controls"], "crash controls,",
          result["crash_as_kill"], "crashes counted as rejections")
    print("PASS", result["ast_scanned"], "exactness scans,", result["ast_controls"],
          "scanner controls,", result["symlink_controls"],
          "symlink path controls, read-only replay, 8/8 SHA-256")
    return 0


if __name__ == "__main__":
    sys.exit(main())
