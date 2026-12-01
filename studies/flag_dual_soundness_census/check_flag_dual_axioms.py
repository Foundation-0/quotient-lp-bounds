#!/usr/bin/env python3
"""Strict axiom-allowlist guard for the FlagDual Lean 4.36.0 library.

Runs `lake env lean VerifyAxioms.lean` and machine-enforces that EVERY expected
exported theorem depends only on the allowlist {propext, Quot.sound} (zero
Classical.choice, zero sorryAx). Fails closed when `lake` is absent from PATH,
when an expected theorem is missing from the output, or when any axiom outside
the allowlist appears. Pure stdlib, zero floats, zero bare asserts.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
LEAN_DIR = HERE / "lean"
ALLOWED_AXIOMS = frozenset({"propext", "Quot.sound"})
EXPECTED_THEOREMS = (
    "FlagDual.DualSoundness.sumTo_nonneg",
    "FlagDual.DualSoundness.theorem3_sos_dual_bound",
    "FlagDual.DualSoundness.theorem3_farkas_infeasible",
    "FlagDual.DualSoundness.theorem3_negative_slack_obstruction",
    "FlagDual.DualSoundness.nonvacuity_theorem3_dual",
    "FlagDual.CensusBoundary.theorem4_conditional_ramsey_bound",
    "FlagDual.CensusBoundary.theorem4_census_boundary_obstruction",
    "FlagDual.CensusBoundary.nonvacuity_theorem4_census",
)

_AXIOM_LINE_RE = re.compile(
    r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)\s*$"
)


def parse_axiom_output(text: str) -> dict[str, frozenset[str]]:
    """Parse `#print axioms` output into theorem -> axiom-set profiles."""
    profiles: dict[str, frozenset[str]] = {}
    for ln in text.splitlines():
        m = _AXIOM_LINE_RE.match(ln.strip())
        if m is None:
            continue
        name = m.group(1)
        axioms = frozenset(a.strip() for a in (m.group(2) or "").split(",") if a.strip())
        if name in profiles:
            raise ValueError(f"DUPLICATE_AXIOM_PROFILE:{name}")
        profiles[name] = axioms
    return profiles


def enforce_allowlist(profiles: dict[str, frozenset[str]]) -> None:
    """Require every expected theorem present and every axiom in the allowlist."""
    for name in EXPECTED_THEOREMS:
        if name not in profiles:
            raise ValueError(f"MISSING_THEOREM_AXIOMS:{name}")
    for name, axioms in profiles.items():
        for ax in sorted(axioms):
            if ax not in ALLOWED_AXIOMS:
                raise ValueError(f"FORBIDDEN_AXIOM:{name}:{ax}")


def check_lean_axioms(lean_dir: Path | None = None) -> dict[str, object]:
    """Fail-closed strict allowlist check via `lake env lean VerifyAxioms.lean`."""
    lake_bin = shutil.which("lake")
    if lake_bin is None:
        raise RuntimeError("LAKE_NOT_IN_PATH: cannot verify Lean axiom allowlist")
    target = LEAN_DIR if lean_dir is None else lean_dir
    proc = subprocess.run(
        [lake_bin, "env", "lean", "VerifyAxioms.lean"],
        cwd=str(target),
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"LEAN_AXIOM_CHECK_FAILED: {proc.stderr or proc.stdout}")
    profiles = parse_axiom_output(proc.stdout + "\n" + proc.stderr)
    enforce_allowlist(profiles)
    observed: set[str] = set()
    for name in EXPECTED_THEOREMS:
        observed.update(profiles[name])
    return {
        "lean_checked": True,
        "theorems_checked": len(EXPECTED_THEOREMS),
        "allowed_axioms": sorted(ALLOWED_AXIOMS),
        "observed_axioms": sorted(observed),
        "classical_choice": 0,
        "sorry_ax": 0,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Strict FlagDual axiom-allowlist guard")
    parser.add_argument("--lean-dir", type=Path, default=None, help="Lean project directory (default: ./lean)")
    args = parser.parse_args(argv)
    try:
        info = check_lean_axioms(lean_dir=args.lean_dir)
    except (RuntimeError, ValueError) as exc:
        print(json.dumps({"study": "flag_dual_soundness_census", "overall_pass": False, "error": str(exc)}, indent=2, sort_keys=True))
        return 1
    receipt = {"study": "flag_dual_soundness_census", "overall_pass": True}
    receipt.update(info)
    print(json.dumps(receipt, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
