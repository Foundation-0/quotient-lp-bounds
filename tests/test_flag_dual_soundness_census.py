"""Unit, R5 adversarial binding-tamper, and parser-cap must-fail tests for flag_dual_soundness_census.

Pure Python 3 stdlib, zero bare asserts, runs cleanly under -I -B, -I -O -B, and -I -B -W error.
"""
from __future__ import annotations

from fractions import Fraction
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parent.parent
STUDY_DIR = ROOT.joinpath("studies", "flag_dual_soundness_census")
if str(STUDY_DIR) not in sys.path:
    sys.path.insert(0, str(STUDY_DIR))

import check_flag_dual_axioms as ax
import verify_flag_dual_census as v


def _tamper(indices: dict[int, str], inserts: dict[int, list[str]] | None = None) -> str:
    base = v.make_sample_dual_text().split()
    for idx, tok in indices.items():
        base[idx] = tok
    if inserts:
        out: list[str] = []
        for i, tok in enumerate(base):
            out.append(tok)
            if i in inserts:
                out.extend(inserts[i])
        base = out
    return " ".join(base)


class TestFlagDualSoundnessCensus(unittest.TestCase):
    def test_01_sample_dual_and_three_mode_parity(self) -> None:
        res = v.verify_dual_text(v.make_sample_dual_text())
        self.assertEqual(res["theorem"], "SAMPLE_DUAL_GAP")
        self.assertEqual(res["dd_blocks"], 1)
        self.assertEqual(res["ldlt_blocks"], 1)
        self.assertEqual(res["gap"], Fraction(3, 4))
        self.assertEqual(res["sos_slack"], Fraction(9, 4))
        self.assertGreater(res["gap"], Fraction(0))

        outputs = []
        for flags in (["-I", "-B"], ["-I", "-O", "-B"], ["-I", "-B", "-W", "error"]):
            env = dict(os.environ)
            env["PYTHONDONTWRITEBYTECODE"] = "1"
            proc = subprocess.run(
                [sys.executable, *flags, str(STUDY_DIR / "verify_flag_dual_census.py"), "--check"],
                env=env,
                capture_output=True,
                text=True,
                check=True,
            )
            outputs.append(proc.stdout)
        self.assertEqual(outputs[0], outputs[1])
        self.assertEqual(outputs[0], outputs[2])
        parsed = json.loads(outputs[0])
        self.assertTrue(parsed["overall_pass"])
        self.assertEqual(parsed["sample_gap_exact"], "3/4")
        self.assertEqual(parsed["sos_slack_exact"], "9/4")

    def test_02_adversarial_must_fail_controls(self) -> None:
        base = v.make_sample_dual_text().split()

        with self.assertRaises(ValueError):
            v.verify_dual_text("RAMSEY_DUAL_V2\r\n")
        with self.assertRaises(ValueError):
            v.verify_dual_text("")

        bad_magic = list(base)
        bad_magic[0] = "BAD_MAGIC"
        with self.assertRaises(ValueError):
            v.verify_dual_text(" ".join(bad_magic))

        bad_neg_y = list(base)
        bad_neg_y[27] = "-1"
        with self.assertRaisesRegex(ValueError, "NEG_Y_LE"):
            v.verify_dual_text(" ".join(bad_neg_y))

        bad_bounds = list(base)
        bad_bounds[7] = "5"
        with self.assertRaisesRegex(ValueError, "BAD_BOUNDS"):
            v.verify_dual_text(" ".join(bad_bounds))

        bad_gap = list(base)
        bad_gap[16] = "-10"
        with self.assertRaisesRegex(ValueError, "NONPOS_GAP"):
            v.verify_dual_text(" ".join(bad_gap))

        with self.assertRaisesRegex(ValueError, "TRAILING"):
            v.verify_dual_text(" ".join(base + ["EXTRA"]))

    def test_03_r5_objective_slack_binding_tamper_must_fail(self) -> None:
        """Domain-valid forgeries: PSD block certificates still verify, but the
        recomputed SOS expansion no longer matches the claimed SDP_SUM objective
        data. Every one of these MUST FAIL (the pre-fix verifier accepted them)."""
        v.verify_dual_text(v.make_sample_dual_text())

        with self.assertRaisesRegex(ValueError, "SDP_BINDING_MISMATCH:const"):
            v.verify_dual_text(_tamper({34: "2", 35: "1"}))

        with self.assertRaisesRegex(ValueError, "SDP_BINDING_MISMATCH:const"):
            v.verify_dual_text(_tamper({34: "100", 35: "1"}))

        with self.assertRaisesRegex(ValueError, r"SDP_BINDING_MISMATCH:var:0"):
            v.verify_dual_text(_tamper({36: "1"}, {36: ["0", "1", "2"]}))

        with self.assertRaisesRegex(ValueError, "SDP_BINDING_MISMATCH:const"):
            v.verify_dual_text(_tamper({43: "1", 44: "1"}))

        with self.assertRaisesRegex(ValueError, "SDP_BINDING_MISMATCH:const"):
            v.verify_dual_text(_tamper({49: "5"}))

        with self.assertRaisesRegex(ValueError, "SOS_NONAFFINE_RESIDUE"):
            v.verify_dual_text(_tamper({45: "1"}, {45: ["0"]}))

        with self.assertRaisesRegex(ValueError, "SDP_BINDING_MISMATCH:const"):
            v.verify_dual_text(_tamper({60: "1", 61: "2"}))

    def test_04_r5_parser_upper_bound_controls(self) -> None:
        with self.assertRaisesRegex(ValueError, "BAD_BITS"):
            v.verify_dual_text(_tamper({42: "1025"}))
        with self.assertRaisesRegex(ValueError, "BAD_BITS"):
            v.verify_dual_text(_tamper({42: "-2"}))
        with self.assertRaisesRegex(ValueError, "BAD_BLK_DIM"):
            v.verify_dual_text(_tamper({40: "257"}))
        with self.assertRaisesRegex(ValueError, "BAD_BLK_DIM"):
            v.verify_dual_text(_tamper({40: "0"}))
        with self.assertRaisesRegex(ValueError, "BAD_EQ_NNZ"):
            v.verify_dual_text(_tamper({20: "3"}))
        with self.assertRaisesRegex(ValueError, "BAD_LE_NNZ"):
            v.verify_dual_text(_tamper({29: "3"}))
        with self.assertRaisesRegex(ValueError, "BAD_SDP_NNZ"):
            v.verify_dual_text(_tamper({36: "3"}))
        with self.assertRaisesRegex(ValueError, "BAD_NVARS"):
            v.verify_dual_text(_tamper({2: "4097"}))
        with self.assertRaisesRegex(ValueError, "BAD_MONOMIAL_DEG"):
            v.verify_dual_text(_tamper({45: "9"}))
        with self.assertRaisesRegex(ValueError, "BAD_MONOMIAL_VAR"):
            v.verify_dual_text(_tamper({45: "1"}, {45: ["2"]}))
        with self.assertRaisesRegex(ValueError, "INT_TOO_LONG"):
            v.verify_dual_text(_tamper({16: "9" * 1025}))

    def test_05_axiom_allowlist_parser_and_enforcement(self) -> None:
        clean = "\n".join(
            f"'{name}' depends on axioms: [propext, Quot.sound]" for name in ax.EXPECTED_THEOREMS
        )
        profiles = ax.parse_axiom_output(clean)
        self.assertEqual(len(profiles), len(ax.EXPECTED_THEOREMS))
        ax.enforce_allowlist(profiles)

        no_axioms = "'FlagDual.DualSoundness.sumTo_nonneg' does not depend on any axioms"
        self.assertEqual(ax.parse_axiom_output(no_axioms), {"FlagDual.DualSoundness.sumTo_nonneg": frozenset()})

        for forbidden in ("Classical.choice", "sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"):
            bad = clean.replace(
                f"'{ax.EXPECTED_THEOREMS[1]}' depends on axioms: [propext, Quot.sound]",
                f"'{ax.EXPECTED_THEOREMS[1]}' depends on axioms: [propext, Quot.sound, {forbidden}]",
            )
            with self.assertRaisesRegex(ValueError, "FORBIDDEN_AXIOM"):
                ax.enforce_allowlist(ax.parse_axiom_output(bad))

        missing = "\n".join(
            f"'{name}' depends on axioms: [propext]" for name in ax.EXPECTED_THEOREMS[1:]
        )
        with self.assertRaisesRegex(ValueError, "MISSING_THEOREM_AXIOMS"):
            ax.enforce_allowlist(ax.parse_axiom_output(missing))

        with self.assertRaisesRegex(ValueError, "DUPLICATE_AXIOM_PROFILE"):
            ax.parse_axiom_output(clean + "\n" + clean.splitlines()[0])

        with patch.object(ax.shutil, "which", return_value=None):
            with self.assertRaisesRegex(RuntimeError, "LAKE_NOT_IN_PATH"):
                ax.check_lean_axioms()

    @unittest.skipIf(shutil.which("lake") is None, "lake not in PATH")
    def test_06_axiom_checker_isolated_build_integration(self) -> None:
        env = dict(os.environ)
        env["PYTHONDONTWRITEBYTECODE"] = "1"
        with tempfile.TemporaryDirectory(prefix="flag_dual_lean_") as tmp:
            build_dir = Path(tmp) / "lean"
            shutil.copytree(STUDY_DIR / "lean", build_dir, ignore=shutil.ignore_patterns(".lake"))
            proc = subprocess.run(
                ["lake", "build"], cwd=str(build_dir), env=env, capture_output=True, text=True, timeout=240, check=False
            )
            self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
            outputs = []
            for flags in (["-I", "-B"], ["-I", "-O", "-B"], ["-I", "-B", "-W", "error"]):
                run = subprocess.run(
                    [sys.executable, *flags, str(STUDY_DIR / "check_flag_dual_axioms.py"), "--lean-dir", str(build_dir)],
                    env=env,
                    capture_output=True,
                    text=True,
                    timeout=240,
                    check=False,
                )
                self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
                outputs.append(run.stdout)
            self.assertEqual(outputs[0], outputs[1])
            self.assertEqual(outputs[0], outputs[2])
            parsed = json.loads(outputs[0])
            self.assertTrue(parsed["overall_pass"])
            self.assertTrue(parsed["lean_checked"])
            self.assertEqual(parsed["theorems_checked"], len(ax.EXPECTED_THEOREMS))
            self.assertEqual(parsed["classical_choice"], 0)
            self.assertEqual(parsed["sorry_ax"], 0)


if __name__ == "__main__":
    unittest.main()
