"""Unit and adversarial must-fail tests for flag_dual_soundness_census."""
from __future__ import annotations

from fractions import Fraction
import json
import os
from pathlib import Path
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parent.parent
STUDY_DIR = ROOT.joinpath("studies", "flag_dual_soundness_census")
if str(STUDY_DIR) not in sys.path:
    sys.path.insert(0, str(STUDY_DIR))

import verify_flag_dual_census as v


class TestFlagDualSoundnessCensus(unittest.TestCase):
    def test_01_sample_dual_and_three_mode_parity(self) -> None:
        res = v.verify_dual_text(v.make_sample_dual_text())
        self.assertEqual(res["theorem"], "SAMPLE_DUAL_GAP")
        self.assertEqual(res["dd_blocks"], 1)
        self.assertEqual(res["ldlt_blocks"], 1)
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

    def test_02_adversarial_must_fail_controls(self) -> None:
        base = v.make_sample_dual_text().split()

        with self.assertRaises(ValueError):
            v.verify_dual_text("RAMSEY_DUAL_V1\r\n")
        with self.assertRaises(ValueError):
            v.verify_dual_text("")

        bad_magic = list(base)
        bad_magic[0] = "BAD_MAGIC"
        with self.assertRaises(ValueError):
            v.verify_dual_text(" ".join(bad_magic))

        bad_neg_y = list(base)
        bad_neg_y[27] = "-1"
        with self.assertRaises(ValueError):
            v.verify_dual_text(" ".join(bad_neg_y))

        bad_bounds = list(base)
        bad_bounds[7] = "5"
        with self.assertRaises(ValueError):
            v.verify_dual_text(" ".join(bad_bounds))

        bad_gap = list(base)
        bad_gap[16] = "-10"
        with self.assertRaises(ValueError):
            v.verify_dual_text(" ".join(bad_gap))

        with self.assertRaises(ValueError):
            v.verify_dual_text(" ".join(base + ["EXTRA"]))


if __name__ == "__main__":
    unittest.main()
