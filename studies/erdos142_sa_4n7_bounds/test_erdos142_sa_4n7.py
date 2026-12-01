"""Unit tests, independent dual oracle parity, and must-fail controls for Erdos #142 SA-1."""

from __future__ import annotations

import contextlib
import io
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

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import verify_erdos142_sa as mod
from verify_erdos142_sa import (
    check_zero_floats,
    exact_r3_exhaustive,
    verify_3ap_free_subset,
    verify_sa1_dual_certificate,
)


def _oracle_constraint_row(N: int, tag: list[object]) -> tuple[dict[int, int], dict[tuple[int, int], int], int]:
    kind = tag[0]
    x_terms: dict[int, int] = {}
    y_terms: dict[tuple[int, int], int] = {}

    def inc_x(u: int, c: int) -> None:
        x_terms[u] = x_terms.get(u, 0) + c

    def inc_y(u: int, v: int, c: int) -> None:
        if u == v:
            inc_x(u, c)
        else:
            key = (u, v) if u < v else (v, u)
            y_terms[key] = y_terms.get(key, 0) + c

    if kind in ("y_le_xi", "y_le_xj", "McCormick"):
        i, j = int(tag[1]), int(tag[2])  # type: ignore[arg-type]
        if kind == "y_le_xi":
            inc_y(i, j, 1)
            inc_x(i, -1)
            return x_terms, y_terms, 0
        if kind == "y_le_xj":
            inc_y(i, j, 1)
            inc_x(j, -1)
            return x_terms, y_terms, 0
        inc_x(i, 1)
        inc_x(j, 1)
        inc_y(i, j, -1)
        return x_terms, y_terms, 1
    if kind == "ap":
        a, b, c = int(tag[1]), int(tag[2]), int(tag[3])  # type: ignore[arg-type]
        inc_x(a, 1)
        inc_x(b, 1)
        inc_x(c, 1)
        return x_terms, y_terms, 2
    if kind in ("sa_xk", "sa_1mxk"):
        k, a, b, c = int(tag[1]), int(tag[2]), int(tag[3]), int(tag[4])  # type: ignore[arg-type]
        if kind == "sa_xk":
            inc_y(k, a, 1)
            inc_y(k, b, 1)
            inc_y(k, c, 1)
            inc_x(k, -2)
            return x_terms, y_terms, 0
        inc_x(a, 1)
        inc_x(b, 1)
        inc_x(c, 1)
        inc_y(k, a, -1)
        inc_y(k, b, -1)
        inc_y(k, c, -1)
        inc_x(k, 2)
        return x_terms, y_terms, 2
    raise ValueError(f"ORACLE_UNKNOWN_KIND: {kind}")


def _oracle_verify_sa1_dual(N: int, cert_entries: list[object]) -> dict[str, object]:
    x_col = {i: Fraction(0) for i in range(N)}
    y_col: dict[tuple[int, int], Fraction] = {}
    obj = Fraction(0)
    for tag, frac_pair in cert_entries:  # type: ignore[misc]
        num, den = frac_pair
        if num == 0:
            continue
        mult = Fraction(num, den)
        x_terms, y_terms, rhs = _oracle_constraint_row(N, tag)
        for u, c in x_terms.items():
            x_col[u] += mult * c
        for pair, c in y_terms.items():
            y_col[pair] = y_col.get(pair, Fraction(0)) + mult * c
        obj += mult * rhs
    return {
        "dual_obj": obj,
        "x_covered": all(x_col[i] >= Fraction(1) for i in range(N)),
        "y_nonneg": all(v >= Fraction(0) for v in y_col.values()),
    }


class TestErdos142SA4N7(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.certs = json.loads((HERE / "sa1_dual_certs.json").read_text(encoding="utf-8"))

    def test_zero_floats(self) -> None:
        files = check_zero_floats()
        self.assertIn("verify_erdos142_sa.py", files)

    def test_sa1_dual_certificates_n10_to_n21_parity(self) -> None:
        for n_str, cert in self.certs.items():
            n_val = int(n_str)
            res = verify_sa1_dual_certificate(n_val, cert)
            o_res = _oracle_verify_sa1_dual(n_val, cert)
            self.assertEqual(res["dual_obj"], o_res["dual_obj"])
            self.assertTrue(o_res["x_covered"])
            self.assertTrue(o_res["y_nonneg"])
            if n_val >= 11:
                self.assertTrue(res["le_4n_7"])
            else:
                self.assertFalse(res["le_4n_7"])

    def test_exact_r3_and_weak_duality(self) -> None:
        expected_r3 = {10: 5, 11: 6, 12: 6, 13: 7, 14: 8}
        for n_val, exp in expected_r3.items():
            r3, witness = exact_r3_exhaustive(n_val)
            self.assertEqual(r3, exp)
            self.assertEqual(verify_3ap_free_subset(n_val, witness), exp)
            res = verify_sa1_dual_certificate(n_val, self.certs[str(n_val)])
            self.assertLessEqual(Fraction(r3), res["dual_obj"])  # type: ignore[arg-type]

    def test_must_fail_controls(self) -> None:
        with self.assertRaises(ValueError):
            verify_3ap_free_subset(5, [0, 2, 4])
        with self.assertRaises(ValueError):
            verify_sa1_dual_certificate(11, [])
        with self.assertRaises(ValueError):
            verify_sa1_dual_certificate(11, [[["ap", 0, 1, 2], [-1, 1]]])
        with self.assertRaises(ValueError):
            verify_sa1_dual_certificate(11, [[["ap", 0, 1, 2], [1, 0]]])

    def test_lean_axioms_fail_closed_and_static_mode(self) -> None:
        with patch.object(mod.shutil, "which", return_value=None):
            with self.assertRaisesRegex(RuntimeError, "LAKE_NOT_IN_PATH"):
                mod.check_lean_axioms()
            info = mod.check_lean_axioms(allow_no_lean=True)
            self.assertIs(info["lean_checked"], False)

            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc = mod.main([])
            self.assertEqual(rc, 1)
            summary = json.loads(buf.getvalue())
            self.assertIs(summary["overall_pass"], False)
            self.assertIs(summary["lean"]["lean_checked"], False)

            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc = mod.main(["--allow-no-lean"])
            self.assertEqual(rc, 0)
            summary = json.loads(buf.getvalue())
            self.assertIs(summary["overall_pass"], False)
            self.assertIs(summary["lean"]["lean_checked"], False)
            self.assertEqual(summary["mode"], "static_no_lean")

    def test_axiom_allowlist_enforcement(self) -> None:
        clean = "\n".join(
            f"'{name}' depends on axioms: [propext, Quot.sound]" for name in mod.EXPECTED_THEOREMS
        )
        profiles = mod.parse_axiom_output(clean)
        self.assertEqual(len(profiles), len(mod.EXPECTED_THEOREMS))
        mod.enforce_axiom_allowlist(profiles)

        no_axioms = f"'{mod.EXPECTED_THEOREMS[0]}' does not depend on any axioms"
        self.assertEqual(
            mod.parse_axiom_output(no_axioms), {mod.EXPECTED_THEOREMS[0]: frozenset()}
        )

        for forbidden in ("Classical.choice", "sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"):
            bad = clean.replace(
                f"'{mod.EXPECTED_THEOREMS[1]}' depends on axioms: [propext, Quot.sound]",
                f"'{mod.EXPECTED_THEOREMS[1]}' depends on axioms: [propext, Quot.sound, {forbidden}]",
            )
            with self.assertRaisesRegex(ValueError, "FORBIDDEN_AXIOM"):
                mod.enforce_axiom_allowlist(mod.parse_axiom_output(bad))

        missing = "\n".join(
            f"'{name}' depends on axioms: [propext]" for name in mod.EXPECTED_THEOREMS[1:]
        )
        with self.assertRaisesRegex(ValueError, "MISSING_THEOREM_AXIOMS"):
            mod.enforce_axiom_allowlist(mod.parse_axiom_output(missing))

        with self.assertRaisesRegex(ValueError, "DUPLICATE_AXIOM_PROFILE"):
            mod.parse_axiom_output(clean + "\n" + clean.splitlines()[0])

    @unittest.skipIf(shutil.which("lake") is None, "lake not in PATH")
    def test_lean_axioms_isolated_build_integration(self) -> None:
        env = dict(os.environ)
        env["PYTHONDONTWRITEBYTECODE"] = "1"
        with tempfile.TemporaryDirectory(prefix="erdos142_lean_") as tmp:
            build_dir = Path(tmp) / "lean"
            shutil.copytree(HERE / "lean", build_dir, ignore=shutil.ignore_patterns(".lake"))
            proc = subprocess.run(
                ["lake", "build"], cwd=str(build_dir), env=env, capture_output=True, text=True, timeout=240, check=False
            )
            self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
            info = mod.check_lean_axioms(lean_dir=build_dir)
            self.assertIs(info["lean_checked"], True)
            self.assertEqual(info["theorems_checked"], len(mod.EXPECTED_THEOREMS))
            self.assertEqual(info["classical_choice"], 0)
            self.assertEqual(info["sorry_ax"], 0)


if __name__ == "__main__":
    unittest.main()
