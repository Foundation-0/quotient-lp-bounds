"""Integration and adversarial refusal tests for reciprocal scaling, sparse Farkas, and spherical Delsarte duals.

Discovered automatically by unittest (`python3 -O -B -m unittest discover -s tests -p 'test_*.py' -v`).
Pure stdlib, zero bare asserts, zero floats, zero AST Div/FloorDiv/Mod/negative Pow, runs under -I -B, -I -O -B, and -I -B -W error.
"""
from __future__ import annotations

import ast
from fractions import Fraction
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parent.parent
STUDY_DIR = ROOT.joinpath("studies", "reciprocal_scaling_sparse_farkas")
CERT_PATH = STUDY_DIR.joinpath("reciprocal_farkas_certificate.json")
VERIFIER_PATH = STUDY_DIR.joinpath("verify_reciprocal_farkas.py")

if str(STUDY_DIR) not in sys.path:
    sys.path.insert(0, str(STUDY_DIR))

import verify_reciprocal_farkas as vrf  # noqa: E402

EXPECTED_PAYLOAD_SHA256 = "d2930a9d678ea60519aeb6cac919b6ad0128327c1d2315a82b4d3116ecfa3628"
EXPECTED_CERT_SHA256 = "fbb3a4df2a35278c22264fbcfc10b8cb117dfcf7c5b7c1d68dbcb87ede4a051e"


def _req(cond: bool, msg: str) -> None:
    if cond is not True:
        raise AssertionError(msg)


def _run_py(cwd: Path, args: list[str], expect_rc: int = 0) -> subprocess.CompletedProcess[str]:
    env = dict(os.environ)
    env["CUDA_VISIBLE_DEVICES"] = ""
    env["OPENBLAS_NUM_THREADS"] = "1"
    env["OMP_NUM_THREADS"] = "1"
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    env["PYTHONHASHSEED"] = "0"
    flags = ["-I", "-O", "-B"] if not __debug__ else ["-I", "-B"]
    if any(opt == "error" or opt.startswith("error:") for opt in sys.warnoptions):
        flags.extend(["-W", "error"])
    proc = subprocess.run(
        [sys.executable, *flags, *args],
        cwd=str(cwd),
        env=env,
        capture_output=True,
        text=True,
        timeout=120,
        check=False,
    )
    _req(
        proc.returncode == expect_rc,
        f"Unexpected return code {proc.returncode} (expected {expect_rc}) for {args!r}:\n"
        f"STDOUT:\n{proc.stdout[-800:]}\nSTDERR:\n{proc.stderr[-800:]}",
    )
    return proc


class TestReciprocalScalingSparseFarkas(unittest.TestCase):
    def test_01_certificate_parity_pinned_cli_and_ast_self_audit(self) -> None:
        proc_chk = _run_py(
            ROOT,
            [str(VERIFIER_PATH), "--check", "--require-pinned"],
            expect_rc=0,
        )
        res_chk = vrf.loads_strict_json_text(proc_chk.stdout)
        self.assertEqual(res_chk.get("status"), "PASS_CERT")
        self.assertEqual(res_chk.get("payload_sha256"), EXPECTED_PAYLOAD_SHA256)
        self.assertEqual(res_chk.get("certificate_sha256"), EXPECTED_CERT_SHA256)

        proc_json = _run_py(
            STUDY_DIR,
            ["verify_reciprocal_farkas.py", "--json", "--require-pinned"],
            expect_rc=0,
        )
        disk_obj, _ = vrf.load_strict_json(CERT_PATH)
        stdout_obj = vrf.loads_strict_json_text(proc_json.stdout)
        self.assertTrue(vrf.strict_eq(disk_obj, stdout_obj))

        # Verifier must pass full closed-allowlist pure-Z/Q AST audit; test suite must have zero Div/FloorDiv/Mod/Pow/Assert/float
        v_src = vrf.read_regular_bytes_nofollow(VERIFIER_PATH).decode("utf-8")
        t_src = vrf.read_regular_bytes_nofollow(Path(__file__).resolve()).decode("utf-8")
        self.assertEqual(vrf.verify_ast_purity(v_src)["ast_div"], 0)
        t_tree = ast.parse(t_src)
        for node in ast.walk(t_tree):
            self.assertNotIsInstance(node, (ast.Div, ast.FloorDiv, ast.Mod, ast.Assert, ast.Pow))
            if isinstance(node, ast.Constant):
                self.assertFalse(vrf._is_float_or_complex(node.value))

    def test_02_pure_z_q_primitives_strict_json_and_nofollow_io(self) -> None:
        self.assertTrue(vrf.is_strict_int(0))
        self.assertFalse(vrf.is_strict_int(True))
        self.assertFalse(vrf.strict_eq(True, 1))
        self.assertFalse(vrf.strict_eq({"a": 1}, {"b": 1}))
        self.assertFalse(vrf.strict_eq([1], [1, 2]))
        self.assertEqual(vrf.ipow(2, 6), 64)
        self.assertEqual(vrf.qpow(vrf.q_new(1, 2), 3), vrf.q_new(1, 8))
        self.assertEqual(vrf.q_div(vrf.q_new(3, 4), 2), vrf.q_new(3, 8))
        self.assertEqual(vrf.exact_div_z(42, -7), -6)
        self.assertEqual(vrf.floor_div_nonneg_z(28800, 217), 132)
        self.assertEqual(vrf.mod_nonneg_z(28800, 217), 156)
        self.assertEqual(vrf.isqrt_exact(0), 0)
        self.assertEqual(vrf.isqrt_exact(1), 1)
        self.assertEqual(vrf.isqrt_exact(10000), 100)
        self.assertEqual(vrf.lcm_int(12, 18), 36)
        self.assertEqual(vrf.q_str(vrf.q_new(4, 2)), "2")
        self.assertEqual(vrf.q_str(vrf.q_new(3, 4)), "3/4")
        self.assertEqual(vrf.parse_q_str("0"), vrf.q_new(0))
        self.assertEqual(vrf.parse_q_str("-5/3"), vrf.q_new(-5, 3))

        with self.assertRaisesRegex(vrf.CertVerifyError, "BAREISS_INEXACT_DIVISION"):
            vrf.exact_div_z(7, 3)
        with self.assertRaisesRegex(vrf.CertVerifyError, "Q_DIV_ZERO"):
            vrf.q_div(1, 0)
        for bad_q, code in (
            ("-0", "BAD_Q_STR"),
            ("0/2", "BAD_Q_NONCANONICAL"),
            ("4/1", "BAD_Q_NONCANONICAL_UNIT_DEN"),
            ("4/2", "BAD_Q_NONCANONICAL"),
            ("1.5", "BAD_Q_STR"),
            ("1" * 1025, "BAD_Q_DIGIT_LIMIT"),
        ):
            with self.assertRaisesRegex(vrf.CertVerifyError, code):
                vrf.parse_q_str(bad_q)

        # Strict JSON refusal branches
        with self.assertRaisesRegex(vrf.CertVerifyError, "JSON_FORBIDDEN_FLOAT"):
            vrf.loads_strict_json_text('{"x": 1.5}')
        with self.assertRaisesRegex(vrf.CertVerifyError, "JSON_BAD_CONST"):
            vrf.loads_strict_json_text('{"x": NaN}')
        with self.assertRaisesRegex(vrf.CertVerifyError, "JSON_DUP_KEY"):
            vrf.loads_strict_json_text('{"x": 1, "x": 2}')
        with self.assertRaisesRegex(vrf.CertVerifyError, "JSON_INT_DIGIT_LIMIT"):
            vrf.loads_strict_json_text('{"x": ' + ("9" * 1025) + "}")
        with self.assertRaisesRegex(vrf.CertVerifyError, "JSON_MAX_DEPTH_EXCEEDED"):
            vrf.loads_strict_json_text('{"a":' * 33 + "1" + "}" * 33)
        with self.assertRaisesRegex(vrf.CertVerifyError, "JSON_ROOT_NOT_DICT"):
            vrf.loads_strict_json_text("[1, 2]")
        home_sample = chr(47) + "ho" + "me" + chr(47) + "alice" + chr(47) + "data"
        with self.assertRaisesRegex(vrf.CertVerifyError, "JSON_PATH_LEAK"):
            vrf.loads_strict_json_text(json.dumps({"p": home_sample}))
        mac_sample = chr(47) + "Us" + "ers" + chr(47) + "bob" + chr(47) + "data"
        with self.assertRaisesRegex(vrf.CertVerifyError, "JSON_PATH_LEAK"):
            vrf.loads_strict_json_text(json.dumps({mac_sample: 1}))

        with tempfile.TemporaryDirectory() as td:
            td_path = Path(td)
            reg = td_path.joinpath("ok.json")
            vrf.write_regular_bytes_nofollow(reg, b'{"a": 1}\n')
            data, _ = vrf.load_strict_json(reg)
            self.assertEqual(data["a"], 1)

            sym = td_path.joinpath("sym.json")
            os.symlink(str(reg), str(sym))
            with self.assertRaisesRegex(vrf.CertVerifyError, "SYMLINK_FORBIDDEN"):
                vrf.load_strict_json(sym)
            with self.assertRaisesRegex(vrf.CertVerifyError, "SYMLINK_FORBIDDEN"):
                vrf.write_regular_bytes_nofollow(sym, b"{}")

            crlf = td_path.joinpath("crlf.json")
            vrf.write_regular_bytes_nofollow(crlf, b'{"a": 1}\r\n')
            with self.assertRaisesRegex(vrf.CertVerifyError, "JSON_CRLF_FORBIDDEN"):
                vrf.load_strict_json(crlf)

            fifo = td_path.joinpath("pipe.json")
            os.mkfifo(str(fifo))
            with self.assertRaisesRegex(vrf.CertVerifyError, "NOT_REGULAR_FILE|JSON_READ_ERROR"):
                vrf.read_regular_bytes_nofollow(fifo)

            big = td_path.joinpath("big.json")
            vrf.write_regular_bytes_nofollow(big, b"x" * (vrf.MAX_FILE_BYTES + 1))
            with self.assertRaisesRegex(vrf.CertVerifyError, "FILE_TOO_LARGE"):
                vrf.read_regular_bytes_nofollow(big)

    def test_03_ast_purity_guard_rejects_impure_constructs(self) -> None:
        bad_snippets = (
            ("", "AST_EMPTY_SOURCE"),
            ("def bad(:\n", "AST_SYNTAX_ERROR"),
            ("x = 4 / 2\n", "AST_FORBIDDEN_DIV"),
            ("x = 4 // 2\n", "AST_FORBIDDEN_FLOORDIV"),
            ("x = 4 % 2\n", "AST_FORBIDDEN_MOD"),
            ("assert True\n", "AST_FORBIDDEN_BARE_ASSERT"),
            ("x = 1.5\n", "AST_FORBIDDEN_FLOAT_LITERAL"),
            ("x = 1j\n", "AST_FORBIDDEN_FLOAT_LITERAL"),
            ("x = f'{1:.2f}'\n", "AST_FORBIDDEN_FORMAT_SPEC"),
            ("x = 2 ** -1\n", "AST_FORBIDDEN_NEG_POW"),
            ("n = 3\nx = 2 ** n\n", "AST_FORBIDDEN_NEG_POW"),
            ("x = pow(2, -1)\n", "AST_FORBIDDEN_NEG_POW"),
            ("import math\n", "AST_FORBIDDEN_IMPORT"),
            ("import time\n", "AST_FORBIDDEN_IMPORT"),
            ("import json as j\n", "AST_FORBIDDEN_IMPORT_ALIAS"),
            ("from math import sqrt\n", "AST_FORBIDDEN_IMPORT"),
            ("from . import local_mod\n", "AST_RELATIVE_IMPORT"),
            ("from fractions import Fraction\nx = Fraction('1.5')\n", "AST_FORBIDDEN_FRACTION_STR"),
            ("from fractions import Fraction\nx = Fraction(1)\n", "AST_FORBIDDEN_FRACTION_ARITY"),
            ("from fractions import Fraction\nx = Fraction(numerator=1, denominator=2)\n", "AST_FORBIDDEN_FRACTION_KWARGS"),
            ("from fractions import Fraction\nF = Fraction\n", "AST_FORBIDDEN_SYMBOL_ALIAS"),
            ("x = float(1)\n", "AST_FORBIDDEN_NAME"),
            ("x = (1).__class__\n", "AST_FORBIDDEN_ATTR"),
            ("from fractions import Fraction\nx = Fraction.from_float(1)\n", "AST_FORBIDDEN_ATTR"),
            ("from pathlib import Path\nx = Path.home()\n", "AST_FORBIDDEN_ATTR"),
            ("import json\nx = json.loads('{}')\n", "AST_UNSAFE_JSON_LOADS"),
        )
        for src, code in bad_snippets:
            with self.assertRaisesRegex(vrf.CertVerifyError, code):
                vrf.verify_ast_purity(src)

        clean_src = (
            "from fractions import Fraction\n"
            "import json\n"
            "def f(a: Fraction) -> Fraction:\n"
            "    return a + Fraction(1, 2)\n"
        )
        self.assertEqual(vrf.verify_ast_purity(clean_src)["ast_div"], 0)

    def test_04_reciprocal_scaling_and_caratheodory_negative_controls(self) -> None:
        A = [[Fraction(2, 1)]]
        b = [Fraction(4, 1)]
        c = [Fraction(3, 1)]
        dp = [Fraction(1, 2)]
        dm = [Fraction(2, 1)]
        dp_c = [Fraction(1, 4)]
        dm_c = [Fraction(4, 1)]
        As = [[Fraction(4, 1)]]
        bs = [Fraction(2, 1)]
        cs = [Fraction(12, 1)]
        obj_pair = vrf.verify_scaling_invariance_independent(
            A, b, c, dp, dm, dp_c, dm_c, As, bs, cs, x_orig=[Fraction(2, 1)],
        )
        self.assertEqual(obj_pair, (Fraction(6, 1), Fraction(6, 1)))

        bad_scaling_cases = (
            ({"dp_row": [Fraction(0, 1)]}, "SC_ROW_NONPOS"),
            ({"dm_row": [Fraction(3, 1)]}, "SC_ROW_PROD"),
            ({"dp_col": [Fraction(0, 1)]}, "SC_COL_NONPOS"),
            ({"dm_col": [Fraction(5, 1)]}, "SC_COL_PROD"),
            ({"b_scaled": [Fraction(9, 1)]}, "SC_B_MISMATCH"),
            ({"A_scaled": [[Fraction(9, 1)]]}, "SC_A_MISMATCH"),
            ({"c_scaled": [Fraction(9, 1)]}, "SC_C_MISMATCH"),
            ({"x_orig": [Fraction(3, 1)]}, "SC_AX_LE_B"),
            ({"x_orig": [Fraction(-1, 1)]}, "SC_X_NEG"),
            ({"c_scaled": [json.loads("12.0")]}, "NON_EXACT_VALUE"),
        )
        for kw, code in bad_scaling_cases:
            params: dict[str, object] = {
                "A": A,
                "b": b,
                "c": c,
                "dp_row": dp,
                "dm_row": dm,
                "dp_col": dp_c,
                "dm_col": dm_c,
                "A_scaled": As,
                "b_scaled": bs,
                "c_scaled": cs,
                "x_orig": [Fraction(2, 1)],
            }
            params.update(kw)
            with self.assertRaisesRegex(vrf.CertVerifyError, code):
                vrf.verify_scaling_invariance_independent(**params)  # type: ignore[arg-type]

        Ai = [[Fraction(1, 1)], [Fraction(-1, 1)]]
        bi = [Fraction(1, 1), Fraction(-2, 1)]
        Asi = [[Fraction(2, 1)], [Fraction(-1, 1)]]
        bsi = [Fraction(2, 1), Fraction(-2, 1)]
        vrf.verify_scaling_invariance_independent(
            Ai,
            bi,
            [Fraction(0, 1)],
            [Fraction(2, 1), Fraction(1, 1)],
            [Fraction(1, 2), Fraction(1, 1)],
            [Fraction(1, 1)],
            [Fraction(1, 1)],
            Asi,
            bsi,
            [Fraction(0, 1)],
            y_farkas=[Fraction(1, 1), Fraction(1, 1)],
        )
        for bad_y, b_arr, b_sc_arr, code in (
            ([Fraction(-1, 1), Fraction(1, 1)], bi, bsi, "SC_Y_NEG"),
            ([Fraction(0, 1), Fraction(1, 1)], bi, bsi, "SC_ATY_NONZERO"),
            ([Fraction(1, 1), Fraction(1, 1)], [Fraction(1, 1), Fraction(-1, 1)], [Fraction(1, 1), Fraction(-1, 1)], "SC_BY_NONNEG"),
        ):
            with self.assertRaisesRegex(vrf.CertVerifyError, code):
                vrf.verify_scaling_invariance_independent(
                    Ai,
                    b_arr,
                    [Fraction(0, 1)],
                    [Fraction(2, 1), Fraction(1, 1)],
                    [Fraction(1, 2), Fraction(1, 1)],
                    [Fraction(1, 1)],
                    [Fraction(1, 1)],
                    [[Fraction(2, 1)], [Fraction(-1, 1)]],
                    [Fraction(2, 1) * b_arr[0], b_arr[1]],
                    [Fraction(0, 1)],
                    y_farkas=bad_y,
                )

        vrf.verify_farkas_certificate_q(Ai, bi, [Fraction(1, 1), Fraction(1, 1)], max_support=2, x_candidate=[Fraction(0, 1)])
        for f_args, code in (
            ((Ai, bi, [Fraction(-1, 1), Fraction(1, 1)]), "FK_NEG_Y"),
            ((Ai, bi, [Fraction(0, 1), Fraction(1, 1)]), "FK_NONZERO_ATY"),
            ((Ai, [Fraction(1, 1), Fraction(-1, 1)], [Fraction(1, 1), Fraction(1, 1)]), "FK_NONNEG_BY"),
            ((Ai, bi, [Fraction(1, 1), Fraction(1, 1)], 1), "FK_SUPPORT_EXCEEDED"),
            ((Ai, [Fraction(1, 1), Fraction(0, 1)], [Fraction(1, 1), Fraction(1, 1)], None, [Fraction(1, 1)]), "FK_FEASIBLE_PRIMAL"),
        ):
            with self.assertRaisesRegex(vrf.CertVerifyError, code):
                vrf.verify_farkas_certificate_q(*f_args)

        with self.assertRaisesRegex(vrf.CertVerifyError, "SQ_SINGULAR"):
            vrf.solve_square_linear_q([[Fraction(0, 1)]], [Fraction(1, 1)])

    def test_05_peeling_cochain_quarantine_and_delsarte_controls(self) -> None:
        peeling, cochain = vrf.build_coupled_peeling_and_cochain_farkas()
        self.assertEqual(peeling["sum_H"], "124")
        self.assertEqual(peeling["duality_gap"], "0")
        self.assertTrue(peeling["exact_pointwise_match"])
        self.assertEqual(cochain["final_support"], 2)
        self.assertLessEqual(cochain["final_support"], cochain["rank_a"] + 1)

        with self.assertRaisesRegex(vrf.CertVerifyError, "BR_NEGATIVE_REDUCED_COST"):
            vrf.verify_cochain_peeling_step([(0, 1, Fraction(1, 1))], [0, 1], [Fraction(2, 1), Fraction(0, 1)])
        with self.assertRaisesRegex(vrf.CertVerifyError, "SP_NEGATIVE_CYCLE"):
            vrf.exact_shortest_paths_q(2, [0], [(0, 1, Fraction(-1, 1)), (1, 0, Fraction(-1, 1))])
        with self.assertRaisesRegex(vrf.CertVerifyError, "BR_8X5_NULL"):
            vrf.verify_conic_nullspace_q([[Fraction(1, 1)]], [Fraction(1, 1)], [Fraction(1, 1)])

        quarantine = vrf.build_frank_tardos_quarantine()
        self.assertEqual([row["D_degree"] for row in quarantine["table"]], [64, 729, 4096, 15625])
        self.assertTrue(quarantine["word64_exponent_overflow_for_all_d_ge_1"])

        dels = vrf.verify_delsarte_certificates()
        self.assertEqual(dels["e8_s7"]["kissing_bound"], 240)
        self.assertEqual(dels["s3_120cell_cap"]["floor_bound"], 132)
        self.assertTrue(dels["s3_120cell_cap"]["excluded_strictly"])

        bad_e8_w = [
            Fraction(3, 320),
            Fraction(3, 40),
            Fraction(-1, 64),
            Fraction(39, 80),
            Fraction(399, 640),
            Fraction(9, 16),
            Fraction(33, 128),
        ]
        with self.assertRaisesRegex(vrf.CertVerifyError, "DELSARTE_E8_NEG_COEFF"):
            vrf.verify_delsarte_certificates(e8_weights=bad_e8_w)
        poly_bad_e8_w = [
            Fraction(3, 320),
            Fraction(3, 40),
            Fraction(15, 64),
            Fraction(39, 80),
            Fraction(399, 640),
            Fraction(9, 16),
            Fraction(35, 128),
        ]
        with self.assertRaisesRegex(vrf.CertVerifyError, "DELSARTE_E8_POLY_MISMATCH"):
            vrf.verify_delsarte_certificates(e8_weights=poly_bad_e8_w)
        with self.assertRaisesRegex(vrf.CertVerifyError, "DELSARTE_S3_NEG_COEFF"):
            vrf.verify_delsarte_certificates(s3_weights=[Fraction(-1, 86016)] + [Fraction(1, 86016)] * 12)
        with self.assertRaisesRegex(vrf.CertVerifyError, "DELSARTE_E8_EXCEEDS_240"):
            vrf.verify_delsarte_certificates(claimed_e8_n=241)
        with self.assertRaisesRegex(vrf.CertVerifyError, "DELSARTE_S3_EXCEEDS_CEILING"):
            vrf.verify_delsarte_certificates(claimed_s3_n=133)
        with self.assertRaisesRegex(vrf.CertVerifyError, "DELSARTE_S3_EXCEEDS_CEILING"):
            vrf.verify_delsarte_certificates(claimed_s3_n=720)
        with self.assertRaisesRegex(vrf.CertVerifyError, "DELSARTE_S3_PHI_CAP_FAIL"):
            vrf.verify_delsarte_certificates(s3_s_num=3, s3_s_den=4)
        with self.assertRaisesRegex(vrf.CertVerifyError, "NON_EXACT_VALUE"):
            bad_float_w = [json.loads("0.1")] + bad_e8_w[1:]
            vrf.verify_delsarte_certificates(e8_weights=bad_float_w)

    def test_06_certificate_tamper_and_cli_fail_closed(self) -> None:
        base_obj, _ = vrf.load_strict_json(CERT_PATH)
        with tempfile.TemporaryDirectory() as td:
            td_path = Path(td)
            tmp_cert = td_path.joinpath("cert.json")
            vrf.write_regular_bytes_nofollow(tmp_cert, vrf.formatted_json_bytes(base_obj))
            _run_py(ROOT, [str(VERIFIER_PATH), "--check", "--cert-path", str(tmp_cert), "--require-pinned"], expect_rc=0)

            # Non-canonical formatting rejected
            vrf.write_regular_bytes_nofollow(tmp_cert, vrf.canonical_json_bytes(base_obj))
            _run_py(ROOT, [str(VERIFIER_PATH), "--check", "--cert-path", str(tmp_cert)], expect_rc=2)

            # Tamper payload value while recomputing hashes -> caught by CERT_CONTENT_DRIFT
            tampered = vrf.loads_strict_json_text(json.dumps(base_obj))
            tampered["payload"]["coupled_32_state_peeling"]["sum_H"] = "123"
            tampered["payload_sha256"] = vrf.sha256_json(tampered["payload"])
            body = {
                "schema": tampered["schema"],
                "payload": tampered["payload"],
                "payload_sha256": tampered["payload_sha256"],
            }
            tampered["certificate_sha256"] = vrf.sha256_json(body)
            vrf.write_regular_bytes_nofollow(tmp_cert, vrf.formatted_json_bytes(tampered))
            _run_py(ROOT, [str(VERIFIER_PATH), "--check", "--cert-path", str(tmp_cert)], expect_rc=2)

            # Tamper top-level key -> caught by CERT_KEYS_MISMATCH
            extra_key = vrf.loads_strict_json_text(json.dumps(base_obj))
            extra_key["extra"] = 1
            vrf.write_regular_bytes_nofollow(tmp_cert, vrf.formatted_json_bytes(extra_key))
            _run_py(ROOT, [str(VERIFIER_PATH), "--check", "--cert-path", str(tmp_cert)], expect_rc=2)

            # Missing path -> RC=2
            _run_py(ROOT, [str(VERIFIER_PATH), "--check", "--cert-path", str(td_path.joinpath("missing.json"))], expect_rc=2)

            # Symlink cert -> RC=2
            sym_cert = td_path.joinpath("sym_cert.json")
            os.symlink(str(CERT_PATH), str(sym_cert))
            _run_py(ROOT, [str(VERIFIER_PATH), "--check", "--cert-path", str(sym_cert)], expect_rc=2)

            # CRLF cert -> RC=2
            crlf_cert = td_path.joinpath("crlf_cert.json")
            vrf.write_regular_bytes_nofollow(crlf_cert, vrf.formatted_json_bytes(base_obj).replace(b"\n", b"\r\n"))
            _run_py(ROOT, [str(VERIFIER_PATH), "--check", "--cert-path", str(crlf_cert)], expect_rc=2)


if __name__ == "__main__":
    unittest.main()
