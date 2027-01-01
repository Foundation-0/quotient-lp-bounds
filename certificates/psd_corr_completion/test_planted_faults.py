#!/usr/bin/env python3
"""Plant one wrong constant, sign or weight at a time and require a rejection.

Lean faults: a changed copy of one module is compiled against the built library.
It must fail, and an error must fall inside the declaration named for the fault.
The copy ends after that declaration, since later proofs cannot change the verdict.
Oracle faults: a changed copy of the exact checker must exit 1 and print FAIL for
the check named for the fault. Unchanged copies must pass, so a broken setup
cannot count as a rejection. Run after `lake build`. Exit status 0 means every
fault was rejected.
"""

from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import os
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
LIB = ROOT / "PsdCorrCompletion"
ORACLE = ROOT / "verify_psd_corr_completion.py"
DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:theorem|def|abbrev|structure|instance)\s+(\S+)")

# (module, original text, changed text, declaration that must fail)
LEAN_FAULTS = [
    ("Holder", "55/468 ≤ l1 D", "56/468 ≤ l1 D", "c5_repair"),
    ("Holder", "vec [-v 4, v 0", "vec [v 4, v 0", "c5_repair"),
    ("Core", "s * (trace (sosMat l) - frobInner (sosMat l) M) ≤ trace (sosMat l) := by",
     "s * (trace (sosMat l) + frobInner (sosMat l) M) ≤ trace (sosMat l) := by",
     "dual_frob_and_shrinkage_bounds"),
    ("Core", "(hneg : frobInner (sosMat l) M < 0) {X : Mat n}",
     "(hneg : frobInner (sosMat l) M ≤ 0) {X : Mat n}", "sos_dual_infeasibility"),
    ("ExactTest", "decide (0 < A (Fin.last n) (Fin.last n)) && pdTest",
     "decide (0 ≤ A (Fin.last n) (Fin.last n)) && pdTest", "isPd_iff_pdTest"),
    ("CycleElliptope", "-(2 + 2 * a * b * c * d - (a * a + b * b + c * c + d * d)) := by grind",
     "-(3 + 2 * a * b * c * d - (a * a + b * b + c * c + d * d)) := by grind",
     "c4_poly_identity"),
    ("CycleElliptope", "(1, vec [-q, 0, q, -1])", "(1, vec [q, 0, q, -1])", "c4Terms_supported"),
    ("CycleElliptope", "s ≤ 17 / 18 ∧ s ≤ 33 / 35", "s ≤ 17 / 18 ∧ s ≤ 32 / 35",
     "c4_frustrated_dual_family"),
    ("CycleElliptope", "(2 * r, vec [1, 0, 0, -1, 2 * r])", "(4 * r, vec [1, 0, 0, -1, 2 * r])",
     "c5Terms_supported"),
    ("CycleElliptope", "36 / 65, 3 / 13", "36 / 65, 4 / 13", "c5_feasible_four_fifths"),
    ("CycleElliptope", "(c5Partial (5 / 6)) = -55 / 81", "(c5Partial (5 / 6)) = -54 / 81",
     "c5_chebyshev_sos_refutation"),
    ("CrossLdDuality", "(∑ a, quadForm A (U a)) * ∑ a, quadForm B (V a) := by",
     "(∑ a, quadForm A (U a)) * ((1 / 2) * ∑ a, quadForm B (V a)) := by",
     "cross_ld_zero_sqrt_wall"),
    ("CrossLdDuality", "val + 2 * t * frobNormSq C) ∧", "val + t * frobNormSq C) ∧",
     "cross_ld_per_locus_descent"),
    ("LocalGlobalObstructions", "| 7 => triple 2 3 4", "| 7 => triple 2 3 5", "clique_complete"),
    ("LocalGlobalObstructions", "(1 / 2, join (vec [1, -1, 0]) (vec [1, -1, 0]))",
     "(1 / 3, join (vec [1, -1, 0]) (vec [1, -1, 0]))", "symTerms_pairing"),
    ("LocalGlobalObstructions", "-(2 + ρ) ≤ 3 * r ∧ 3 * r ≤ 2 + ρ := by",
     "-(2 + ρ) ≤ 3 * r ∧ 3 * r ≤ 3 + ρ := by", "sym6_completable_iff"),
    ("LocalGlobalObstructions", "((∀ k, IsPd (pick (symPartial 0 (7 / 10)) (clique k))) ∧",
     "((∀ k, IsPd (pick (symPartial 0 (3 / 4)) (clique k))) ∧", "sym6_cross_ld_exact_gap"),
    ("LocalGlobalObstructions", "↔ 3 * (r * r) ≤ (1 - ρ) * (1 - ρ) := by",
     "↔ 2 * (r * r) ≤ (1 - ρ) * (1 - ρ) := by", "skew6_completable_iff"),
    ("LocalGlobalObstructions", "| 0 => curlCross r 0 (-(r / 2)) (r / 2)",
     "| 0 => curlCross r 0 (r / 2) (-(r / 2))", "skewFive_eq"),
    ("LocalGlobalObstructions", "s ≤ 26 / 27 ∧ s ≤ 485 / 504) ∧",
     "s ≤ 26 / 27 ∧ s ≤ 484 / 504) ∧", "skew6_all_5x5_local_vs_6x6_global"),
    ("LocalGlobalObstructions", "(toepPartial (29 / 100)) = -7563 / 308000",
     "(toepPartial (29 / 100)) = -7564 / 308000", "toeplitz_ar1_hetero_bracket"),
    ("LocalGlobalObstructions", "i j + 7 / 100 * cross", "i j + 1 / 100 * cross",
     "toeplitz_ar1_hetero_bracket"),
    ("MandatoryNegativity", "IsPsd (band (2 / 3) (1 / 24) (-11 / 64))",
     "IsPsd (band (2 / 3) (1 / 24) (-10 / 64))", "mandatory_negativity_sharp_dim4"),
    ("MandatoryNegativity", "X 0 3 ≤ -11 / 64) ∧", "X 0 3 ≤ -12 / 64) ∧",
     "mandatory_negativity_sharp_dim4"),
]

# (original text, changed text, check that must fail)
ORACLE_FAULTS = [
    ("(-1 if (i == 0)", "(1 if (i == 0)", "cycle 5 Reynolds"),
    ("F(5, 16), 966", "F(5, 16), 967", "cycle 5 repair"),
    ("gap / (2 * sum(weights))", "gap / sum(weights)", "fixed blocks repair"),
    ("return 2 + 2 * a * b * c * d - (", "return 2 - 2 * a * b * c * d - (", "c4 identity"),
    ("+ big_p - big_q) / (2 * (q - p))", "+ big_q - big_p) / (2 * (q - p))", "c4 criterion"),
    ("(F(1), [-q, F(0), q, F(-1)])", "(F(1), [q, F(0), q, F(-1)])", "c4 certificate q=3/4"),
    ("-4/5 36/65 3/13", "-4/5 36/65 4/13", "c5 completion r=4/5"),
    ("(2 * r, [F(1), F(0), F(0), F(-1), 2 * r])", "(3 * r, [F(1), F(0), F(0), F(-1), 2 * r])",
     "c5 certificate r=5/6"),
    ("edge[(0, 4)] = -r", "edge[(0, 4)] = r", "c5 minus one vertex"),
    ("(F(1, 6), vec(\"1 1 -2 1 1 -2\"))", "(F(1, 5), vec(\"1 1 -2 1 1 -2\"))",
     "symmetric certificate"),
    ("s = SIGN[i][j] if drop >= 3 else -SIGN[i][j]", "s = SIGN[i][j]", "cyclic rho=0 r=3/5"),
    ("vec(\"77/100 -133/100 77/100 -1 0 1\")", "vec(\"77/100 -133/100 77/100 1 0 -1\")",
     "unequal blocks certificate"),
    ("psd(band(r, e, F(-11, 64)))", "psd(band(r, e, F(-10, 64)))", "four variables e=1/24"),
]


def run(cmd):
    return subprocess.run(cmd, cwd=ROOT, stdin=subprocess.DEVNULL, capture_output=True,
                          text=True, encoding="utf-8", timeout=300)


def compile_lean(text, path):
    """Exit status and the declarations that contain an error."""
    path.write_text(text, encoding="utf-8")
    res = run(["lake", "env", "lean", "-DwarningAsError=true", str(path)])
    lines = text.splitlines()
    failed = set()
    for hit in re.finditer(r"^.*?:(\d+):\d+: error", res.stdout + res.stderr, re.M):
        for line in reversed(lines[:int(hit.group(1))]):
            decl = DECL.match(line)
            if decl:
                failed.add(decl.group(1))
                break
    return res.returncode, failed


def cut_after(text, decl):
    """The text up to the end of the named declaration, or None if it is missing."""
    lines = text.splitlines(keepends=True)
    start = None
    for i, line in enumerate(lines):
        hit = DECL.match(line)
        if start is None:
            if hit and hit.group(1) == decl:
                start = i
        elif hit or line.startswith(("/-", "end ", "section", "@[")):
            return "".join(lines[:i])
    return None if start is None else text


def lean_control(module, tmp):
    code, failed = compile_lean((LIB / f"{module}.lean").read_text(encoding="utf-8"),
                                tmp / f"control_{module}.lean")
    return code == 0 and not failed, f"control {module}.lean unchanged compiles"


def lean_fault(index, tmp):
    module, old, new, decl = LEAN_FAULTS[index]
    text = (LIB / f"{module}.lean").read_text(encoding="utf-8")
    if text.count(old) != 1:
        return False, f"lean {module}: text to change occurs {text.count(old)} times: {old}"
    changed = cut_after(text.replace(old, new), decl)
    if changed is None or new not in changed:
        return False, f"lean {module}: change is not before the end of {decl}"
    code, failed = compile_lean(changed, tmp / f"fault_{index}.lean")
    return code != 0 and decl in failed, f"lean {decl}: {old.strip()} -> {new.strip()}"


def oracle_control(tmp):
    del tmp
    return run([sys.executable, "-I", "-B", str(ORACLE)]).returncode == 0, \
        "control oracle unchanged passes"


def oracle_fault(index, tmp):
    old, new, name = ORACLE_FAULTS[index]
    text = ORACLE.read_text(encoding="utf-8")
    if text.count(old) != 1:
        return False, f"oracle: text to change occurs {text.count(old)} times: {old}"
    path = tmp / f"oracle_{index}.py"
    path.write_text(text.replace(old, new), encoding="utf-8")
    res = run([sys.executable, "-I", "-B", str(path)])
    return res.returncode == 1 and f"FAIL {name}:" in res.stdout, f"oracle {name}: {old} -> {new}"


def main():
    modules = sorted({f[0] for f in LEAN_FAULTS})
    # Lean uses several threads per file, so more workers are slower
    with tempfile.TemporaryDirectory() as folder:
        tmp = Path(folder)
        with ThreadPoolExecutor(max_workers=min(4, os.cpu_count() or 1)) as pool:
            controls = [pool.submit(lean_control, m, tmp) for m in modules]
            controls.append(pool.submit(oracle_control, tmp))
            faults = [pool.submit(lean_fault, i, tmp) for i in range(len(LEAN_FAULTS))]
            faults += [pool.submit(oracle_fault, i, tmp) for i in range(len(ORACLE_FAULTS))]
            controls = [c.result() for c in controls]
            faults = [f.result() for f in faults]
    for ok, text in controls:
        print(f"{'PASS' if ok else 'FAIL'} {text}")
    for ok, text in faults:
        print(f"{'REJECTED' if ok else 'MISSED'} {text}")
    caught = sum(ok for ok, _ in faults)
    print(f"{sum(ok for ok, _ in controls)}/{len(controls)} controls passed, "
          f"{caught}/{len(faults)} faults rejected "
          f"({len(LEAN_FAULTS)} Lean, {len(ORACLE_FAULTS)} oracle)")
    return 0 if caught == len(faults) and all(ok for ok, _ in controls) else 1


if __name__ == "__main__":
    sys.exit(main())
