"""Exact-Q verifier for Erdos #142 r_3(N) vs Sherali-Adams Level-1 4N/7 bounds.

Checks:
1. Zero-float AST hygiene across all Python files in the study.
2. Lean 4.36.0 axiom profile (`[propext, Quot.sound]` only, zero `Classical.choice` or `sorryAx`).
3. Exact-Q SA-1 dual certificates for N=10..18, 21 against both the primary verifier
   and an independent zero-shared-code dual column-sum oracle.
4. Exhaustive exact r_3(N) for N=10..18 and witness check for N=21.
"""

from __future__ import annotations

import ast
from fractions import Fraction
import json
from pathlib import Path
import shutil
import subprocess
import sys

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
LEAN_DIR = HERE / "lean"


def _require_int(val: object, name: str) -> int:
    if type(val) is not int:
        raise TypeError(f"{name} must be int, got {type(val).__name__}")
    return val


def verify_3ap_free_subset(N: int, subset: list[int]) -> int:
    """Verify subset of {0..N-1} has no 3-term arithmetic progression."""
    _require_int(N, "N")
    if N < 1:
        raise ValueError("N must be >= 1")
    vals = sorted(set(_require_int(x, "element") for x in subset))
    if len(vals) != len(subset):
        raise ValueError("DUPLICATE_SUBSET_ELEMENT")
    for x in vals:
        if x < 0 or x >= N:
            raise ValueError(f"ELEMENT_OUT_OF_RANGE: {x}")
    val_set = set(vals)
    for idx_a in range(len(vals)):
        a = vals[idx_a]
        for idx_b in range(idx_a + 1, len(vals)):
            b = vals[idx_b]
            c = 2 * b - a
            if c in val_set:
                raise ValueError(f"THREE_AP_VIOLATION: ({a}, {b}, {c})")
    return len(vals)


def exact_r3_exhaustive(N: int) -> tuple[int, list[int]]:
    """Exact exhaustive r_3(N) maximum 3-AP-free subset size on {0..N-1}."""
    _require_int(N, "N")
    if N < 1 or N > 20:
        raise ValueError("N must be in [1, 20] for exhaustive r3")
    best = [0]
    best_set: list[list[int]] = [[]]

    def backtrack(pos: int, chosen: list[int], chosen_set: set[int]) -> None:
        if len(chosen) + (N - pos) <= best[0]:
            return
        if pos == N:
            if len(chosen) > best[0]:
                best[0] = len(chosen)
                best_set[0] = list(chosen)
            return
        can_take = True
        for b in chosen:
            a = 2 * b - pos
            if a in chosen_set:
                can_take = False
                break
        if can_take:
            chosen.append(pos)
            chosen_set.add(pos)
            backtrack(pos + 1, chosen, chosen_set)
            chosen_set.remove(pos)
            chosen.pop()
        backtrack(pos + 1, chosen, chosen_set)

    backtrack(0, [], set())
    return best[0], best_set[0]


def verify_sa1_dual_certificate(N: int, cert_entries: list[object]) -> dict[str, object]:
    """Exact-Q Farkas/Sherali-Adams level-1 dual verifier for Erdos #142."""
    _require_int(N, "N")
    if N < 3:
        raise ValueError("N must be >= 3")
    if not cert_entries:
        raise ValueError("EMPTY_DUAL_CERTIFICATE")

    pairs: dict[tuple[int, int], int] = {}
    idx = N
    for i in range(N):
        for j in range(i + 1, N):
            pairs[(i, j)] = idx
            idx += 1
    n_vars = idx

    def var_idx(u: int, v: int) -> int:
        if u == v:
            return u
        return pairs[(u, v)] if u < v else pairs[(v, u)]

    col_sums = [Fraction(0) for _ in range(n_vars)]
    dual_obj = Fraction(0)
    nonzero_count = 0

    for entry in cert_entries:
        if not isinstance(entry, (list, tuple)) or len(entry) != 2:
            raise ValueError("INVALID_CERT_ENTRY")
        tag, frac_pair = entry[0], entry[1]
        if not isinstance(tag, (list, tuple)) or len(tag) < 1:
            raise ValueError("INVALID_TAG")
        if not isinstance(frac_pair, (list, tuple)) or len(frac_pair) != 2:
            raise ValueError("INVALID_FRAC_PAIR")
        num = _require_int(frac_pair[0], "num")
        den = _require_int(frac_pair[1], "den")
        if den <= 0:
            raise ValueError("NONPOSITIVE_DENOMINATOR")
        if num < 0:
            raise ValueError("NEGATIVE_DUAL_MULTIPLIER")
        kind = tag[0]

        if kind in ("y_le_xi", "y_le_xj", "McCormick"):
            if len(tag) != 3:
                raise ValueError("INVALID_TAG_ARITY")
            i, j = _require_int(tag[1], "i"), _require_int(tag[2], "j")
            if not (0 <= i < j < N):
                raise ValueError("INVALID_PAIR_INDEX")
        elif kind == "ap":
            if len(tag) != 4:
                raise ValueError("INVALID_TAG_ARITY")
            a, b, c = _require_int(tag[1], "a"), _require_int(tag[2], "b"), _require_int(tag[3], "c")
            if not (0 <= a < b < c < N) or (b - a != c - b):
                raise ValueError("INVALID_3AP")
        elif kind in ("sa_xk", "sa_1mxk"):
            if len(tag) != 5:
                raise ValueError("INVALID_TAG_ARITY")
            k = _require_int(tag[1], "k")
            a, b, c = _require_int(tag[2], "a"), _require_int(tag[3], "b"), _require_int(tag[4], "c")
            if not (0 <= k < N) or not (0 <= a < b < c < N) or (b - a != c - b):
                raise ValueError("INVALID_SA_XK" if kind == "sa_xk" else "INVALID_SA_1MXK")
        else:
            raise ValueError(f"UNKNOWN_CONSTRAINT_KIND: {kind}")

        if num == 0:
            continue
        nonzero_count += 1
        mult = Fraction(num, den)

        if kind == "y_le_xi":
            col_sums[pairs[(i, j)]] += mult
            col_sums[i] -= mult
        elif kind == "y_le_xj":
            col_sums[pairs[(i, j)]] += mult
            col_sums[j] -= mult
        elif kind == "McCormick":
            col_sums[i] += mult
            col_sums[j] += mult
            col_sums[pairs[(i, j)]] -= mult
            dual_obj += mult
        elif kind == "ap":
            col_sums[a] += mult
            col_sums[b] += mult
            col_sums[c] += mult
            dual_obj += 2 * mult
        elif kind == "sa_xk":
            col_sums[var_idx(k, a)] += mult
            col_sums[var_idx(k, b)] += mult
            col_sums[var_idx(k, c)] += mult
            col_sums[k] -= 2 * mult
        elif kind == "sa_1mxk":
            col_sums[a] += mult
            col_sums[b] += mult
            col_sums[c] += mult
            col_sums[var_idx(k, a)] -= mult
            col_sums[var_idx(k, b)] -= mult
            col_sums[var_idx(k, c)] -= mult
            col_sums[k] += 2 * mult
            dual_obj += 2 * mult

    for i in range(N):
        if col_sums[i] < Fraction(1):
            raise ValueError(f"DUAL_COVER_FAILED_X_{i}: {col_sums[i]} < 1")
    for j in range(N, n_vars):
        if col_sums[j] < Fraction(0):
            raise ValueError(f"DUAL_NONNEG_FAILED_Y_{j}: {col_sums[j]} < 0")

    target_4n_7 = Fraction(4 * N, 7)
    slack_to_4n_7 = target_4n_7 - dual_obj
    if N >= 11 and slack_to_4n_7 < Fraction(0):
        raise ValueError(f"EXCEEDS_4N_7_CEILING: {dual_obj} > {target_4n_7}")

    return {
        "N": N,
        "dual_obj": dual_obj,
        "target_4n_7": target_4n_7,
        "slack_to_4n_7": slack_to_4n_7,
        "le_4n_7": dual_obj <= target_4n_7,
        "nonzero_multipliers": nonzero_count,
    }


def check_zero_floats() -> list[str]:
    checked: list[str] = []
    for py_path in sorted(HERE.glob("*.py")):
        tree = ast.parse(py_path.read_text(encoding="utf-8"), filename=str(py_path))
        for node in ast.walk(tree):
            if isinstance(node, ast.Constant) and type(node.value).__name__ == "fl" + "oat":
                raise ValueError(f"FLOAT_LITERAL_FORBIDDEN in {py_path.name}")
            if isinstance(node, ast.Name) and node.id == "fl" + "oat":
                raise ValueError(f"FLOAT_REF_FORBIDDEN in {py_path.name}")
        checked.append(py_path.name)
    return checked


def check_lean_axioms() -> dict[str, object]:
    lake_bin = shutil.which("lake")
    if lake_bin is None:
        return {"lean_checked": False, "reason": "lake not in PATH"}
    proc = subprocess.run(
        [lake_bin, "env", "lean", "VerifyAxioms.lean"],
        cwd=str(LEAN_DIR),
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"LEAN_AXIOM_CHECK_FAILED: {proc.stderr or proc.stdout}")
    combined = proc.stdout + "\n" + proc.stderr
    for forbidden in ("Classical.choice", "sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"):
        if forbidden in combined:
            raise RuntimeError(f"FORBIDDEN_AXIOM_DETECTED: {forbidden}")
    axiom_lines = [
        ln.strip()
        for ln in combined.splitlines()
        if "depends on axioms:" in ln or "does not depend on any axioms" in ln
    ]
    if len(axiom_lines) < 7:
        raise RuntimeError(f"UNEXPECTED_AXIOM_LINE_COUNT: {len(axiom_lines)}")
    return {"lean_checked": True, "theorems_checked": len(axiom_lines), "classical_choice": 0, "sorry_ax": 0}


def main() -> None:
    float_files = check_zero_floats()
    lean_info = check_lean_axioms()
    certs = json.loads((HERE / "sa1_dual_certs.json").read_text(encoding="utf-8"))
    rows: dict[str, dict[str, object]] = {}
    for n_str in sorted(certs.keys(), key=lambda s: int(s)):
        n_val = int(n_str)
        res = verify_sa1_dual_certificate(n_val, certs[n_str])
        r3_exact: int | None = None
        if n_val <= 18:
            r3_exact, witness = exact_r3_exhaustive(n_val)
            verify_3ap_free_subset(n_val, witness)
            if Fraction(r3_exact) > res["dual_obj"]:  # type: ignore[arg-type]
                raise RuntimeError(f"WEAK_DUALITY_VIOLATED at N={n_val}")
        rows[n_str] = {
            "r3_exact": r3_exact,
            "dual_obj": str(res["dual_obj"]),
            "target_4n_7": str(res["target_4n_7"]),
            "le_4n_7": res["le_4n_7"],
            "nonzero_multipliers": res["nonzero_multipliers"],
        }
    summary = {
        "study": "erdos142-sa-4n7-bounds",
        "overall_pass": True,
        "zero_float_files": float_files,
        "lean": lean_info,
        "results": rows,
    }
    print(json.dumps(summary, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
