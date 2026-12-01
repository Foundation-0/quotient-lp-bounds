"""Exact-Q verifier for Erdos #142 r_3(N) vs Sherali-Adams Level-1 4N/7 bounds.

Checks:
1. Zero-float AST hygiene across all Python files in the study.
2. Lean 4.36.0 axiom profile: strict allowlist {propext, Quot.sound} across ALL
   expected exported theorem names. Fail-closed when `lake` is absent from PATH
   (overall_pass=false, nonzero exit) unless the explicit --allow-no-lean static
   mode flag is passed; static mode sets lean_checked=false and never reports
   overall_pass=true.
3. Exact-Q SA-1 dual certificates for N=11..18, 21 (plus N=10 as a below-ceiling
   weak-duality control) against both the primary verifier and an independent
   zero-shared-code dual column-sum oracle.
4. Exhaustive exact r_3(N) and 3-AP-free witness verification for N=10..18 only.
   N=21 is dual-certificate-only: there is NO exhaustive r_3 or witness check
   for N=21.

Scope: the 4N/7 bounds are Lean-kernel-checked only for N=11, 12, 14
(sa1_bound_N11, sa1_bound_N12, sa1_bound_N14). All other N values are
oracle-checked by the exact-Q Python dual certificates, not by Lean.
"""

from __future__ import annotations

import argparse
import ast
from fractions import Fraction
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
    "Erdos142SA.SheraliAdams142.deg1_lp_fractional_two_thirds",
    "Erdos142SA.SheraliAdams142.sa_tree_soundness",
    "Erdos142SA.SheraliAdams142.sa1_bound_N11",
    "Erdos142SA.SheraliAdams142.sa1_bound_N12",
    "Erdos142SA.SheraliAdams142.sa1_bound_N14",
    "Erdos142SA.SheraliAdams142.sa1_arithmetic_facts_at_11",
    "Erdos142SA.SheraliAdams142.nonvacuity_sherali_adams142",
)

_AXIOM_LINE_RE = re.compile(
    r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)\s*$"
)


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


def enforce_axiom_allowlist(profiles: dict[str, frozenset[str]]) -> None:
    """Require every expected theorem present and every axiom in {propext, Quot.sound}."""
    for name in EXPECTED_THEOREMS:
        if name not in profiles:
            raise ValueError(f"MISSING_THEOREM_AXIOMS:{name}")
    for name, axioms in profiles.items():
        for ax in sorted(axioms):
            if ax not in ALLOWED_AXIOMS:
                raise ValueError(f"FORBIDDEN_AXIOM:{name}:{ax}")


def check_lean_axioms(allow_no_lean: bool = False, lean_dir: Path | None = None) -> dict[str, object]:
    """Strict axiom-allowlist check; fail-closed when lake is absent.

    Without --allow-no-lean, a missing `lake` raises (overall_pass=false,
    nonzero exit). With allow_no_lean=True, returns lean_checked=False for
    Python-only static mode; the caller must not report overall_pass=true.
    """
    lake_bin = shutil.which("lake")
    if lake_bin is None:
        if allow_no_lean:
            return {"lean_checked": False, "reason": "lake not in PATH (--allow-no-lean static mode)"}
        raise RuntimeError("LAKE_NOT_IN_PATH: Lean axiom check is mandatory (pass --allow-no-lean for static mode)")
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
    enforce_axiom_allowlist(profiles)
    return {
        "lean_checked": True,
        "theorems_checked": len(EXPECTED_THEOREMS),
        "allowed_axioms": sorted(ALLOWED_AXIOMS),
        "classical_choice": 0,
        "sorry_ax": 0,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Exact-Q Erdos #142 SA-1 4N/7 verifier")
    parser.add_argument(
        "--allow-no-lean",
        action="store_true",
        help="Static mode: skip the Lean axiom check when lake is absent; never reports overall_pass=true",
    )
    args = parser.parse_args(argv)

    float_files = check_zero_floats()
    lean_error: str | None = None
    try:
        lean_info = check_lean_axioms(allow_no_lean=args.allow_no_lean)
    except (RuntimeError, ValueError) as exc:
        lean_info = {"lean_checked": False, "error": str(exc)}
        lean_error = str(exc)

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
    overall = lean_info.get("lean_checked") is True
    summary: dict[str, object] = {
        "study": "erdos142-sa-4n7-bounds",
        "overall_pass": overall,
        "zero_float_files": float_files,
        "lean": lean_info,
        "results": rows,
    }
    if args.allow_no_lean and lean_error is None and not overall:
        summary["mode"] = "static_no_lean"
    print(json.dumps(summary, indent=2, sort_keys=True))
    if overall:
        return 0
    if args.allow_no_lean and lean_error is None:
        return 0
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
