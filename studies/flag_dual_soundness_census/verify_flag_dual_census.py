#!/usr/bin/env python3
"""Independent zero-shared-code exact-Q RAMSEY_DUAL_V1 & flag-algebra PSD dual-gap verifier.

Uses Python stdlib Fraction arithmetic only (zero floating-point, zero bare asserts).
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import json
import sys


def eval_quadform_rat(mat: list[list[Fraction]], vec: list[Fraction]) -> Fraction:
    """Compute x^T M x using exact Fraction arithmetic."""
    n = len(mat)
    total = Fraction(0)
    for i in range(n):
        for j in range(n):
            total += mat[i][j] * vec[i] * vec[j]
    return total


def verify_dual_text(text: str) -> dict[str, object]:
    """Independent Fraction-based RAMSEY_DUAL_V1 verifier (zero shared code)."""
    if "\r" in text:
        raise ValueError("CRLF_FORBIDDEN")
    parts = text.split()
    pos = 0

    def take() -> str:
        nonlocal pos
        if pos >= len(parts):
            raise ValueError("EOF")
        tok = parts[pos]
        pos += 1
        return tok

    def take_int() -> int:
        tok = take()
        if tok != "0" and not (tok.lstrip("-").isdigit() and not tok.lstrip("-").startswith("0")):
            raise ValueError(f"BAD_INT:{tok}")
        return int(tok)

    def take_frac() -> Fraction:
        n = take_int()
        d = take_int()
        if d <= 0:
            raise ValueError(f"BAD_DEN:{d}")
        return Fraction(n, d)

    if take() != "RAMSEY_DUAL_V1":
        raise ValueError("BAD_MAGIC")
    thm = take()
    nv, neq, nle, nblk = take_int(), take_int(), take_int(), take_int()
    if nv < 1:
        raise ValueError(f"BAD_NVARS:{nv}")
    if take() != "BOUNDS":
        raise ValueError("NO_BOUNDS")
    bounds = [(take_frac(), take_frac()) for _ in range(nv)]
    for lo, hi in bounds:
        if lo > hi:
            raise ValueError("BAD_BOUNDS")

    vec_a = [Fraction(0)] * nv
    rhs = Fraction(0)

    if take() != "EQ_ROWS":
        raise ValueError("NO_EQ")
    for _ in range(neq):
        b, y, nnz = take_frac(), take_frac(), take_int()
        rhs += y * b
        last = -1
        for _ in range(nnz):
            c, v = take_int(), take_frac()
            if c <= last or c >= nv:
                raise ValueError("BAD_EQ_COL")
            last = c
            vec_a[c] += y * v

    if take() != "LE_ROWS":
        raise ValueError("NO_LE")
    for _ in range(nle):
        b, y, nnz = take_frac(), take_frac(), take_int()
        if y < 0:
            raise ValueError("NEG_Y_LE")
        rhs -= y * b
        last = -1
        for _ in range(nnz):
            c, v = take_int(), take_frac()
            if c <= last or c >= nv:
                raise ValueError("BAD_LE_COL")
            last = c
            vec_a[c] -= y * v

    if take() != "SDP_SUM":
        raise ValueError("NO_SDP")
    rhs -= take_frac()
    snnz = take_int()
    last = -1
    for _ in range(snnz):
        c, v = take_int(), take_frac()
        if c <= last or c >= nv:
            raise ValueError("BAD_SDP_COL")
        last = c
        vec_a[c] += v

    if take() != "BLOCKS":
        raise ValueError("NO_BLOCKS")
    dd_blocks = 0
    ldlt_blocks = 0
    for _ in range(nblk):
        if take() != "BLOCK":
            raise ValueError("NO_BLOCK")
        bname = take()
        dim, den, bits = take_int(), take_int(), take_int()
        if dim < 1 or den <= 0:
            raise ValueError(f"BAD_BLK:{bname}")
        tri = dim * (dim + 1) // 2
        z_up = [take_int() for _ in range(tri)]
        if bits >= 0:
            l_lo = [take_int() for _ in range(tri)]
            l_rows: list[list[int]] = []
            k = 0
            for i in range(dim):
                l_rows.append(l_lo[k : k + i + 1])
                k += i + 1
            r_mat = [[Fraction(0)] * dim for _ in range(dim)]
            u = 0
            for i in range(dim):
                for j in range(i, dim):
                    dot = sum(l_rows[i][t] * l_rows[j][t] for t in range(i + 1))
                    val = Fraction(z_up[u], den) - Fraction(dot, 1 << (2 * bits))
                    r_mat[i][j] = val
                    r_mat[j][i] = val
                    u += 1
            for i in range(dim):
                off = sum(abs(r_mat[i][j]) for j in range(dim) if j != i)
                if r_mat[i][i] < off:
                    raise ValueError(f"ORACLE_DD_FAIL:{bname}:{i}")
            dd_blocks += 1
        elif bits == -1:
            d_vec = [take_frac() for _ in range(dim)]
            if any(dk < 0 for dk in d_vec):
                raise ValueError(f"ORACLE_LDLT_NEG:{bname}")
            l_strict = [take_frac() for _ in range(dim * (dim - 1) // 2)]
            l_mat = [[Fraction(1) if i == j else Fraction(0) for j in range(dim)] for i in range(dim)]
            p = 0
            for i in range(1, dim):
                for j in range(i):
                    l_mat[i][j] = l_strict[p]
                    p += 1
            u = 0
            for i in range(dim):
                for j in range(i, dim):
                    lhs = sum(l_mat[i][t] * d_vec[t] * l_mat[j][t] for t in range(i + 1))
                    if lhs != Fraction(z_up[u], den):
                        raise ValueError(f"ORACLE_LDLT_MISMATCH:{bname}")
                    u += 1
            ldlt_blocks += 1
        else:
            raise ValueError(f"BAD_BITS:{bits}")

    if pos != len(parts):
        raise ValueError("TRAILING")

    upper = sum(vec_a[j] * (bounds[j][1] if vec_a[j] > 0 else bounds[j][0]) for j in range(nv) if vec_a[j] != 0)
    gap = rhs - upper
    if gap <= 0:
        raise ValueError("NONPOS_GAP")
    return {
        "theorem": thm,
        "n_vars": nv,
        "n_eq": neq,
        "n_le": nle,
        "n_blocks": nblk,
        "dd_blocks": dd_blocks,
        "ldlt_blocks": ldlt_blocks,
        "gap": gap,
        "rhs": rhs,
        "upper": upper,
    }


def make_sample_dual_text() -> str:
    """Return a minimal valid RAMSEY_DUAL_V1 certificate with 1 DD + 1 LDLT block."""
    return " ".join([
        "RAMSEY_DUAL_V1", "SAMPLE_DUAL_GAP", "2", "1", "1", "2",
        "BOUNDS", "0", "1", "1", "1", "0", "1", "2", "1",
        "EQ_ROWS", "5", "1", "1", "1", "1", "0", "1", "1",
        "LE_ROWS", "2", "1", "1", "2", "1", "1", "1", "1",
        "SDP_SUM", "1", "4", "2", "0", "1", "2", "1", "3", "2",
        "BLOCKS",
        "BLOCK", "blk_dd", "2", "1", "1",
        "4", "2", "5",
        "4", "2", "3",
        "BLOCK", "blk_ldlt", "2", "2", "-1",
        "4", "2", "6",
        "2", "1", "5", "2",
        "1", "2",
    ])


def run_check() -> dict[str, object]:
    """Run deterministic dual-gap verification check."""
    res = verify_dual_text(make_sample_dual_text())
    gap = res["gap"]
    assert_gap = f"{gap.numerator}/{gap.denominator}"  # Fraction formatted
    return {
        "study": "flag_dual_soundness_census",
        "overall_pass": True,
        "theorem": res["theorem"],
        "dd_blocks": res["dd_blocks"],
        "ldlt_blocks": res["ldlt_blocks"],
        "sample_gap_exact": assert_gap,
        "scope_boundary": "algebraic_dual_gap_only_conditional_on_external_mckay_census",
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Independent exact-Q flag-dual verifier")
    parser.add_argument("--check", action="store_true", help="Emit deterministic JSON receipt")
    args = parser.parse_args(argv)
    if args.check:
        print(json.dumps(run_check(), indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
