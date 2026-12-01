#!/usr/bin/env python3
"""Independent zero-shared-code exact-Q RAMSEY_DUAL_V2 SOS dual-gap verifier.

Uses Python stdlib Fraction arithmetic only (zero floating-point, zero bare asserts).

Scope (honest label): generic exact-Q SOS/Farkas infeasibility-certificate
verification plus PSD block verification. The checked object is an affine row
system (EQ_ROWS / LE_ROWS) over a rational box (BOUNDS) together with PSD blocks
(BLOCKS); `gap > 0` certifies that this encoded row system has no solution in the
box. Nothing here is Ramsey-specific: there is no flag-algebra reduction table,
no graph census, no external certificate file, and no unconditional Ramsey bound
is established by this verifier.

Soundness binding (RAMSEY_DUAL_V2 hardening over the earlier draft format):
every BLOCK carries an explicit monomial basis over the certificate variables.
The verifier expands sum_b m_b(x)^T Z_b m_b(x) exactly, requires the expansion
to be affine, and requires its constant and linear coefficients to match the
SDP_SUM line entry-for-entry BEFORE the dual objective (rhs, vec_a) is built
from the recomputed values. A certificate whose PSD blocks do not reproduce
the claimed SDP_SUM is rejected (SDP_BINDING_MISMATCH), so isolated trivially
PSD blocks can no longer be paired with an arbitrary objective constant.

Because each Z_b is PSD, the SOS is nonnegative on all of R^n; an affine
function bounded below on R^n is constant, so a valid affine SOS reduction is
necessarily constant and the SDP_SUM sparse vector is zero.

The final gap identity is an EXACT ALGEBRAIC CONSISTENCY CHECK, not an
independent non-algebraic check. Writing rhs0 = sum_eq y*b - sum_le y*b and
a0 = sum_eq y*v - sum_le y*v for the row accumulations, the parser builds
rhs = rhs0 - SOS_const and vec_a = a0 + SOS_vec, while row-wise evaluation gives
eq_residual(x) + le_residual(x) = rhs0 - a0.x and the affine SOS gives
SOS(x) = SOS_const + SOS_vec.x. Hence for EVERY x (in particular at the box
optimizer x*, the maximizer of vec_a.x over the box):

    rhs - vec_a.x = eq_residual(x) + le_residual(x) - SOS(x)

so `gap == eq_residual(x*) + le_residual(x*) - SOS(x*)` is the same rational
number re-associated in a different order, and it holds by construction once
the SDP binding check has passed. Its role is witness evaluation / consistency:
it confirms that the accumulated objective (rhs, vec_a) agrees exactly, in Q,
with the per-row dual residuals and the per-monomial SOS value at the explicit
witness point x*. It contributes no evidence independent of the PSD oracle
checks (DD / LDLT), the affine SOS-to-SDP_SUM binding, y >= 0 on LE rows, and
gap > 0, and it cannot detect an internally consistent forgery.

Those other checks carry the soundness content: for any box point satisfying the
EQ rows and the LE rows, eq_residual = 0, le_residual <= 0 and SOS >= 0, so
rhs - vec_a.x <= 0 and therefore gap = rhs - max_box vec_a.x <= 0. A strictly
positive gap thus refutes feasibility of the encoded row system on the box.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import json
import sys

MAX_NVARS = 4096
MAX_ROWS = 65536
MAX_BLOCKS = 4096
MAX_DIM = 256
MAX_BITS = 1024
MAX_MONOMIAL_DEG = 8
MAX_INT_DIGITS = 1024


def eval_quadform_rat(mat: list[list[Fraction]], vec: list[Fraction]) -> Fraction:
    """Compute x^T M x using exact Fraction arithmetic."""
    n = len(mat)
    total = Fraction(0)
    for i in range(n):
        for j in range(n):
            total += mat[i][j] * vec[i] * vec[j]
    return total


def verify_dual_text(text: str) -> dict[str, object]:
    """Independent Fraction-based RAMSEY_DUAL_V2 verifier (zero shared code)."""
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
        body = tok.lstrip("-")
        if tok != "0" and not (body.isdigit() and not body.startswith("0")):
            raise ValueError(f"BAD_INT:{tok}")
        if len(body) > MAX_INT_DIGITS:
            raise ValueError(f"INT_TOO_LONG:{len(body)}")
        return int(tok)

    def take_frac() -> Fraction:
        n = take_int()
        d = take_int()
        if d <= 0:
            raise ValueError(f"BAD_DEN:{d}")
        return Fraction(n, d)

    if take() != "RAMSEY_DUAL_V2":
        raise ValueError("BAD_MAGIC")
    thm = take()
    nv, neq, nle, nblk = take_int(), take_int(), take_int(), take_int()
    if not 1 <= nv <= MAX_NVARS:
        raise ValueError(f"BAD_NVARS:{nv}")
    if not 0 <= neq <= MAX_ROWS:
        raise ValueError(f"BAD_NEQ:{neq}")
    if not 0 <= nle <= MAX_ROWS:
        raise ValueError(f"BAD_NLE:{nle}")
    if not 0 <= nblk <= MAX_BLOCKS:
        raise ValueError(f"BAD_NBLK:{nblk}")
    if take() != "BOUNDS":
        raise ValueError("NO_BOUNDS")
    bounds = [(take_frac(), take_frac()) for _ in range(nv)]
    for lo, hi in bounds:
        if lo > hi:
            raise ValueError("BAD_BOUNDS")

    vec_a = [Fraction(0)] * nv
    rhs = Fraction(0)
    Row = tuple[Fraction, Fraction, list[tuple[int, Fraction]]]
    eq_rows: list[Row] = []
    le_rows: list[Row] = []

    if take() != "EQ_ROWS":
        raise ValueError("NO_EQ")
    for _ in range(neq):
        b, y, nnz = take_frac(), take_frac(), take_int()
        if not 0 <= nnz <= nv:
            raise ValueError(f"BAD_EQ_NNZ:{nnz}")
        rhs += y * b
        entries: list[tuple[int, Fraction]] = []
        last = -1
        for _ in range(nnz):
            c, v = take_int(), take_frac()
            if c <= last or c >= nv:
                raise ValueError("BAD_EQ_COL")
            last = c
            vec_a[c] += y * v
            entries.append((c, v))
        eq_rows.append((b, y, entries))

    if take() != "LE_ROWS":
        raise ValueError("NO_LE")
    for _ in range(nle):
        b, y, nnz = take_frac(), take_frac(), take_int()
        if y < 0:
            raise ValueError("NEG_Y_LE")
        if not 0 <= nnz <= nv:
            raise ValueError(f"BAD_LE_NNZ:{nnz}")
        rhs -= y * b
        entries = []
        last = -1
        for _ in range(nnz):
            c, v = take_int(), take_frac()
            if c <= last or c >= nv:
                raise ValueError("BAD_LE_COL")
            last = c
            vec_a[c] -= y * v
            entries.append((c, v))
        le_rows.append((b, y, entries))

    if take() != "SDP_SUM":
        raise ValueError("NO_SDP")
    sdp_const = take_frac()
    snnz = take_int()
    if not 0 <= snnz <= nv:
        raise ValueError(f"BAD_SDP_NNZ:{snnz}")
    sdp_vec = [Fraction(0)] * nv
    last = -1
    for _ in range(snnz):
        c, v = take_int(), take_frac()
        if c <= last or c >= nv:
            raise ValueError("BAD_SDP_COL")
        last = c
        sdp_vec[c] = v

    if take() != "BLOCKS":
        raise ValueError("NO_BLOCKS")
    dd_blocks = 0
    ldlt_blocks = 0
    sos_poly: dict[tuple[int, ...], Fraction] = {}
    for _ in range(nblk):
        if take() != "BLOCK":
            raise ValueError("NO_BLOCK")
        bname = take()
        dim, den, bits = take_int(), take_int(), take_int()
        if not 1 <= dim <= MAX_DIM:
            raise ValueError(f"BAD_BLK_DIM:{bname}:{dim}")
        if den <= 0:
            raise ValueError(f"BAD_BLK:{bname}")
        if bits != -1 and not 0 <= bits <= MAX_BITS:
            raise ValueError(f"BAD_BITS:{bits}")
        monomials: list[tuple[Fraction, tuple[int, ...]]] = []
        for _ in range(dim):
            scale = take_frac()
            deg = take_int()
            if not 0 <= deg <= MAX_MONOMIAL_DEG:
                raise ValueError(f"BAD_MONOMIAL_DEG:{bname}:{deg}")
            mvars: list[int] = []
            last = -1
            for _ in range(deg):
                c = take_int()
                if c <= last or c >= nv:
                    raise ValueError(f"BAD_MONOMIAL_VAR:{bname}:{c}")
                last = c
                mvars.append(c)
            monomials.append((scale, tuple(mvars)))
        tri = dim * (dim + 1) // 2
        z_up = [take_int() for _ in range(tri)]
        z_mat = [[Fraction(0)] * dim for _ in range(dim)]
        u = 0
        for i in range(dim):
            for j in range(i, dim):
                val = Fraction(z_up[u], den)
                z_mat[i][j] = val
                z_mat[j][i] = val
                u += 1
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
                    val = z_mat[i][j] - Fraction(dot, 1 << (2 * bits))
                    r_mat[i][j] = val
                    r_mat[j][i] = val
                    u += 1
            for i in range(dim):
                off = sum(abs(r_mat[i][j]) for j in range(dim) if j != i)
                if r_mat[i][i] < off:
                    raise ValueError(f"ORACLE_DD_FAIL:{bname}:{i}")
            dd_blocks += 1
        else:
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
                    if lhs != z_mat[i][j]:
                        raise ValueError(f"ORACLE_LDLT_MISMATCH:{bname}")
                    u += 1
            ldlt_blocks += 1
        for i in range(dim):
            for j in range(i, dim):
                coeff = z_mat[i][j] * (1 if i == j else 2)
                if coeff == 0:
                    continue
                si, vi = monomials[i]
                sj, vj = monomials[j]
                key = tuple(sorted(vi + vj))
                sos_poly[key] = sos_poly.get(key, Fraction(0)) + coeff * si * sj

    if pos != len(parts):
        raise ValueError("TRAILING")

    sos_const = Fraction(0)
    sos_vec = [Fraction(0)] * nv
    for key, coeff in sos_poly.items():
        if coeff == 0:
            continue
        if len(key) == 0:
            sos_const = coeff
        elif len(key) == 1:
            sos_vec[key[0]] += coeff
        else:
            raise ValueError(f"SOS_NONAFFINE_RESIDUE:{len(key)}")

    if sos_const != sdp_const:
        raise ValueError("SDP_BINDING_MISMATCH:const")
    for c in range(nv):
        if sos_vec[c] != sdp_vec[c]:
            raise ValueError(f"SDP_BINDING_MISMATCH:var:{c}")

    rhs -= sos_const
    for c in range(nv):
        vec_a[c] += sos_vec[c]

    upper = sum(vec_a[j] * (bounds[j][1] if vec_a[j] > 0 else bounds[j][0]) for j in range(nv) if vec_a[j] != 0)
    gap = rhs - upper
    if gap <= 0:
        raise ValueError("NONPOS_GAP")

    x_star = [bounds[j][1] if vec_a[j] > 0 else bounds[j][0] for j in range(nv)]
    sos_slack = Fraction(0)
    for key, coeff in sos_poly.items():
        val = coeff
        for v in key:
            val *= x_star[v]
        sos_slack += val
    if sos_slack < 0:
        raise ValueError("NEGATIVE_SOS_SLACK")
    eq_res = Fraction(0)
    for b, y, entries in eq_rows:
        ax = sum(v * x_star[c] for c, v in entries)
        eq_res += y * (b - ax)
    le_res = Fraction(0)
    for b, y, entries in le_rows:
        ax = sum(v * x_star[c] for c, v in entries)
        le_res += y * (ax - b)
    if gap != eq_res + le_res - sos_slack:
        raise ValueError("FARKAS_GAP_BINDING_MISMATCH")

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
        "sos_slack": sos_slack,
    }


def make_sample_dual_text() -> str:
    """Return a minimal valid RAMSEY_DUAL_V2 certificate with 1 DD + 1 LDLT block.

    Each block carries an explicit constant monomial basis; the exact SOS
    expansion 29/16 + 7/16 = 9/4 must reproduce the SDP_SUM constant.
    """
    return " ".join([
        "RAMSEY_DUAL_V2", "SAMPLE_DUAL_GAP", "2", "1", "1", "2",
        "BOUNDS", "0", "1", "1", "1", "0", "1", "2", "1",
        "EQ_ROWS", "5", "1", "1", "1", "1", "0", "1", "1",
        "LE_ROWS", "2", "1", "1", "2", "1", "1", "1", "1",
        "SDP_SUM", "9", "4", "0",
        "BLOCKS",
        "BLOCK", "blk_dd", "2", "1", "1",
        "1", "2", "0",
        "1", "4", "0",
        "4", "2", "5",
        "4", "2", "3",
        "BLOCK", "blk_ldlt", "2", "2", "-1",
        "1", "4", "0",
        "1", "4", "0",
        "4", "2", "6",
        "2", "1", "5", "2",
        "1", "2",
    ])


def run_check() -> dict[str, object]:
    """Run deterministic dual-gap verification check."""
    res = verify_dual_text(make_sample_dual_text())
    gap = res["gap"]
    sos_slack = res["sos_slack"]
    return {
        "study": "flag_dual_soundness_census",
        "overall_pass": True,
        "theorem": res["theorem"],
        "dd_blocks": res["dd_blocks"],
        "ldlt_blocks": res["ldlt_blocks"],
        "sample_gap_exact": f"{gap.numerator}/{gap.denominator}",
        "sos_slack_exact": f"{sos_slack.numerator}/{sos_slack.denominator}",
        "scope_boundary": "self_contained_algebraic_dual_gap_only_no_external_census_files",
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
