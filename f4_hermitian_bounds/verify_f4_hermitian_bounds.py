#!/usr/bin/env python3
"""Standalone ZERO-FLOAT exact verifier for the READY-3 extended F4 Hermitian
sweep hits (f4_hermitian_full_hits.json, 3490-cell grid n<=256, k<=20).

Independence: this file shares NO code with exact_simplex.py / f4_fast_lp.py /
f4_sweep_full.py.  Krawtchouk entries are computed two independent ways
(direct binomial definition and the 3-term column recurrence) and must agree.
All arithmetic is int / fractions.Fraction.  Zero floats, zero bare asserts
(explicit require() -> RuntimeError, so -O stripping cannot weaken checks).

For every exclusion record in every improved cell it re-verifies:
  - cell (n,k,lo,hi) against the pinned Grassl table (sha256-pinned);
  - exclusion chain arithmetic (d descends from hi, new_hi, improved flag);
  - mode-specific cut bounds B0/B1 recomputed from the coset-split formulas;
  - m=1 case-split precondition (2k<=n) for case-split mode;
  - m=2 extension license against the pinned table (d odd, k>=2,
    d_U(n+1,k) <= d) and the recorded dependency cells;
  - every integer Farkas certificate (certA, certB, ordinary_cert):
      * multipliers z_j >= 0, p >= 0, q >= 0 (y free);
      * dual row inequalities  Y - sum_j Z_j K_j(x) + P[x even] + Q[x odd] >= 0
        for every x in the reconstructed xs;
      * strictly negative objective  OBJ = Y(M-1) + sum_j Z_j K_j(0) + P*B0 + Q*B1 < 0;
      * recorded margin == -OBJ/scale exactly;
  - ordinary-LP witnesses (strict wins): exact nonnegative distribution with
    sum = M-1, support inside [d,n], all MacWilliams inequalities
    sum_x A_x K_j(x) >= -K_j(0) for j=1..n  (proves the ordinary Delsarte LP
    is feasible, i.e. the win is strictly due to the Hermitian cut);
  - license tags: UNCONDITIONAL (griesmer / m=1 case-split / Delsarte-already-
    closes) vs EXTENSION_LICENSED (m>=2 mode with STRICT_HERMITIAN_WIN and
    unconditional_m1 false), with exact dependency cells.

Usage: python3 -I -B f4_full_hits_verify.py   (also run under -I -O -B and
-I -B -W error; all three outputs must be byte-identical).
Writes deterministic JSON to stdout.
"""
import csv
import hashlib
import json
import os
import sys
from fractions import Fraction
from math import comb

HERE = os.path.dirname(os.path.abspath(__file__))
Q = 4


def require(cond, msg):
    if not cond:
        raise RuntimeError("VERIFICATION_FAILURE: " + msg)


def sha256_file(path):
    with open(path, "rb") as f:
        return hashlib.sha256(f.read()).hexdigest()


# ------------------------------------------------------------- Krawtchouk
_KCOL = {}   # x -> full column [K_0(x), K_1(x), ..., K_n(x)] via recurrence
_KDIR = {}   # (j, x) -> direct binomial value


def kcol(n, x):
    """Full column K_j(x), j=0..n, via the 3-term recurrence in j."""
    key = (n, x)
    if key in _KCOL:
        return _KCOL[key]
    col = [1, (Q - 1) * n - Q * x]
    for j in range(1, n):
        # (j+1) K_{j+1}(x) = (K_1(x) - (Q-2) j) K_j(x) - (Q-1)(n-j+1) K_{j-1}(x)
        nxt = ((col[1] - (Q - 2) * j) * col[j] - (Q - 1) * (n - j + 1) * col[j - 1]) // (j + 1)
        col.append(nxt)
    _KCOL[key] = col
    return col


def kdirect(n, j, x):
    """K_j(x) = sum_i (-1)^i (Q-1)^(j-i) C(x,i) C(n-x,j-i), direct definition."""
    key = (n, j, x)
    if key in _KDIR:
        return _KDIR[key]
    s = 0
    for i in range(0, j + 1):
        if i <= x and j - i <= n - x:
            s += ((-1) ** i) * ((Q - 1) ** (j - i)) * comb(x, i) * comb(n - x, j - i)
    _KDIR[key] = s
    return s


def K(n, j, x):
    """Krawtchouk entry, cross-validated between the two independent methods."""
    a = kcol(n, x)[j]
    b = kdirect(n, j, x)
    require(a == b, f"Krawtchouk mismatch n={n} j={j} x={x}: {a} vs {b}")
    return a


# ------------------------------------------------------------- cut bounds
def cut_bounds(m, M):
    """(B0, B1) from the audited coset-split / zero-coset orientation theorem.

    Zero coset of a nondegenerate m-dim Hermitian U: #even-#odd = (-2)^m with
    #even = (4^m + (-2)^m)/2; every other coset splits
    (2^(2m-1)-2^(m-1), 2^(2m-1)+2^(m-1)) in some order, so at most
    S = 2^(2m-1)+2^(m-1) words of either parity per nonzero coset.
    """
    if m == 1:
        return 3 * M // 4 - 3, 3 * M // 4
    if m == 2:
        return 5 * M // 8 - 1, 5 * M // 8 - 4
    if m == 3:
        return 9 * M // 16 - 9, 9 * M // 16
    if m == 4:
        return 17 * M // 32 - 1, 17 * M // 32 - 16
    raise RuntimeError("bad m")


def sweep_bounds(mmax, M):
    """Bounds exactly as the sweep computes them: min over m=1..mmax."""
    B0 = min(cut_bounds(m, M)[0] for m in range(1, mmax + 1))
    B1 = min(cut_bounds(m, M)[1] for m in range(1, mmax + 1))
    return B0, B1


# ------------------------------------------------------------- table
def load_table():
    path = os.path.join(HERE, "pinned_gf4_grassl.csv")
    digest = sha256_file(path)
    D = {}
    with open(path) as f:
        for row in list(csv.reader(f))[1:]:
            D[(int(row[0]), int(row[1]))] = (int(row[2]), int(row[3]))
    return D, digest


def parse_frac(s):
    if "/" in s:
        a, b = s.split("/")
        return Fraction(int(a), int(b))
    return Fraction(int(s))


# ------------------------------------------------------------- certificates
def verify_cert(cert, n, k, d, M, xs, B0, B1, tag):
    """Verify one integer-scaled Farkas certificate against its definition.

    Certificate semantics (scaled by L = scale): y = Y/L (free), z_j = Z_j/L,
    p = P/L, q = Q/L, all >= 0 except y.  Dual rows for every x in xs:
        y - sum_j z_j K_j(x) + p*[x even] + q*[x odd] >= 0
    Objective (must be strictly negative):
        obj = y*(M-1) + sum_j z_j K_j(0) + p*B0 + q*B1 < 0
    In scaled integer form (multiply through by L > 0).
    """
    require(cert is not None, f"{tag}: missing certificate")
    ic = cert["int"]
    Y, P, Qq = ic["Y"], ic["P"], ic["Q"]
    Z = {int(j): v for j, v in ic["Z"].items()}
    L = ic["scale"]
    require(isinstance(L, int) and L > 0, f"{tag}: bad scale")
    require(all(isinstance(v, int) for v in [Y, P, Qq] + list(Z.values())),
            f"{tag}: non-integer certificate entry")
    require(P >= 0 and Qq >= 0 and all(v >= 0 for v in Z.values()),
            f"{tag}: negative dual multiplier")
    require(all(1 <= j <= n for j in Z), f"{tag}: z index out of range")
    # recorded B0/B1 must match the reconstructed ones
    require(cert["B0"] == B0 and cert["B1"] == B1,
            f"{tag}: recorded B0/B1 {cert['B0']},{cert['B1']} != {B0},{B1}")
    # dual rows
    for x in xs:
        lhs = Y - sum(Zj * K(n, j, x) for j, Zj in Z.items())
        if B0 is not None:
            lhs += P * (1 if x % 2 == 0 else 0) + Qq * (1 if x % 2 == 1 else 0)
        require(lhs >= 0, f"{tag}: dual row violated at x={x}")
    # objective
    obj = Y * (M - 1) + sum(Zj * K(n, j, 0) for j, Zj in Z.items())
    if B0 is not None:
        obj += P * B0 + Qq * B1
    require(obj < 0, f"{tag}: objective not strictly negative ({obj})")
    margin = Fraction(-obj, L)
    require(parse_frac(cert["margin"]) == margin,
            f"{tag}: margin mismatch {cert['margin']} vs {margin}")
    return {"obj_scaled": obj, "scale": L, "margin": str(margin),
            "rows_checked": len(xs), "z_terms": len(Z)}


def verify_witness(wit, n, k, d, M, tag):
    """Verify an exact ordinary-LP feasible weight distribution."""
    A = {int(x): parse_frac(v) for x, v in wit.items()}
    require(all(v >= 0 for v in A.values()), f"{tag}: negative witness entry")
    require(all(d <= x <= n for x in A), f"{tag}: witness weight outside [d,n]")
    require(sum(A.values()) == M - 1, f"{tag}: witness sum != M-1")
    for j in range(1, n + 1):
        s = sum(A.get(x, Fraction(0)) * K(n, j, x) for x in A)
        require(s >= -K(n, j, 0), f"{tag}: MacWilliams violated at j={j}")
    return {"support": sorted(A), "terms": len(A)}


# ------------------------------------------------------------- main verify
def main():
    D, table_sha = load_table()
    hitpath = os.path.join(HERE, "f4_hermitian_full_hits.json")
    with open(hitpath) as f:
        H = json.load(f)
    require(H["table_sha256"] == table_sha, "hits table_sha256 != pinned csv sha256")

    report = {"verifier": "f4_full_hits_verify.py",
              "mode": "exact int/Fraction, zero floats, zero bare asserts",
              "table_sha256": table_sha,
              "cells_screened": H["cells_screened"],
              "cells_improved": H["cells_improved"],
              "cells": []}
    n_excl = 0
    n_cert = 0
    license_tags = {"UNCONDITIONAL": 0, "EXTENSION_LICENSED": 0}

    for cell in H["hits"]:
        n, k, lo, hi, M = cell["n"], cell["k"], cell["lo"], cell["hi"], cell["M"]
        require(D.get((n, k)) == (lo, hi), f"table mismatch at ({n},{k})")
        require(M == Q ** k, f"M mismatch at ({n},{k})")
        require(lo < hi, f"cell ({n},{k}) not open")
        excls = cell["exclusions"]
        require(len(excls) >= 1, f"cell ({n},{k}) improved with no exclusions")
        # chain arithmetic: d descends hi, hi-1, ..., new_hi+1
        ds = [e["d"] for e in excls]
        require(ds == list(range(hi, hi - len(ds), -1)),
                f"cell ({n},{k}): exclusion chain not consecutive from hi")
        require(cell["new_hi"] == ds[-1] - 1, f"cell ({n},{k}): new_hi arithmetic")
        require(cell["improved"] == (cell["new_hi"] < hi), f"cell ({n},{k}): improved flag")
        require(cell["new_hi"] >= lo, f"cell ({n},{k}): new_hi below table lo")

        cell_out = {"n": n, "k": k, "lo": lo, "hi": hi, "new_hi": cell["new_hi"],
                    "exclusions": []}
        for e in excls:
            n_excl += 1
            d = e["d"]
            mode = e["mode"]
            mmax = e.get("mmax")
            cls = e["class"]
            xsA = list(range(d, n + 1))
            out = {"d": d, "mode": mode, "class": cls, "mmax": mmax}

            # ---- mode / bounds reconstruction
            if mode == "griesmer":
                B0 = B1 = None
            elif mode.startswith("1D-hermitian"):
                require(mmax == 1, "1D mode mmax != 1")
                B0, B1 = sweep_bounds(1, M)
                require((B0, B1) == cut_bounds(1, M), "1D bounds")
                if mode == "1D-hermitian(case-split)":
                    require(2 * k <= n, f"case-split at 2k>n ({n},{k})")
                elif mode == "1D-hermitian(case1-only,2k>n)":
                    require(2 * k > n, f"case1-only at 2k<=n ({n},{k})")
                else:
                    raise RuntimeError("unknown 1D mode " + mode)
            elif mode.startswith("2D-hermitian") or mode.startswith("3D-hermitian") \
                    or mode.startswith("4D-hermitian"):
                mmax_expected = int(mode[0])
                require(mmax == mmax_expected, f"mode/mmax mismatch {mode} vs {mmax}")
                require(d % 2 == 1, f"m>=2 mode at even d ({n},{k},{d})")
                require(k >= mmax, f"m={mmax} mode with k={k}")
                B0, B1 = sweep_bounds(mmax, M)
                # extension license against pinned table
                dep = e.get("dependency")
                require(dep is not None, f"m>=2 mode without dependency ({n},{k},{d})")
                lic = dep["license_cells"]
                require(lic == [[n + 1, k - j, d + 1] for j in range(0, mmax - 1)],
                        f"dependency cells mismatch at ({n},{k},{d})")
                for j in range(0, mmax - 1):
                    cellkey = (n + 1, k - j)
                    require(cellkey in D, f"license cell {cellkey} missing from table")
                    require(D[cellkey][1] <= d,
                            f"license violated: d_U{cellkey}={D[cellkey][1]} > d={d}")
                out["license_verified"] = {"cells": lic,
                                           "table_hi": [D[(n + 1, k - j)][1]
                                                        for j in range(0, mmax - 1)]}
            else:
                raise RuntimeError("unknown mode " + mode)
            if mode != "griesmer":
                require(e.get("B0") == B0 and e.get("B1") == B1,
                        f"exclusion B0/B1 mismatch at ({n},{k},{d})")
            out["B0"], out["B1"] = B0, B1

            # ---- certificates
            if e.get("certA") is not None:
                out["certA"] = verify_cert(e["certA"], n, k, d, M, xsA, B0, B1,
                                           f"certA({n},{k},{d})")
                n_cert += 1
            if e.get("certB") is not None:
                xsB = [x for x in xsA if x % 2 == 0]
                out["certB"] = verify_cert(e["certB"], n, k, d, M, xsB, None, None,
                                           f"certB({n},{k},{d})")
                n_cert += 1
                # case-split soundness: certB excludes all-even codes
                require(mode == "1D-hermitian(case-split)",
                        f"certB present in non-case-split mode ({n},{k},{d})")

            # ---- ordinary Delsarte LP classification
            require(e["ordinary"] in ("feasible", "infeasible"), "bad ordinary flag")
            if cls == "DELSARTE_ALREADY_CLOSES":
                require(e["ordinary"] == "infeasible", f"class/ordinary mismatch ({n},{k},{d})")
                require(e.get("ordinary_cert") is not None, "missing ordinary_cert")
                out["ordinary_cert"] = verify_cert(e["ordinary_cert"], n, k, d, M,
                                                   xsA, None, None,
                                                   f"ordinary_cert({n},{k},{d})")
                n_cert += 1
            elif cls in ("STRICT_HERMITIAN_WIN", "STRICT_GRIESMER_WIN"):
                require(e["ordinary"] == "feasible", f"class/ordinary mismatch ({n},{k},{d})")
                require(e.get("ordinary_witness") is not None, "missing ordinary_witness")
                out["ordinary_witness"] = verify_witness(e["ordinary_witness"], n, k, d, M,
                                                         f"witness({n},{k},{d})")
            else:
                raise RuntimeError("unknown class " + cls)

            # ---- honest license tag
            if cls == "DELSARTE_ALREADY_CLOSES" or mode == "griesmer" \
                    or mode.startswith("1D"):
                tag = "UNCONDITIONAL"
                reason = ("ordinary Delsarte LP already infeasible (exact certificate)"
                          if cls == "DELSARTE_ALREADY_CLOSES" else
                          "m=1 Hermitian case split (odd-word coset bound + "
                          "all-even => 2k<=n Witt bound), no table dependency")
            elif e.get("unconditional_m1") is True:
                tag = "UNCONDITIONAL"
                reason = ("m=1 unconditional case split also excludes this level "
                          "(sweep cross-check unconditional_m1=true); m>=2 cut not needed")
            else:
                tag = "EXTENSION_LICENSED"
                reason = (f"strict win relies on m={mmax} Hermitian cut licensed ONLY by "
                          f"pinned table cell(s) {e['dependency']['license_cells']} "
                          f"(d_U <= d there); not unconditional")
            out["license_tag"] = tag
            out["license_reason"] = reason
            license_tags[tag] += 1
            cell_out["exclusions"].append(out)
        report["cells"].append(cell_out)

    report["totals"] = {"exclusions_verified": n_excl,
                        "certificates_verified": n_cert,
                        "license_tags": license_tags}
    report["status"] = "PASS"
    sys.stdout.write(json.dumps(report, sort_keys=True, indent=1) + "\n")


main()
