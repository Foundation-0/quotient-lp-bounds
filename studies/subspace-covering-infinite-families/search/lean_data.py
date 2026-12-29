"""Produce only closed Lean data and instantiations from verified integer ledgers."""

import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def finite():
    text = ""
    for d in json.loads((ROOT / "certificates/subspace/pairs.json").read_text()):
        if d["k"] != 4:
            continue
        q = d["q"]
        l, s, u = d["interval"]
        y, M, D = d["y"], d["M"], d["D"]
        w = q * (1 + q + q * q)
        if not (
            2 * w * (l - 1) <= D - 1 <= 2 * w * (u + 1)
            and all(v * (D - 1 - w * v) < y for v in (l - 1, u + 1))
            and y % 2 == 0
            and d["b"] == q**4 + q
        ):
            raise ValueError("Lean interval")
        text += f"""
theorem A{q}_10_6_4 (size : Int) (trim : Compatible {q} size) : size ≤ {M - 1} := by
  have h : valid {q} {M} {y} {l} {s} {u} := by
    unfold valid
    refine ⟨{"?_, " * 15}⟨{y // 2}, ?_⟩⟩ <;> decide +kernel
  exact ceiling {q} {M} {y} {l} {s} {u} size h (by decide) trim
"""
    return text + "\nend Finite\n"


def covering():
    text = ""
    for q, n, r in ((2, 27, 2), (4, 8, 1), (4, 10, 1)):
        tag = "27" if q == 2 else f"{q}{n}"
        d = json.loads((ROOT / f"certificates/covering/lean{tag}.json").read_text())
        ts = ",\n  ".join(f"({a}, {row})" for a, row in zip(d["multipliers"], d["rows"]))
        rows = f"rows{tag}"
        name = f"K{q}_{n}_{r}"
        text += f"""
def {rows} : List Term := [
  {ts}]

set_option maxHeartbeats 16000000 in
theorem {name} (f : Nat → Int) (volume : f {n + 1} = {q**n})
    (rows : Feasible {rows} f) : {d["bound"]} ≤ f 0 := by
  have a := dualCertificate {rows} f (by decide +kernel) rows
  have key : combine {rows} = {d["combined"]} := by decide +kernel
  rw [key] at a
  simp only [dot, Int.zero_mul, Int.zero_add, Int.add_zero] at a
  change 0 ≤ {d["combined"][0]} * f 0 + ({d["combined"][-1]}) * f {n + 1} at a
  omega
"""
    return text
