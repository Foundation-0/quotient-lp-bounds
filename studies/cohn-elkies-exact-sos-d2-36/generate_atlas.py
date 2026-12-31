"""Produce packing tables from the exact certificates and cited comparison inputs."""
import csv
from fractions import Fraction
from math import factorial
import json
from pathlib import Path

from flint import arb, ctx, fmpq

ROOT = Path(__file__).resolve().parent
PLACES = 100
S = 10**PLACES
ctx.threads = 1
ctx.dps = 180


def fixed(x):
    return f"{x//S}.{x%S:0{PLACES}d}"


def enclose(row, key, x):
    lower = (S*x)//1 if isinstance(x, Fraction) else (S*x).floor().unique_fmpz()
    if lower is None:
        raise ArithmeticError("ambiguous decimal endpoint")
    row[key+"_lo"] = fixed(int(lower))
    row[key+"_hi"] = fixed(int(lower)+1)


def describe(path, ref):
    data = json.loads(path.read_text())
    d = data["d"]
    s0 = arb(fmpq(data["s0"]))
    m = arb(d)/2
    gamma = (m+1).gamma()
    bound = (s0/8)**m / gamma
    unit = arb.pi()**m / gamma
    row = dict(d=d, degree=data["degree"], certificate=str(path.relative_to(ROOT)),
               s0=data["s0"], density_exact=data["density"].get("exact", ""))
    enclose(row, "density", bound if d % 2 else Fraction(row["density_exact"]))
    for name, key, prefix in (("packing", "center_sq", "record"),
                              ("named", "named_center_sq", "named"),
                              ("alternative", "alternative_center_sq", "alternative")):
        row[prefix] = ref.get(name, "")
        row[prefix+"_center_sq"] = ref.get(key, "")
        if key in ref:
            packing = unit*arb(fmpq(ref[key])).sqrt()
            enclose(row, prefix+"_density", packing)
            enclose(row, prefix+"_excess", bound/packing-1)
        else:
            for k in ("density", "excess"):
                for side in ("lo", "hi"):
                    row[f"{prefix}_{k}_{side}"] = ""
    ce = ref["ce03_refined_s0"] or ref["ce03_s0"]
    row["ce03_s0"] = ce
    enclose(row, "ce03_density", (arb(ce)/8)**m / gamma if d % 2 else
            (Fraction(ce)/8)**(d//2) / factorial(d//2))
    row["ck09_excess_ceiling"] = ref["ck09_excess_ceiling"] or ""
    row["aj20_N"] = ref["aj20_N"]
    row["aj20_gap"] = ref["aj20_gap"]
    row["aj20_density_approx"] = ref["lp_density"]
    # Omit comparisons at the same truncation or too close to rounding.
    if (d == 2 and data["degree"] >= 95) or d == 3:
        row["excess_vs_aj20_approx"] = ""
    else:
        estimate = unit*(arb(ref["aj20_gap"])/2)**m
        row["excess_vs_aj20_approx"] = (bound/estimate-1).str(12, radius=False)
    return row


def write(name, rows):
    path = ROOT / "results" / name
    path.parent.mkdir(exist_ok=True)
    with path.open("w", newline="", encoding="utf-8") as out:
        table = csv.DictWriter(out, fieldnames=list(rows[0]), lineterminator="\n")
        table.writeheader()
        table.writerows(rows)


if __name__ == "__main__":
    references = json.loads((ROOT/"references.json").read_text(encoding="utf-8"))["dimensions"]
    atlas, convergence = [], []
    for dim, reference in references.items():
        prefix = f"d{int(dim):02d}"
        main = describe(ROOT/"certificates"/(prefix+".json"), reference)
        atlas.append(main)
        if dim in ("2", "8", "24"):
            trials = [describe(p, reference) for p in
                      (ROOT/"certificates/convergence").glob(prefix+"_deg*.json")]
            convergence.extend(sorted(trials+[main], key=lambda row: row["degree"]))
    write("sphere_packing_atlas.csv", atlas)
    write("convergence.csv", convergence)
