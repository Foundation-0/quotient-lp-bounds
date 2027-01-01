#!/usr/bin/env python3
"""Standalone offline verification. Integer and Fraction arithmetic throughout."""
import ast
from bisect import bisect_left
from collections import Counter
from copy import deepcopy
import csv
from fractions import Fraction
from hashlib import sha256
import json
from math import gcd
from operator import mul
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent
DIMS = (*range(13, 21), *range(25, 33))
T = 10**12


class Invalid(ValueError):
    pass


def require(test, message):
    if not test:
        raise Invalid(message)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def decimal_units(s):
    require(re.fullmatch(r"0\.\d{1,12}", s) is not None, "bad benchmark token")
    return int(s[2:].ljust(12, "0"))


def reject_number(_):
    raise Invalid("noninteger JSON number")


def reject_duplicates(pairs):
    obj = dict(pairs)
    require(len(obj) == len(pairs), "duplicate JSON key")
    return obj


def parse(raw):
    return json.loads(raw, object_pairs_hook=reject_duplicates, parse_float=reject_number,
                      parse_constant=reject_number)


def full_rank(points, d):
    basis = {}
    p = 1000000007
    for point in points:
        v = [a % p for a in point]
        for k in range(d):
            if not v[k]:
                continue
            if k not in basis:
                scale = pow(v[k], -1, p)
                basis[k] = [scale * x % p for x in v]
                if len(basis) == d:
                    return True
                break
            a = v[k]
            v = [(x - a * y) % p for x, y in zip(v, basis[k])]
    return False


def check_bound(z, b, ceiling):
    require(z * T < ceiling * b, "pair at or above benchmark")
    require(z * T <= (ceiling - 1) * b, "same twelve-place ceiling")


def geometry(obj, key, cohn_token):
    d, n = key
    ceiling = decimal_units(cohn_token)
    require(set(obj) == {"d", "N", "source_N", "cohn", "method", "vectors", "maximum",
                         "multiplicity", "pair"}, "certificate fields")
    require(all(type(obj[k]) is int for k in ("d", "N", "source_N", "multiplicity")),
            "integer metadata")
    require(d in DIMS and 2 * d < n <= 1024 and (obj["d"], obj["N"]) == key, "dimension or size")
    require(2 * d < obj["source_N"] <= 1024 and obj["source_N"] >= n, "incorrect baseline")
    require(obj["cohn"] == cohn_token, "incorrect baseline")
    require(obj["method"] in ("algebraic", "refinement"), "unknown method")
    for name in ("maximum", "pair"):
        require(type(obj[name]) is list and len(obj[name]) == 2 and
                all(type(x) is int for x in obj[name]), "bad pair or fraction")
    rows = obj["vectors"]
    require(type(rows) is list and len(rows) == n, "row count")
    den, vectors = [], []
    for row in rows:
        require(type(row) is list and len(row) == d + 1 and all(type(v) is int for v in row),
                "noninteger or wrong width")
        a, *x = row
        require(a > 0, "nonpositive denominator")
        require(sum(v * v for v in x) == a * a, "off sphere")
        require(gcd(*row) == 1, "unreduced vector")
        den.append(a)
        vectors.append(x)
    top, bottom = -2, 1
    total = multiplicity = 0
    first = None
    for i, u in enumerate(vectors):
        for j in range(i + 1, n):
            z = sum(map(mul, u, vectors[j]))
            b = den[i] * den[j]
            check_bound(z, b, ceiling)
            comparison = z * bottom - b * top
            if comparison > 0:
                top, bottom, first, multiplicity = z, b, [i + 1, j + 1], 1
            elif comparison == 0:
                multiplicity += 1
            total += 1
    require(total == n * (n - 1) // 2 and top > 0, "pair count or maximum sign")
    best = Fraction(top, bottom)
    require(obj["maximum"] == [best.numerator, best.denominator], "wrong exact maximum")
    require(obj["pair"] == first and obj["multiplicity"] == multiplicity, "wrong contact")
    require(full_rank(vectors, d), "rank deficient")
    return best, (top * T + bottom - 1) // bottom, total


def corruptions(pristine, key, cohn_token):
    def reject(label, reason, test):
        try:
            test()
        except Invalid as exc:
            require(str(exc) == reason, "wrong mutation guard " + label + " " + str(exc))
            print("REJECT", label, "|", reason)
            return
        raise Invalid("accepted mutation " + label)

    def change(label, reason, edit):
        obj = deepcopy(pristine)
        edit(obj)
        reject(label, reason, lambda: geometry(obj, key, cohn_token))

    def perturb(obj):
        obj["vectors"][0][1] += 1

    def close_pair(obj):
        a, x, y, *tail = obj["vectors"][0]
        k = 100
        require(x != 0 or y != 0, "choose a different test point")
        row = [(k * k + 1) * a, (k * k - 1) * x - 2 * k * y, 2 * k * x + (k * k - 1) * y,
               *((k * k + 1) * z for z in tail)]
        g = gcd(*row)
        obj["vectors"][1] = [z // g for z in row]

    change("increment numerator", "off sphere", perturb)
    change("distinct near-copy", "pair at or above benchmark", close_pair)
    change("repeated unit vector", "pair at or above benchmark",
           lambda o: o["vectors"].__setitem__(1, o["vectors"][0]))
    change("lost column", "noninteger or wrong width", lambda o: o["vectors"][0].pop())
    change("boolean", "noninteger or wrong width", lambda o: o["vectors"][0].__setitem__(1, True))
    change("negative denominator", "nonpositive denominator",
           lambda o: o["vectors"][0].__setitem__(0, -1))
    change("missing point", "row count", lambda o: o["vectors"].pop())
    change("wrong dimension", "dimension or size", lambda o: o.update(d=21))
    change("forged incumbent", "incorrect baseline", lambda o: o.update(cohn="0.99"))
    change("forged inheritance", "incorrect baseline", lambda o: o.update(source_N=1025))
    change("understated maximum", "wrong exact maximum", lambda o: o.update(maximum=[0, 1]))
    change("wrong witness", "wrong contact", lambda o: o.update(pair=[1, 1]))
    change("wrong multiplicity", "wrong contact", lambda o: o.update(multiplicity=0))
    reject("duplicate field", "duplicate JSON key", lambda: parse('{"N":1,"N":1}'))
    reject("decimal JSON", "noninteger JSON number", lambda: parse("[1.0]"))
    reject("NaN", "noninteger JSON number", lambda: parse("[NaN]"))
    c = decimal_units(cohn_token)
    reject("equality", "pair at or above benchmark", lambda: check_bound(c, T, c))
    reject("half tick", "same twelve-place ceiling", lambda: check_bound(2 * c - 1, 2 * T, c))
    check_bound(c - 1, T, c)


def integrity():
    for node in ast.walk(ast.parse(Path(__file__).read_text())):
        require(not isinstance(node, ast.Assert), "assertion")
        if isinstance(node, ast.Constant):
            require(type(node.value) in (int, str, bytes, bool, type(None)), "numeric literal")
        if isinstance(node, ast.Name):
            require(node.id not in ("float", "complex", "Decimal"), "forbidden number type")
    print("Source audit passed")
    index = ROOT / "DATA_SHA256SUMS"
    for line in index.read_text().splitlines():
        h, name = line.split("  ")
        require(digest(ROOT / name) == h, "input digest " + name)
    codes = ROOT / "codes"
    inventory = {p.name: digest(p) for p in codes.glob("*.json")}
    require((codes / "SHA256SUMS").read_text() ==
            "".join(f"{inventory[p]}  {p}\n" for p in sorted(inventory)), "certificate hashes")
    return inventory


def verify():
    inventory = integrity()
    with (ROOT / "comparisons.csv").open(encoding="utf-8", newline="") as f:
        records = list(csv.DictReader(f))
    require(len(records) == len(inventory) > 0, "incomplete comparisons")
    seen = {}
    results = Counter()
    dimensions = Counter()
    for r in records:
        d, n = key = int(r["d"]), int(r["N"])
        name = f"d{d}-n{n:04d}.json"
        require(key not in seen and name in inventory and
                r["certificate"] == "codes/" + name, "duplicate or unlisted code")
        obj = parse((ROOT / "codes" / name).read_bytes())
        cohn_token = r["cohn"]
        result = geometry(obj, key, cohn_token)
        best, new, total = result
        require(obj["method"] == r["method"] and str(obj["source_N"]) == r["source_N"],
                "comparison source")
        require(r["new_ceiling"] == f"0.{new:012d}" and int(r["ticks"]) >= 1,
                "wrong tick count")
        require([int(r["max_num"]), int(r["max_den"])] == obj["maximum"] and
                [int(v) for v in r["pair"].split("-")] == obj["pair"] and
                int(r["multiplicity"]) == obj["multiplicity"] and int(r["pairs"]) == total,
                "comparison score")
        scale = 10**24
        require(Fraction(r["lower_24"]) * scale == (best * scale) // 1 and
                Fraction(r["upper_24"]) * scale == -((-best * scale) // 1), "wrong interval")
        if not seen:
            corruptions(obj, key, cohn_token)
        seen[key] = (new, r["covered_by_N"])
        results[obj["method"]] += 1
        results[r["prior"]] += 1
        results["points"] += n
        results["pairs"] += total
        dimensions[d] += 1
        print("PASS", d, n, obj["method"], r["prior"], r["source_N"], r["cohn"],
              "->", r["new_ceiling"], "ticks", r["ticks"], "pairs", total)
    require(set(dimensions) == set(DIMS), "dimension coverage")
    for d in DIMS:
        print("Dimension", d, dimensions[d])
    print("PASS certificates", len(seen),
          "algebraic", results["algebraic"], "refinements", results["refinement"],
          "explicit", results["explicit"], "inherited", results["inherited"],
          "points", results["points"], "pairs", results["pairs"])


if __name__ == "__main__":
    verify()
