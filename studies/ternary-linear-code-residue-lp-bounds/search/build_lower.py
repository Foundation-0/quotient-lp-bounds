"""Build compact ternary generator matrices from the saved construction pages."""

import json, sys
from itertools import product
from pathlib import Path


def rows(n, k):
    text = Path(f"prior_art/details/{n}_{k}.html").read_text()
    if n == 79:
        return list(zip(*[(1, *v) for v in product(range(3), repeat=4)][:79]))
    if n == 57:
        polynomials = text.split("with generators: ")[1].splitlines()[0].split(",")
        blocks = []
        for p in polynomials:
            co = [0] * 7
            for term in p.replace(" ", "").split("+"):
                a, b = (
                    term.split("*")
                    if "*" in term
                    else ("1", term)
                    if "x" in term
                    else (term, "1")
                )
                deg = 0 if b == "1" else 1 if b == "x" else int(b.split("^")[1])
                co[deg] = int(a)
            blocks.append(co)
        ans = []
        for _ in range(k):
            yieldrow = sum(blocks, []) + [0]
            ans.append(yieldrow)
            blocks = [[(2 * b[-1]) % 3] + b[:-1] for b in blocks]
        return ans
    return [
        [int(v) for v in line.strip("[] ").split(",")][:n]
        for line in text.splitlines()
        if line.startswith("[ ")
    ]


witnesses = []
for n, k, d in [(57, 6, 36), (79, 5, 52), (99, 7, 62), (108, 7, 69), (111, 7, 71)]:
    G = rows(n, k)
    witnesses.append([n, k, d, ["".join(map(str, x)) for x in G]])
(Path(sys.argv[1]) / "lower.json").write_text(json.dumps(witnesses, indent=1) + "\n")
