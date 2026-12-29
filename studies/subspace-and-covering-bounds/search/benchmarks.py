"""Normalize the pinned literature tables and live snapshots.

Requires pdftotext and the third-party source documents, which are not
staged in this repository; download them from the public URLs cited in
prior_art/README.md into prior_art/ before running."""

import csv
import re
import subprocess
from functools import cache
from itertools import product
from math import prod
from pathlib import Path

P = Path("prior_art")


def pages(filename):
    return (
        subprocess.check_output(["pdftotext", "-layout", str(P / filename), "-"]).decode().split("\f")
    )


def keri(q):
    # Skip superscripts giving the number of isomorphism classes.
    exact = {
        2: {
            1: [1, 2, 2, 4, 7, 12, 16, 32, 62],
            2: [1, 1, 2, 2, 2, 4, 7, 12, 16],
            3: [1, 1, 1, 2, 2, 2, 2, 4, 7, 12],
            4: [1, 1, 1, 1, 2, 2, 2, 2, 2, 4, 7],
        },
        3: {1: [1, 3, 5, 9, 27], 2: [1, 1, 3, 3, 8]},
    }
    later = {(2, 15, 1): 2048, (2, 23, 3): 4096, (3, 11, 2): 729}
    result = {}
    for page, content in enumerate(pages(f"{q}_tables.pdf")[: (2 if q == 2 else 1)]):
        for line in content.splitlines():
            if not line.strip() or not line.split()[0].isdigit():
                continue
            fields = re.findall(r"\d+(?:–\d+)?", line)
            if len(fields) < 2:
                continue
            n = int(fields.pop(0))
            for j, text in enumerate(fields):
                r = page * 3 + j + 1
                if r not in exact[q] or (q == 3 and n > 15 - r):
                    continue
                if n <= len(exact[q][r]):
                    later[q, n, r] = exact[q][r][n - 1]
                if (q, n, r) in later:
                    x = later[q, n, r]
                    if not text.startswith(str(x)):
                        raise ValueError((line, n, r))
                    lo = hi = x
                else:
                    lo, *tail = map(int, text.split("–"))
                    hi = tail[0] if tail else lo
                result[n, r] = (lo, hi)
            if n == (33 if q == 2 else 14):
                break
    for r in exact[q]:
        for n in range(1, r):
            result[n, r] = (1, 1)
    return result


sdp = {
    (2, n, r): val
    for r, changes in [
        (
            1,
            {
                13: 607,
                14: 1185,
                17: 7426,
                21: 96477,
                22: 191501,
                25: 1301089,
                26: 2589179,
                29: 18000844,
                33: 253764801,
            },
        ),
        (2, {13: 101, 14: 170, 17: 889, 23: 30828, 26: 192747, 29: 1239885, 32: 8173960}),
        (3, {12: 19, 27: 41012}),
        (4, {15: 23, 16: 34}),
    ]
    for n, val in changes.items()
}
sdp.update({(3, 8, 1): 403, (3, 9, 1): 1064, (3, 7, 2): 27, (3, 8, 2): 58, (3, 9, 2): 132})


def coverage():
    leaps = {}
    for ln in (P / "leaps.html").read_text().splitlines():
        addr = re.search(r'href="/constants/covering-code-([23])-(\d+)-(\d+)"', ln)
        if addr:
            numbers = [int(x) for x in re.findall(r"\$(\d+)\$", ln)]
            leaps[tuple(map(int, addr.groups()))] = numbers[0], numbers[-1]
    quant = {
        (2, int(n), int(r)): int(upper.replace(",", ""))
        for n, r, upper in re.findall(
            r"K\((\d+),(\d+)\)</a></td><td><strong>≤ ([\d,]+)", (P / "quant.html").read_text()
        )
    }
    with (P / "covering.csv").open("w") as f:
        out = csv.writer(f, lineterminator="\n")
        out.writerow(
            ["q", "n", "R", "Keri_L", "Keri_U", "Leaps_L", "Leaps_U", "L", "U", "L_source", "U_source"]
        )
        for q in (2, 3):
            for (n, r), (lo, hi) in sorted(keri(q).items()):
                key = q, n, r
                a, b = leaps.get(key, (None, None))
                if (n <= (22 if q == 2 else 14) and r < n - ((n + q - 1) // q)) and not a:
                    raise ValueError(("missing Leaps cell", key))
                src = "unit" if n < r else "Keri"
                lows = {src: lo, "Leaps": a or 0, "GP": sdp.get(key, 0)}
                highs = {src: hi, "Leaps": b or hi, "Quantavane": quant.get(key, hi)}
                if key == (2, 20, 3):
                    highs["ProofXiv"] = 1984
                if q == 2 and n >= 12 and n % 6 == 0 and r == 1:
                    num, den = (n - 2) * 2**n, n * n - 2 * n - 2
                    lows["WuChen"] = (num + den - 1) // den
                L, U = max(lows.values()), min(highs.values())
                if L > U:
                    raise ValueError(key)
                out.writerow(
                    [q, n, r, lo, hi, a, b, L, U, max(lows, key=lows.get), min(highs, key=highs.get)]
                )


# Columns (d,k) = (4,3), (6,3), (4,4), (6,4).
# Kurz Table 7.1 with older HKKW App. A lower bounds retained where larger.
# For 3 and 4 use HKKW v3 Apps. B and C. Other theorems are applied below.
printed = {
    2: """
77 9
333-381 17
1353-1493 34 5021-6477 257
5986-6205 73 39004-50861 1033-1156
23870-24697 145 314981-423181 4173-4977
97823-99717 290 2524276-3370315 16717-19785
385515-398385 585 20574942-27222741 66839-79170
1597245 1169 164633528-217544769 267897-319449
""",
    3: """
754-784 28
6978-7651 82
60259-68374 244-248 543142-627382 6562-6724
550291-620740 757 14585908-16821712 59077-61010
5086975-5582305 2269 394218370-458168194 532195-558739
45782788-50289022 6805-6809 10639658410-12361037515 4789947-5024299
""",
    4: """
4137-4225 65
66828-70993 257
1054373-1132817 1025-1033 16874321-18245201 65537-66049
16947673-18179409 4161 1078557605-1164549201 1048641-1061929
273727509-290821441 16641 69038576145-74754799185 16781353-17110273
4379640165-4654011921 66561-66569 4418468947289-4783502911565 268502284-273715273
""",
}
tab = {}
for q, data in printed.items():
    for n, line in enumerate(data.strip().splitlines(), 6):
        for (d, k), pair in zip([(4, 3), (6, 3), (4, 4), (6, 4)], line.split()):
            v = [int(i) for i in pair.split("-")]
            tab[q, n, d, k] = (v[0], v[-1])
overrides = {
    (2, 10, 6, 4): (0, 4974, "Karma"),
    (2, 11, 4, 3): (0, 99716, "Karma"),
    (2, 12, 4, 4): (0, 27222468, "Karma"),
    (2, 12, 6, 4): (66862, 0, "HKKW3"),
    (2, 13, 6, 4): (268130, 0, "HKKW3"),
    (3, 7, 4, 3): (6995, 0, "Kurz7"),
    (4, 10, 4, 4): (69040760145, 0, "HKKW1"),
}


def gauss(q, n, k):
    return prod(q ** (n - i) - 1 for i in range(k)) // prod(q ** (i + 1) - 1 for i in range(k))


@cache
def benchmark(q, n, d, k):
    if k > n - k:
        return benchmark(q, n, d, n - k)
    if d > 2 * k:
        return 1, 1, "diameter", "diameter"
    if k == 2:
        size = (q**n - 1) // (q**2 - 1) - (q - 1 if n % 2 else 0)
        return size, size, "spread", "spread"
    if k == 3 and d == 6:
        whole = (q**n - 1) // (q**k - 1)
        lo = whole - q ** (n % 3) + 1
        # Kurz, Divisible codes, excluded projective lengths 43, 152, 347
        # for q=3,4,5 and the binary exact partial spread theorem.
        hi = lo + ({2: 1, 3: 4, 4: 7, 5: 12}[q] if n % 3 == 2 else 0)
        return (hi if q == 2 else lo), hi, "spread", "div" if n % 3 == 2 else "spread"
    lo, hi = tab.get((q, n, d, k), (0, 0))
    low = high = "Kurz7" if q == 2 else "HKKW3"
    x, y, label = overrides.get((q, n, d, k), (0, 0, ""))
    if x > lo:
        lo, low = x, label
    if y and y < hi:
        hi, high = y, label
    if d == 4 and k == 3 and n <= 9:
        formula = {
            6: q**6 + 2 * q**2 + 2 * q + 1,
            7: q**8 + q**5 + q**4 + q**2 - q,
            8: q**10 + gauss(q, 5, 2),
            9: q**12 + 2 * q**8 + 2 * q**7 + q**6 + 2 * q**5 + 2 * q**4 - 2 * q**2 - 2 * q + 1,
        }[n]
        if formula > lo:
            lo, low = formula, "Kurz7-formula"
    if k == 4 and n == 8:
        formula = q**8 + 1 if d == 6 else q**12 + q**2 * gauss(q, 4, 2) * (q**2 + 1) + 1
        if formula > lo:
            lo, low = formula, "Kurz7-formula"
    if k == 4 and n == 9 and d == 4 and q >= 3:
        formula = (
            q**15
            + q**11
            + q**9
            + 4 * q**8
            + 5 * q**7
            + 3 * q**6
            + 2 * q**5
            + 3 * q**4
            + 2 * q**3
            + 2 * q**2
            + q
            + 1
        )
        if formula > lo:
            lo, low = formula, "Kurz7-formula"
        parent = (
            q**20
            + q**16
            + q**15
            + 2 * q**14
            + q**13
            - q**11
            - 2 * q**10
            - q**9
            + 2 * q**8
            + 5 * q**7
            + 4 * q**6
            + 7 * q**5
            + 11 * q**4
            + 15 * q**3
            + 12 * q**2
            + 6 * q
            + 2
        )
        reverse = (parent + q**5) // (q**5 + 1)
        if reverse > lo:
            lo, low = reverse, "Kurz-reverse"
    if (n, d, k) == (9, 6, 4) and q**10 + q**3 + 1 > lo:
        lo, low = q**10 + q**3 + 1, "coset"
    if (n, d, k) == (12, 4, 4):
        formula = (
            q**24
            + q**20
            + q**19
            + 3 * q**18
            + 2 * q**17
            + 3 * q**16
            + q**15
            + q**14
            + 2 * q**12
            + q**11
            + 3 * q**10
            + 2 * q**9
            + 4 * q**8
            + 2 * q**7
            + 4 * q**6
            + 2 * q**5
            + 3 * q**4
            + q**3
            + q**2
            + 1
        )
        if formula > lo:
            lo, low = formula, "combine"
    if (n, d, k) == (13, 4, 4):
        formula = (
            q**27
            + q**23
            + q**22
            + 3 * q**21
            + 2 * q**20
            + 3 * q**19
            + q**18
            + q**17
            + q**15
            + q**12
            + q**10
            + q**9
            + q**8
            + q**7
            + q**6
            + q**5
            + q**3
        )
        if formula > lo:
            lo, low = formula, "link47"
    # Kurz Thm 5.12 with split (k,n-k) or any larger first part.
    for a in range(k, n - k + 1):
        left = benchmark(q, a, d, k)[0]
        right = benchmark(q, n - a + k - d // 2, d, k)[0]
        linked = left * q ** ((n - a) * (k - d // 2 + 1)) + right
        if linked > lo:
            lo, low = linked, "linkage"
    # Improved Johnson (KK Thm 5). The semigroup check is independent
    # of the generator's signed q-adic expansion and the verifier's descent.
    point_cap = benchmark(q, n - 1, d, k - 1)[1]
    a, b = gauss(q, n, 1) * point_cap, gauss(q, k, 1)
    J = a // b
    coins = [q**i * gauss(q, k - i, 1) for i in range(k)]
    permitted = [True]
    while True:
        D = a - b * J
        while len(permitted) <= D:
            i = len(permitted)
            permitted.append(any(i >= c and permitted[i - c] for c in coins))
        if permitted[D]:
            break
        J -= 1
    if not hi or J < hi:
        hi, high = J, "KK"
    if not 0 < lo <= hi:
        raise ValueError((q, n, d, k, lo, hi))
    return lo, hi, low, high


def grassmann():
    with (P / "subspace.csv").open("w") as f:
        out = csv.writer(f, lineterminator="\n")
        out.writerow(["q", "n", "d", "k", "printed_L", "printed_U", "L", "U", "L_source", "U_source"])
        for p in product(range(2, 6), range(6, 14), (4, 6), (3, 4)):
            out.writerow([*p, *tab.get(p, ("", "")), *benchmark(*p)])


def check_transcriptions():
    """Check printed endpoints in the pinned tables and the identified supplements."""

    def need(predicate, message):
        if not predicate:
            raise ValueError(message)

    survey = "".join(pages("survey.pdf"))
    binary = survey.split("Table 7.1.: Bounds for A2 (n, d; k).", 1)[1].split("14 4 2", 1)[0]
    binary = [re.sub(r"(?<=\d) +(?=\d)", "", ln) for ln in binary.splitlines()]
    hkkw = "".join(pages("hkkw_current.pdf"))
    for (q, n, d, k), (lo, hi) in tab.items():
        if q == 2:
            need(any(str(lo) in ln and str(hi) in ln for ln in binary), (q, n, d, k))
        else:
            section = hkkw.split(
                "Tables for " + ("ternary" if q == 3 else "quaternary") + " constant dimension codes",
                1,
            )[-1]
            block = re.split(r"n\s*=\s*" + str(n) + r"\b", section, maxsplit=1)[1]
            block = re.split(r"n\s*=\s*\d+\b", block, maxsplit=1)[0]
            term = str(lo) if lo == hi else str(lo) + " - " + str(hi)
            need(term in " ".join(block.split()), (q, n, d, k))
    karma = " ".join(pages("binary24.pdf")[0].split())
    for (_, n, d, k), (_, value, label) in overrides.items():
        if label == "Karma":
            need(f"{n} {d} {k} {value}" in karma, (n, d, k))
    need("66862 - 79170" in hkkw and "268130 - 319449" in hkkw, "App. A")
    need("69040760145" in "".join(pages("tables.pdf")), "earlier App. C")
    need("A3 (7, 4; 3) ≥ 6995" in survey, "survey App. A")
    sdp_text = "".join(pages("sdp.pdf"))
    for (q, n, r), value in sdp.items():
        need(re.search(rf"\b{n}\s+{r}\s+\d+\s+{value}\b", sdp_text), (q, n, r, value))
    need("379479.9404" in sdp_text, "GP table 5")
    need("K(20,3) ≤ 1984" in (P / "proofxiv.html").read_text(), "ProofXiv")
    need("701709" in "".join(pages("wu.pdf")), "Wu-Chen")
    need(keri(2)[27, 2] == (380496, 524288), "Keri 27,2")
    for q, expected in [(3, 558739), (4, 17110273), (5, 246503751)]:
        need(benchmark(q, 10, 6, 4)[1] == expected, ("upper comparison", q))


if __name__ == "__main__":
    check_transcriptions()
    coverage()
    grassmann()
