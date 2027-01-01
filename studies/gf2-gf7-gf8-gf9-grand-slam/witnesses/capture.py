"""Capture just construction coefficients for a fresh comparison with Grassl."""

import datetime
import hashlib
from html import unescape
import json
from pathlib import Path
import re
import subprocess
import sys

targets = {
    "2-179-163": "rows",
    "2-234-12": "rows",
    "2-252-12": "rows",
    "7-29-23": "cyclic",
    "7-66-4": "blocks",
    "7-73-4": "blocks",
    "7-80-4": "blocks",
    "8-101-4": "rows",
    "8-109-4": "blocks",
    "8-37-30": "cyclic",
    "8-85-4": "rows",
    "8-94-4": "rows",
    "9-100-4": "rows",
    "9-109-4": "rows",
    "9-118-4": "rows",
    "9-33-4": "rows",
    "9-44-37": "cyclic",
    "9-94-4": "rows",
}


def symbol(q, c):
    if c.isdecimal() and 0 <= int(c) < q:
        return c
    if c == "w" or c.startswith("w^"):
        power = 1 if c == "w" else int(c[2:])
        return {4: "123", 8: "1243675", 9: "15382764"}[q][power]
    raise ValueError(c)


def digits(q, poly):
    if poly.strip() == "0":
        return "0"
    terms = {}
    for text in poly.strip().split(" + "):
        m = re.fullmatch(r"(?:(\d|w(?:\^\d)?)\*?)?(x(?:\^(\d+))?)?", text)
        if not m or not text:
            raise ValueError(text)
        power = int(m[3] or (1 if m[2] else 0))
        if power in terms:
            raise ValueError(poly)
        terms[power] = symbol(q, m[1] or "1")
    return "".join(terms.get(j, "0") for j in range(1 + max(terms)))


def source(name, raw):
    q, n, k = map(int, name.split("-"))
    body = unescape(re.sub(r"<[^>]*>", "", raw.decode("latin1"))).split(
        "last modified:"
    )[0]
    if f"Bounds on linear codes [{n},{k}] over GF({q})" not in body:
        raise ValueError(name)
    method = targets[name]
    if method == "cyclic":
        s = re.search(r"with generating polynomial ([^\r\n]+)", body)[1]
        return digits(q, s)
    if method == "blocks":
        blocks = re.findall(r"with generating polynomials: ([^\r\n]+)", body)
        return [[digits(q, b) for b in line.split(",")] for line in blocks]
    if method == "rows":
        if name == "2-234-12":
            q = 4
        rows = re.findall(r"^\[ ([^\]]+) \]", body, re.MULTILINE)
        M = ["".join(symbol(q, c) for c in row.split(", ")) for row in rows]
        if name == "2-179-163":
            piv = [row.index("1") for row in M]
            if len(set(piv)) != 176 or not all(
                row[j] == str(int(i == j)) for row, i in zip(M, piv) for j in piv
            ):
                raise ValueError("binary identity")
            return [
                "".join(v for j, v in enumerate(row) if j not in piv) for row in M[:163]
            ]
        return M
    raise ValueError(method)


def live(name, url):
    raw = subprocess.check_output(
        ["curl", "-fsSL", "--max-time", "60", "--retry", "2", url]
    )
    return raw, datetime.datetime.now(datetime.timezone.utc).isoformat()


def capture(folder, fetch=live):
    folder.mkdir(parents=True, exist_ok=False)
    coeff = {}
    with (folder / "receipts.jsonl").open("x") as out:
        for name in sorted(targets):
            q, n, k = map(int, name.split("-"))
            url = f"https://www.codetables.de/BKLC/BKLC.php?q={q}&n={n}&k={k}"
            raw, utc = fetch(name, url)
            coeff[name] = source(name, raw)
            receipt = dict(
                name=name,
                url=url,
                utc=utc,
                bytes=len(raw),
                sha256=hashlib.sha256(raw).hexdigest(),
                parsed_sha256=hashlib.sha256(
                    json.dumps(coeff[name]).encode()
                ).hexdigest(),
            )
            print(json.dumps(receipt), file=out)
    (folder / "coefficients.json").write_text(json.dumps(coeff, indent=2) + "\n")


if __name__ == "__main__":
    capture(Path(sys.argv[1]))
