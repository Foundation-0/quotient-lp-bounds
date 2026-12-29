"""Generate and replay the constructive search. See README.md for input archives."""
from pathlib import Path
import csv
import hashlib
import itertools
import json
import re
import subprocess
import sys
import tempfile
import zipfile

HERE = Path(__file__).resolve().parent
ALPHA = "IXZY"
INPUTS = {
    23295497: "3d6e0cb3d8b7b3c341d494f3d57a53bef81d280c9fb296a6e1b31f78772d36a4",
    23303035: "9bc61ad76bdc14d3d42e4b1de8b8cb439281830686a4bccef23acf135388ba11",
    23481970: "f7226ec383c2114e8ace29788d6cc2441b4f10fb900c32d121a08e7c12c4680f",
    25748558: "5ee089afed3d687aff1055dd664e0320a738af851f383f93a3d19ce70a3c401d",
    25751214: "bd61d43adfcab10f360e11d21506f38660598d40c594f5a10d2bb003d5fab562",
}


def records(folder):
    for id_, expected in INPUTS.items():
        path = folder / f"{id_}.zip"
        if hashlib.sha256(path.read_bytes()).hexdigest() != expected:
            raise ValueError(f"archive {id_} failed SHA-256")
        with zipfile.ZipFile(path) as archive:
            for key in sorted(archive.namelist()):
                m = re.search(r"/(?:codes|found)/(?:q|code_|n)(\d+)_k?(\d+)_d?([4567])\.txt$", key)
                if not m:
                    continue
                n, k, d = map(int, m.groups())
                if d == 7 and n > 42:
                    continue
                rows = []
                for s in archive.read(key).decode().replace(" ", "").splitlines():
                    if not s or "#" in s:
                        continue
                    if "|" in s:
                        x, z = s.split("|")
                        if len(x) != n or len(z) != n:
                            raise ValueError("bad archive row")
                        s = "".join(ALPHA[int(a) + 2 * int(b)] for a, b in zip(x, z))
                    rows.append(s)
                yield n, k, d, rows, str(id_), key.split("/")[-1]


def columns(rows):
    for site in zip(*rows):
        x = sum(1 << i for i, p in enumerate(site) if p in "XY")
        z = sum(1 << i for i, p in enumerate(site) if p in "ZY")
        yield x, z


def wedge_kernel(rows):
    """Restrict to any mask in this kernel to preserve commutation."""
    basis = {}
    r = len(rows)
    for j, (x, z) in enumerate(columns(rows)):
        v = sum((((x >> i & 1) * z) ^ ((z >> i & 1) * x)) << (r * i) for i in range(r))
        mask = 1 << j
        while v:
            i = v.bit_length()
            if i not in basis:
                basis[i] = (v, mask)
                break
            u, m = basis[i]
            v ^= u
            mask ^= m
        else:
            yield mask


def remove_syndrome(rows, t):
    """Project out one syndrome direction t, replacing the checks by a hyperplane."""
    pivot = t.bit_length() - 1
    return ["".join(ALPHA[ALPHA.index(a) ^ ALPHA.index(b)] for a, b in zip(s, rows[pivot]))
            if t >> j & 1 else s for j, s in enumerate(rows) if j != pivot]


def packed(s):
    return sum(ALPHA.index(a) << (2 * i) for i, a in enumerate(s))


def decode(v, n):
    return "".join(ALPHA[(v >> (2 * i)) & 3] for i in range(n))


def exact(rows, n, k, d):
    if len(rows) != n - k or any(len(s) != n for s in rows):
        raise ValueError("bad dimensions")
    basis = {}

    def reduce_word(x):
        while x and x.bit_length() in basis:
            x ^= basis[x.bit_length()]
        return x

    for s in rows:
        x = reduce_word(packed(s))
        if not x:
            raise ValueError("rank defect")
        basis[x.bit_length()] = x
    atoms = [[(z, 1 << (2 * i)), (x, 2 << (2 * i)), (x ^ z, 3 << (2 * i))]
             for i, (x, z) in enumerate(columns(rows))]
    for s in rows:
        h = 0
        for i, a in enumerate(s):
            if a != "I":
                h ^= atoms[i][ALPHA.index(a) - 1][0]
        if h:
            raise ValueError("commutation")

    # Weight up to d-1. Each syndrome must have a unique residue modulo the stabilizer.
    left = {0: 0}
    pure = True

    def level(w):
        for c in itertools.combinations(atoms, w):
            for p in itertools.product(*c):
                y = u = 0
                for syn, bit in p:
                    y ^= syn
                    u |= bit
                yield y, u

    half = (d - 1) // 2
    for w in range(1, half + 1):
        for y, u in level(w):
            if y in left:
                if reduce_word(u ^ left[y]):
                    raise ValueError("short logical")
                pure = False
            else:
                left[y] = u
    extra = (d - 1) - half
    if extra > half:
        for y, u in level(extra):
            if y in left:
                if reduce_word(u ^ left[y]):
                    raise ValueError("short logical")
                pure = False
    # For even d this finds a collision among half-distance errors.
    # For odd d the shorter half is already in the dictionary.
    for y, u in level(d - half if d % 2 else d // 2):
        if y in left:
            v = u ^ left[y]
            if reduce_word(v):
                out = decode(v, n)
                if out.count("I") != n - d:
                    raise ValueError("wrong witness weight")
                return pure, out
        elif d % 2 == 0:
            left[y] = u
    raise ValueError("no logical at requested distance")


OMAR = {
    "omar.txt": "a436f4d37b02d8c7d133039c28658e3317fe430f2ac6403d54b1fdb0e63c8203",
    "omar9.txt": "1cc07397fc17141a8bcc6564591dd86c72b7d654e087548544442edebadfcb6f",
    "omar10.txt": "04fdd79d08733f519883ecf03fcaf1d647b61138a02a3ef4e0b0cb83f4af1f7a",
}


def from_omar(folder):
    for filename, expected in OMAR.items():
        raw = (folder / filename).read_bytes()
        if hashlib.sha256(raw).hexdigest() != expected:
            raise ValueError(f"input {filename} failed SHA-256")
        obj = json.loads(raw)
        for record in obj.get("codes") or obj["records"]:
            n, k, d = (record[f] for f in "nkd")
            if (d == 7 and n > 42) or (d == 6 and n > 100) or (n, k) == (25, 5):
                continue
            if "pauli_rows" in record:
                rows = record["pauli_rows"]
            elif "H_gf4" in record:
                rows = ["".join(labels[x] for x in s) for labels in ("IXZY", "IZYX")
                        for s in record["H_gf4"]]
            else:
                xz = record["H_gf2"]
                rows = ["".join(ALPHA[a + 2*b] for a, b in zip(x, z))
                        for x, z in zip(xz["X"], xz["Z"])]
            yield n, k, d, rows, filename + " " + record["id"]


def propagate(batch, table):
    # Keep both a check and its physical qubit fixed, or promote a minimum logical.
    # Validate every output directly. Stop each chain as soon as the table ties.
    for key in [(25, 8), (34, 11)]:
        batch.pop(key)
    for (n, k), (rows, d, method, source, detail) in sorted(batch.items()):
        if d < 6 or n > 100:
            continue
        for newk in range(k, 0, -1):
            if d <= table[n, newk][0]:
                break
            if newk < k:
                logical = exact(rows, n, newk + 1, d)[1]
                rows = rows + [logical]
            for newn in range(n, 101):
                if d <= table[newn, newk][0]:
                    break
                delta = newn - n
                out = [s + "I"*delta for s in rows]
                out.extend("I"*i + "Z" + "I"*(newn-i-1) for i in range(n,newn))
                batch.setdefault((newn, newk), (out, d, "chain", source,
                                f"from {n} {k} add {k-newk} checks then {delta} frozen sites"))


def main(folder):
    with (HERE.parent / "data/grassl.csv").open() as f:
        table = {(int(n), int(k)): (int(a), int(b)) for n, k, a, b in list(csv.reader(f))[1:]}
    batch = {}
    for n, k, d, rows, source, filename in records(folder):
        batch.setdefault((n, k), (rows, d, "published", source, filename))
    for n, k, d, rows, info in from_omar(folder):
        batch.setdefault((n, k), (rows, d, "omar", "", info))
    for n in (36, 38):
        raw = (HERE / f"cap{n}.txt").read_text().splitlines()
        rows = ["".join(labels[int(x)] for x in s) for labels in ("IXZY","IZYX") for s in raw]
        batch[n, n - 10] = (rows, 4, "cap", "", "arXiv 0905.1059")
    seed = batch[65, 54][0]
    K = list(wedge_kernel(seed))
    with tempfile.TemporaryDirectory() as tmp:
        for program in ("masks", "orbits", "hermitian", "bicycle"):
            subprocess.run(["cc", "-std=c11", "-O3", "-march=native", HERE / (program + ".c"),
                            "-o", Path(tmp) / program], check=True)
        data = "".join(f"{x & ((1 << 64) - 1)} {x >> 64}\n" for x in K)
        scan = subprocess.check_output([Path(tmp) / "masks"], input=data, text=True)
        subprocess.run(["cc", "-std=c11", "-O3", HERE / "masks.c", "-o", Path(tmp) / "scalar"], check=True)
        if scan != subprocess.check_output([Path(tmp) / "scalar"], input=data, text=True):
            raise ValueError("scalar and native puncture scans disagree")
        for line in scan.splitlines():
            n, i, x, y = map(int, line.split())
            if n in (37, 39, 53, 57):
                mask = x | (y << 64)
                rows = ["".join(c for j, c in enumerate(r) if mask >> j & 1) for r in seed]
                batch[n, n - 11] = (rows, 4, "restriction", "23295497", f"65 sites keep {mask:#x} at {i}")
        for spec in ["11,11,13,3,3 7 7", "73,3,3,3 9 9 1", "1023 10 10",
                     "31,31,3,3,3,3 5 5 5 5 5", "8191 13 13", "1237,3 21 21 1"]:
            result = subprocess.check_output([Path(tmp) / "orbits", "4", "500000", "1",
                                              *spec.split()], text=True).splitlines()
            n, k, step, count = map(int, result[0].split())
            if len(result) != 1 + n - k:
                raise ValueError("no hit")
            batch[n, k] = (result[1:], 4, "orbit", "", spec + f" at {step} ({count} commuting)")
        gb_trials = [(7,2), (8,2), (9,2), (9,4), (10,2), (10,4), (11,2), (12,4),
                     (12,6), (12,8), (13,2), (14,4), (15,6)]
        with (HERE / "bicycle.csv").open("w", newline="") as f:
            w = csv.writer(f, lineterminator="\n")
            w.writerow(["n", "k", "pairs", "unresolved", "Grassl_lo", "strict_hits"])
            for m, k in gb_trials:
                response = subprocess.check_output([Path(tmp) / "bicycle", str(m), str(k), "7"], text=True)
                n, k1, count, unknown, best, *_ = map(int, response.split())
                lo = table[n, k1][0]
                if unknown or best > lo:
                    raise ValueError("bicycle result changed")
                w.writerow([n,k1,count,unknown,lo,0])
        qc_trials = [(8, 1, 6, 30000000), (8, 0, 6, 30000000), (7, 1, 6, 30000000),
                     (9, 1, 6, 30000000), (11, 0, 7, 30000000), (11, 1, 7, 30000000)]
        with (HERE / "hermitian.csv").open("w", newline="") as f:
            w = csv.writer(f, lineterminator="\n")
            w.writerow(["n","k","target","twist","samples","orthogonal","chosen_a","chosen_b"])
            for args in qc_trials:
                result = subprocess.check_output([Path(tmp) / "hermitian", *map(str, args)],
                                                 text=True).splitlines()
                head = result[0].split()
                if len(result) > 1:
                    exact(result[1:], 3*args[0], args[0], args[2])
                w.writerow(head if args[:2] == (11,1) else head[:6] + ["", ""])
                if len(result)>1 and args[0] == 11 and args[1] == 1:
                    batch[33, 11] = (result[1:], 7, "quasitwisted", "", result[0])
    seed = batch[17, 5][0]
    S = [0] + [v for x, z in columns(seed) for v in (x, z, x ^ z)]
    omitted = min(set(range(1 << 12)) - {x ^ y ^ z for x, y, z in itertools.product(S, repeat=3)})
    batch[17, 6] = (remove_syndrome(seed, omitted), 4, "projection", "23303035", f"17 sites kernel {omitted}")
    propagate(batch, table)
    records_out, provenance = [], []
    for (n, k), (rows, d, method, source, detail) in sorted(batch.items()):
        lo, hi = table[n, k]
        if d < lo or d > hi:
            raise ValueError(f"outside table interval {n} {k} {d}")
        print(n, k, d, method, flush=True)
        pure, logical = exact(rows, n, k, d)
        records_out.append(dict(name=f"{method}-{n}-{k}", n=n, k=k, d=d, pure=pure, rows=rows, logical=logical))
        provenance.append([n, k, d, lo, hi, method, source, detail])
    (HERE / "codes.json").write_text(json.dumps(records_out, indent=2) + "\n")
    with (HERE / "provenance.csv").open("w", newline="") as f:
        w = csv.writer(f, lineterminator="\n")
        w.writerow(["n","k","d","lo","hi","method","zenodo","details"])
        w.writerows(provenance)


if __name__ == "__main__":
    main(Path(sys.argv[1]))
