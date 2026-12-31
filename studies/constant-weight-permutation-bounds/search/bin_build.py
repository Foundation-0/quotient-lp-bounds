"""Rebuild unrestricted binary witnesses using only Python and a C11 compiler.

The auxiliary searches are optional and have finite budgets. Run this script
from any directory. Outputs go into witnesses by default, or to --out DIR.
"""

import argparse
import json
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
FLAGS = "-O3 -march=native -std=c11 -Wall -Wextra -Werror -Wpedantic".split()
# Translation kernel recovered from the Elssel and Zimmermann construction
# (Leaps in Bounds numerical certificate for A(26,10) >= 384).
KERNEL = [39546922, 9932903, 5351673, 19652961, 3228542, 1469741]


def span(rows):
    words = [0]
    for row in rows:
        words.extend([row ^ x for x in words])
    return words


def milshtein():
    # From the Milshtein parity-extended construction in Leaps in Bounds.
    # The 192 supplied representatives are invariant under XOR with 9048.
    # Adding this fifth translation halves the number of representatives.
    kernel = span([4080, 28680, 33252, 66018, 9048])
    leaders = [
        9,
        23,
        90,
        111,
        189,
        240,
        294,
        315,
        320,
        380,
        401,
        470,
        554,
        596,
        658,
        673,
        711,
        748,
        797,
        873,
        900,
        943,
        987,
        994,
        1056,
        1100,
        1162,
        1172,
        1254,
        1275,
        1325,
        1355,
        1415,
        1458,
        1501,
        1505,
        1551,
        1596,
        1625,
        1650,
        1719,
        1728,
        1818,
        1841,
        1862,
        1919,
        1929,
        2036,
        4098,
        4158,
        4196,
        4236,
        4307,
        4329,
        4376,
        4437,
        4451,
        4517,
        4522,
        4559,
        4647,
        4703,
        4721,
        4761,
        4788,
        4810,
        4865,
        4914,
        4940,
        5022,
        5111,
        5112,
        5137,
        5239,
        5240,
        5279,
        5283,
        5317,
        5390,
        5428,
        5458,
        5561,
        5576,
        5630,
        5636,
        5673,
        5699,
        5818,
        5852,
        5871,
        5911,
        5989,
        5994,
        6018,
        6060,
        6097,
    ]
    return sorted(x ^ y for x in kernel for y in leaders)


def switches(test_seventh=False):
    # The six extras, the eight cosets, and 65 initial shift labels come
    # from projecting Nijatzz's 262-word construction to the extended
    # Hamming code after puncturing the low bit. The remaining 11 shifts
    # start at random. All 76 labels can move throughout the C11 search.
    rm = span([255, 3855, 13107, 21845, 65535])
    reps = [0, 854, 1379, 1594, 4472, 4637, 5198, 5924]
    core = sorted(x ^ y for x in rm for y in reps)
    extras = [2553, 29041, 30907, 39219, 49395, 53688]
    labels = (
        "080b000050001003a0000000b000a6000b000000000003001800000000050000"
        "00000700050800000005930005000a000f003000b0100000b600a00356gd0002"
        "0300000006e00000060060004a50000e00000001160000000000000000009000"
        "ba0b03000005a000ba050f00005b0600500000000b0000000600000000000300"
    )
    prior = [(1 << int(c, 17)) >> 1 for c in labels]
    if len(prior) != 256 or sum(map(bool, prior)) != 65:
        raise ValueError("invalid switch hints")
    data = [*core, *prior]
    if test_seventh:
        hamming = {0}
        for row in core:
            if row not in hamming:
                hamming |= {x ^ row for x in hamming}
        for z in sorted(hamming.difference(core)):
            if min((z ^ y).bit_count() for y in extras) >= 6:
                data.extend([*extras, z])
    else:
        data.extend(extras)
    return " ".join(map(str, data))


def golay_split():
    # Cyclic Golay generator x^11 + x^9 + x^7 + x^6 + x^5 + x + 1.
    # Append parity, then split bit 0 into two bits with the same XOR.
    # A change of the original bit still costs at least one Hamming unit.
    for x in span([0xAE3 << j for j in range(12)]):
        x |= (x.bit_count() & 1) << 23
        yield x ^ (0x1000001 if (x & 6) == 6 else 0)


def laaksonen():
    # Section 3.3 of arXiv:1604.06022. The last 24 coordinates of each
    # 48-bit representative complement the first 24.
    generators = [
        [
            (1, 27, 30, 12),
            (2, 28, 31, 10),
            (3, 6, 36, 25),
            (4, 7, 34, 26),
            (5, 8, 35, 33),
            (9, 29, 32, 11),
            (13, 39, 42, 24),
            (14, 40, 43, 22),
            (15, 18, 48, 37),
            (16, 19, 46, 38),
            (17, 20, 47, 45),
            (21, 41, 44, 23),
        ],
        [
            (1, 36, 26, 33, 11, 31),
            (2, 9, 35, 7, 25, 12),
            (3, 4, 6, 29, 10, 32),
            (5, 34, 8, 27, 28, 30),
            (13, 48, 38, 45, 23, 43),
            (14, 21, 47, 19, 37, 24),
            (15, 16, 18, 41, 22, 44),
            (17, 46, 20, 39, 40, 42),
        ],
    ]
    maps = [{i - 1: j - 1 for c in g for i, j in zip(c, c[1:] + c[:1])} for g in generators]
    seeds = [0x9521FF, 0x22889F, 0x4E4CEF, 0x1AF1AF, 0x2B2B27, 0x4B976D]
    queue = [int(f"{x:024b}"[::-1], 2) for x in seeds]
    queue = [x | ((x ^ 0xFFFFFF) << 24) for x in queue]
    seen = set(queue)
    for x in queue:
        for g in maps:
            y = sum(((x >> i) & 1) << g[i] for i in range(48))
            if y not in seen:
                queue.append(y)
                seen.add(y)
    words = [x & 0xFFFFFF for x in queue]
    shift = min(words)
    return sorted(x ^ shift for x in words)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=HERE.parent / "witnesses")
    parser.add_argument("--extra-search", action="store_true")
    args = parser.parse_args()
    os.environ["CUDA_VISIBLE_DEVICES"] = ""
    args.out.mkdir(parents=True, exist_ok=True)

    def save(n, d, words, expected):
        if len(words) != expected:
            raise ValueError("unexpected number of words")
        obj = dict(family="bin", n=n, d=d, size=len(words), words=words)
        dest = args.out / f"bin_{n}_{d}.json"
        dest.write_text(json.dumps(obj, separators=(",", ":")) + "\n")

    save(17, 4, milshtein(), 3072)
    save(25, 8, list(golay_split()), 4096)
    code24 = laaksonen()
    save(24, 10, code24, 136)
    with tempfile.TemporaryDirectory() as tmp:
        names = ["bin_switch", "bin_cosets", "bin_trade"]
        for name in names:
            subprocess.run(["cc", *FLAGS, HERE / (name + ".c"), "-o", Path(tmp) / name], check=True)

        def run(name, params, data="", optional=False):
            p = subprocess.run(
                [Path(tmp) / name, *map(str, params)],
                input=data,
                capture_output=False,
                stdout=subprocess.PIPE,
                text=True,
            )
            if optional and p.returncode == 1:
                return None
            p.check_returncode()
            return json.loads(p.stdout)["words"]

        code17 = run("bin_switch", [6, 40000], switches())
        save(17, 6, code17, 262)
        save(26, 10, run("bin_cosets", [26, 10, 6, *KERNEL]), 384)
        save(27, 12, run("bin_cosets", [27, 12, 2, *KERNEL]), 128)
        if args.extra_search:
            trials = [
                ("bin_switch", [7, 100000], switches(True)),
                ("bin_cosets", [26, 10, 7, *KERNEL], ""),
                ("bin_cosets", [27, 12, 3, *KERNEL], ""),
                ("bin_trade", [17, 6, 5, 263, 1000000, 617], " ".join(map(str, code17))),
                ("bin_trade", [24, 10, 6, 137, 600000, 775], " ".join(map(str, code24))),
            ]
            for name, params, data in trials:
                result = run(name, params, data, optional=True)
                if result is not None:
                    print("candidate", name, params, result)


if __name__ == "__main__":
    main()
