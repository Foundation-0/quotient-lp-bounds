"""Optional search from fresh seeds. Uses NumPy, SciPy and gmpy2."""

from pathlib import Path
import generate
import binary
import assemble
import subprocess
import sys

cyclic = [
    (4, 9, 2, 1, 57),
    (4, 13, 22, 5, 14),
    (4, 21, 6, -1, 98),
    (4, 25, 7, -3, 46),
    (4, 27, 7, -5, 33),
    (5, 5, 5, 2, 4),
    (5, 7, 5, 2, 11),
    (5, 9, 5, 2, 25),
    (5, 11, 9, 2, 28),
    (5, 13, 7, 1, 64),
]
phase = [
    ("O", 15, 7, 1),
    ("T", 17, 5, 5),
    ("O", 31, 8, 9),
    ("T", 33, 8, 23),
    ("T", 35, 9, 23),
    ("T", 37, 10, 25),
    ("O", 41, 11, 15),
    ("O", 43, 11, 17),
    ("O", 45, 12, 19),
    ("O", 47, 12, 20),
]

if __name__ == "__main__":
    if Path("tmp").exists():
        raise ValueError("use a fresh copy of the search directory")
    for case in cyclic:
        generate.run(*case, 350, 50)
    for case in phase:
        binary.run(*case, 150, 50)
    names = ["-".join(map(str, case)) + ".txt" for case in cyclic + phase]
    subprocess.run([sys.executable, "polish.py", *names], check=True)
    subprocess.run([sys.executable, "lp.py"], check=True)
    assemble.assemble()
