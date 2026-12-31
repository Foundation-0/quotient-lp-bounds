"""Re-run the exact acceptance tests, or seal the static files after documentation."""
import hashlib
import os
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parent
os.chdir(root)
os.environ.update(CUDA_VISIBLE_DEVICES="",PYTHONDONTWRITEBYTECODE="1",LC_ALL="C")


def digest(data):
    return hashlib.sha256(data).hexdigest()


def checks():
    rows = ["CUDA_VISIBLE_DEVICES=\"\" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C",
            "Python "+sys.version.split()[0]]
    for task,file in (("verify_spherical_codes","verification"),("mutate_spherical_codes","mutation_audit"),
                      ("check_known_codes","point_checks")):
        ref = None
        for flags in ("-I -B","-I -O -B","-I -B -W error"):
            cmd = [sys.executable,*flags.split(),task+".py"]
            proc = subprocess.run(cmd,capture_output=True)
            if proc.returncode or proc.stderr or not proc.stdout:
                raise RuntimeError((task,flags,proc.returncode,proc.stderr,proc.stdout[-512:]))
            if ref is not None and proc.stdout!=ref:
                raise RuntimeError("output mismatch "+task)
            ref = proc.stdout
            line = " ".join(["python",flags,task+".py","exit=0 stderr=0 bytes="+str(len(ref)),"sha256="+digest(ref)])
            print(line,flush=True)
            rows.append(line)
        Path(file+".txt").write_bytes(ref)
    rows.append("PASS 9 clean exits and byte-identical stdout per script")
    Path("parity.txt").write_text("\n".join(rows)+"\n")


def seal():
    files = []
    skip = {"SHA256SUMS",".work",".cache","__pycache__"}
    for p in root.iterdir():
        if p.name in skip or p.suffix in {".log",".pyc"} or p.name.startswith("BRIEF_"):
            continue
        if p.is_file():
            files.append(p.name)
        elif p.is_dir():
            files.extend(q.relative_to(root).as_posix() for q in p.rglob("*")
                         if q.is_file() and "__pycache__" not in q.parts
                         and q.suffix != ".pyc")
    Path("SHA256SUMS").write_text("".join(digest(Path(f).read_bytes())+"  "+f+"\n" for f in sorted(files)))
    subprocess.run([sys.executable,"-I","-B","verify_spherical_codes.py","--seal"],check=True)
    subprocess.run(["sha256sum","-c","SHA256SUMS"],check=True)


if __name__=="__main__":
    if sys.argv[1:]==["seal"]:
        seal()
    elif not sys.argv[1:]:
        checks()
    else:
        sys.exit("usage: python reproduce.py [seal]")
