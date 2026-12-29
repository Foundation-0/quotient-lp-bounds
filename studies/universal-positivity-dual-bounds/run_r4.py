"""Recheck proof integrity and compare isolated verification transcripts."""
import ast
import hashlib
import os
from pathlib import Path
import resource
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
os.chdir(ROOT)
os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})
os.environ.update(OMP_NUM_THREADS="1",CUDA_VISIBLE_DEVICES="",OPENBLAS_NUM_THREADS="1")
modes = (("-I","-B"),("-I","-O","-B"),("-I","-B","-W","error"))

def check(ok, why):
    if not ok:
        raise SystemExit(why)

def verify_manifest():
    paths = set()
    for row in Path("SHA256SUMS").read_text().splitlines():
        digest,path = row.split("  ",1)
        check(path not in paths and Path(path).name==path,"manifest entry")
        check(hashlib.sha256(Path(path).read_bytes()).hexdigest()==digest,path)
        paths.add(path)
    check(paths=={p.name for p in ROOT.iterdir() if p.is_file() and
                  p.suffix in (".md",".lean",".py",".json",".sh",".txt")},"incomplete manifest")

def run():
    check(sys.argv[1:] in ([],['--record']),"unexpected option")
    record = sys.argv[1:]==['--record']
    if not record:
        verify_manifest()
    for path in ROOT.glob("*.py"):
        tree = ast.parse(path.read_bytes())
        check(not any(isinstance(n,ast.Assert) or isinstance(n,ast.Constant)
                      and type(n.value) in (float,complex) for n in ast.walk(tree)),path.name)
    formal = Path("UniversalPositivityDual.lean").read_text()
    check([s for s in formal.splitlines() if s.startswith("import ")]==["import Init"],"imports")
    check(not any(w in formal for w in ("sorry","axiom","unsafe","native_decide","admit")),"proof token")
    ref = None
    for flags in modes:
        p = subprocess.run([sys.executable,*flags,'verify_exact.py'],capture_output=True)
        if p.returncode or p.stderr:
            sys.stderr.buffer.write(p.stderr)
            raise SystemExit("failed isolated verification")
        if ref is None:
            ref = p.stdout
        check(p.stdout==ref,"mode disagreement")
    digest = hashlib.sha256(ref).hexdigest()
    footer = ("".join(" ".join(mode)+" exit 0 stderr empty sha256 "+digest+"\n" for mode in modes)
              +"No assertion statements or floating literals. Three matching outputs.\n")
    receipt = ref+footer.encode()
    if record:
        Path('R4.txt').write_bytes(receipt)
    else:
        check(Path('R4.txt').read_bytes()==receipt,"receipt mismatch")
        verify_manifest()
    sys.stdout.buffer.write(receipt)
    print("max child RSS in KiB",resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)

if __name__=='__main__':
    run()
