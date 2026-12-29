"""Build finite syndrome and amalgamation witnesses."""
from itertools import product
import json
from pathlib import Path

DIR = Path(__file__).resolve().parents[1] / "certificates/upper"


def remainder_columns(n,q,g):
    v = [1]+[0]*(len(g)-2)
    cols = []
    for _ in range(n):
        cols.append(sum(x*q**i for i,x in enumerate(v)))
        v = [(x-y*v[-1])%q for x,y in zip([0]+v,g[:-1])]
    return cols


def hamming(q,r):
    return [sum(x*q**i for i,x in enumerate(t))
            for t in product(range(q),repeat=r) if any(t) and next(x for x in t if x) == 1]


def join(q,a,A,B):
    return A[:-1]+[A[-1]+q**a*B[0]]+[q**a*y for y in B[1:]]


def ow():
    seen, pending = set(), [0,19]
    while pending:
        x = pending.pop()
        if x in seen:
            continue
        seen.add(x)
        pending.append((x*2)%8192+x//4096)
        y = x ^ 261
        for a,b in [(2,8),(3,9),(4,5),(6,10)]:
            if (y>>a ^ y>>b)&1:
                y ^= (1<<a)+(1<<b)
        pending.append(y)
    return sorted(seen)


def build():
    rows = []
    def family(q,nmax,r,rank,columns,method,centers=(0,)):
        rows.append(dict(q=q,nmax=nmax,R=r,rank=rank,H=columns,method=method,S=list(centers)))

    G2 = remainder_columns(23,2,[1,1,0,0,0,1,1,1,0,1,0,1])
    G3 = remainder_columns(11,3,[2,2,1,2,0,1])
    family(2,38,3,11,G2,"binary Golay")
    for t in (2,3,4):
        family(2,38,4,11+t,join(2,11,G2,hamming(2,t)),f"Golay+Ham{2**t-1} overlap")
    family(2,24,4,11,G2,"binary Golay")
    family(2,38,2,7,[3,18,53,80,122,43,111,13,99,64,70,95,52,114,25,82,10,46,14],"baseline matrix")
    family(2,38,2,8,join(2,4,hamming(2,4),hamming(2,4)),"Ham15+Ham15 overlap")
    family(2,18,2,6,join(2,3,hamming(2,3),hamming(2,3))+[0],"Ham7+Ham7 overlap")
    for r in (3,4):
        for t in (2,3):
            base = join(2,3,hamming(2,3),hamming(2,3))
            base = join(2,6,base,hamming(2,t))
            family(2,22,r,6+t,base,f"3 Hamming codes overlap")
    family(3,18,2,5,G3,"ternary Golay")
    family(3,18,1,3,hamming(3,3),"ternary Hamming 13")
    family(3,12,1,2,hamming(3,2)+[0,0],"ternary Hamming 4")
    family(3,10,2,4,hamming(3,2)+[9*x for x in hamming(3,2)],"two ternary Hamming codes")
    family(3,18,3,7,G3+[243*x for x in hamming(3,2)],"ternary Golay times Hamming")
    family(3,14,3,5,G3,"ternary Golay")
    # Integer column exchanges with the number of missing syndromes as cost.
    for q, n, r, m, cols in [
        (2,14,3,8,[228,83,239,126,142,185]),
        (2,18,3,9,[7,344,254,334,392,51,437,238,467]),
        (2,16,4,10,[880,756,287,919,570,201]),
        (2,26,2,8,[225,41,157,96,122,174,23,215,216,70,40,178,93,99,226,131,9,236]),
        (3,8,3,5,[101,79,214]),
        (3,11,3,6,[165,188,572,449,392]),
        (3,14,3,7,[373,1876,1116,1169,1255,964,1582])
    ]:
        family(q,38 if q==2 else 18,r,m,[q**i for i in range(m)]+cols,f"syndrome search {n}")
    trial = [json.loads(line) for line in (DIR/"tabu.jsonl").read_text().splitlines()]
    normal = next(t for t in trial if t["q"]==2 and t["n"]==14 and t["misses"]==0)
    A = [2**i for i in range(12)]+normal["columns"]
    for j in range(14):
        matrix = join(2,12,A[:j]+A[j+1:]+[A[j]],hamming(2,3))
        missing = set(range(32768))
        syndromes = {0}
        for _ in range(3):
            syndromes |= {x^y for x in syndromes for y in matrix}
        for s in normal["centers"]:
            missing.difference_update(x^s for x in syndromes)
        if not missing:
            family(2,22,3,15,matrix,f"248 + Hamming overlap at {j}",normal["centers"])
            break
    amalgam = dict(seed=ow(),H=G2)
    (DIR/"amalgam.json").write_text(json.dumps(amalgam,separators=(",",":"))+"\n")
    (DIR/"syndrome.json").write_text(json.dumps(rows,indent=1)+"\n")


if __name__ == "__main__":
    build()
