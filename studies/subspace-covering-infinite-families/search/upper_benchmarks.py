"""Read dated covering-code comparator snapshots. Run from the project root."""
from math import comb, ceil
from fractions import Fraction
from pathlib import Path
import csv
import re

SOURCE = Path(__file__).resolve().parents[1] / "prior_art" / "cover"
FIELDS = "q n R Keri_L Keri_U Leaps_L Leaps_U L U L_source U_source alt_L alt_U".split()


def read_sources():
    keri, leaps, gp, quant, baseline = {}, {}, {}, {}, {}
    # Keri's superscripts count isomorphism classes on exact entries.
    exact = {(2, 15, 1): 2048, (2, 23, 3): 4096, (3, 6, 3): 6, (3, 11, 2): 729}
    for q, stop in [(2, 33), (3, 14), (4, 11)]:
        pages = (SOURCE / f"{q}.txt").read_text().split("\f")
        for j, page in enumerate(pages[:2 if q == 2 else 1]):
            for line in page.splitlines():
                if not re.match(r"^\s*\d+\s+", line):
                    continue
                cells = re.findall(r"\d+(?:–\d+)?", line)
                n = int(cells.pop(0))
                if n < (14 if q == 2 else 6):
                    continue
                for r, value in enumerate(cells[:3], 1+3*j):
                    k = q, n, r
                    if k in exact:
                        if not value.startswith(str(exact[k])):
                            raise ValueError(line)
                        value = str(exact[k])
                    parts = value.split("–")
                    keri[k] = int(parts[0]), int(parts[-1])
                if n == stop:
                    break
    for line in (SOURCE / "leaps.html").read_text().splitlines():
        match = re.search(r'href="/constants/covering-code-([234])-(\d+)-(\d+)"', line)
        if match:
            values = [int(x) for x in re.findall(r"\$(\d+)\$", line)]
            leaps[tuple(map(int, match.groups()))] = values[0], values[-1]
    # Gijswijt-Polak, arXiv:2504.01932v2, Tables 1, 2, 3.
    for q, page in zip((2, 3), (SOURCE / "sdp.txt").read_text().split("\f")[18:21]):
        for line in page.splitlines():
            if not re.match(r"^\s*\d+\s+\d+", line):
                continue
            a = list(map(int, line.split()))
            if len(a) == 6:
                if a[0] == 4:
                    gp[4, a[1], a[2]] = a[4]
            else:
                for i in range(0, len(a), 5):
                    gp[q, a[i], a[i+1]] = a[i+3]
    if not (gp[2,27,3] == 41012 and gp[3,14,2] == 12323 and gp[4,11,3] == 885):
        raise ValueError("Gijswijt-Polak transcription")
    # The appendix also reports lengths outside Kéri's grid. These
    # decimals are literature thresholds only, never proof input.
    appendix=(SOURCE / "sdp.txt").read_text().split("Computational results for nonbinary covering codes")[-1]
    ternary,quaternary=appendix.split("Table 7: Bounds for q = 3")
    for q,table,lo,hi in [(3,ternary,15,16),(4,quaternary.split("Table 8:")[0],12,13)]:
        for line in table.splitlines():
            if re.match(r"^\s*\d+\s+\d+\.",line) and lo<=int(line.split()[0])<=hi:
                n,*values=line.split()
                for r,x in enumerate(values[:3],1):
                    gp[q,int(n),r]=ceil(Fraction(x))
    if (gp[3,15,3],gp[4,12,2],gp[4,13,2])!=(3567,27021,91312):
        raise ValueError("Gijswijt-Polak appendix")
    for n,r,value in re.findall(r"K\((\d+),(\d+)\)</a></td><td><strong>≤ ([\d,]+)", (SOURCE / "quant.html").read_text()):
        quant[2,int(n),int(r)] = int(value.replace(",", ""))
    if "K(20,3)≤ 1984" not in (SOURCE / "proofxiv.html").read_text():
        raise ValueError("ProofXiv transcription")
    with (SOURCE / "baseline.csv").open() as stream:
        for row in csv.DictReader(stream):
            baseline[tuple(int(row[k]) for k in FIELDS[:3])] = row["proved_L"], row["proved_U"]
    return keri, leaps, gp, quant, baseline


def ceil_ratio(a,b):
    return -(-a//b)


def published(q,n,r):
    def v(radius):
        return sum(comb(n,j)*(q-1)**j for j in range(radius+1))
    N = q**n
    lower = {"Sphere":ceil_ratio(N,v(r))}
    e = (-(n-r)*(q-1)) % (r+1)
    if e:
        # van Wee, Chapters 1 (Thm. 9) and 5 (Thm. 6).
        g = n-r if q == 2 else n*(q-1)-r-1+e
        lower["vanWee"] = ceil_ratio((g+e)*N, g*v(r)+e*v(r-1))
    if q == 3 and r == 1:  # Chapter 5, Thm. 14
        if n%3 == 2:
            lower["vanWee14"] = ceil_ratio((v(2)+1)*N,v(2)*v(1)-1)
        if n%3 == 0:
            lower["vanWee14"] = ceil_ratio((v(2)-1)*N,(v(2)-2)*v(1)+1)
    if q == 3 and r == 1 and n%3 == 0:
        lower["Hab9"] = ceil_ratio((4*n*n+2*n+5)*N,(2*n+1)*(4*n*n+2*n-3)+8)
    if q == 3 and r == 1 and n%3 == 2:
        packing = N//(2*n+1)
        lower["Hab11"] = ceil_ratio((2*n*n+n+5)*N-3*packing,(2*n+1)*(2*n*n+n+1)-1)
    if q == 3 and r == 2 and n%6 == 3:
        lower["Hab14"] = ceil_ratio((2*n*n+1)*N, (2*n*n-n-2)*(2*n*n+1)+(n+3)*(2*n+1))
    return lower


def rows():
    keri, leaps, gp, quant, baseline = read_sources()
    upper = {(4,5,1):64, (3,4,1):9, (3,5,1):27, (2,7,1):16, (2,8,1):32, (2,9,1):62, (2,10,1):120, (2,11,1):192, (2,12,1):380, (2,13,1):704}
    for q, start, stop, first, lastpage in [(2,14,38,2,33),(3,6,18,1,14),(4,6,18,1,11)]:
        for n in range(start,stop+1):
            for r in range(first,first+3):
                key = q,n,r
                a,b = keri.get(key,("",""))
                c,d = leaps.get(key,("",""))
                if n<=lastpage and not a or n <= {2:22,3:14,4:11}[q] and not c:
                    raise ValueError(("Missing table entry",key))
                lows, highs = {}, {}
                if a:
                    lows["Keri"], highs["Keri"] = a,b
                if key in gp:
                    lows["GP"] = gp[key]
                if c:
                    lows["Leaps"], highs["Leaps"] = c,d
                if key in quant:
                    highs["Quantavane"] = quant[key]
                if key == (2,20,3):
                    highs["ProofXiv"] = 1984
                lows.update(published(q,n,r))
                if n>start:
                    highs["extend"] = upper[q,n-1,r]*q
                if q == 2 and r == 3 and n>=37:
                    highs["linear37"] = 2**(n-12)
                if q == 2 and r == 4 and n>=35:
                    highs["Golay+OW"] = 704*2048*2**(n-35)
                if q == 2 and r == 4 and n>=37:
                    highs["Golay+Ham"] = 2**(n-15)
                if q == 3 and r == 3 and n>=15:
                    highs["Golay+Ham"] = 3**(n-7)
                if q == 4 and r == 3 and n>=13:
                    highs["Octa+Ham"] = 4**(n-6)
                for j in range(1,n):
                    for s in range(1,r):
                        x = q,j,s
                        y = q,n-j,r-s
                        left = upper.get(x, keri.get(x,(0,0))[1])
                        right = upper.get(y, keri.get(y,(0,0))[1])
                        if left and right and left*right < min(highs.values()):
                            highs[f"sum({j}+{n-j};{s}+{r-s})"] = left*right
                L,U = max(lows.values()), min(highs.values())
                upper[key] = U
                if L>U:
                    raise ValueError(key)
                yield [*key,a,b,c,d,L,U,max(lows,key=lows.get),min(highs,key=highs.get),*baseline.get(key,("",""))]


if __name__ == "__main__":
    with (SOURCE.parents[1]/"results/covering_comparators.csv").open("w") as stream:
        out = csv.writer(stream,lineterminator="\n")
        out.writerow(FIELDS)
        out.writerows(rows())
