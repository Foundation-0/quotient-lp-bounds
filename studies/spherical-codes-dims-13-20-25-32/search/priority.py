"""Prioritize cases by residual and time spent in the initial solve."""
import csv
import sys
from pathlib import Path
bench={(int(r['d']),int(r['N'])):int(r['source_N']) for r in csv.DictReader(open('prior_art/benchmarks.csv'))}
retry={}
advanced=set()
tested=set()
for stage in ['sweep','deep1','deep2','deep3','deep4']:
    path=Path(f'search/{stage}.log')
    if not path.exists():continue
    for line in path.read_text().splitlines():
        key,k,goal,gain,f,it,edges,elapsed=line.split()
        d,n=map(int,key.split('-'))
        if float(gain)>1e-10 or (float(gain)>1.001e-12 and bench.get((d,n-1))==n):
            advanced.add(key)
        if stage=='sweep' and k=='0' and int(it)==1300 and float(gain)<1.001e-12:
            retry[key]=float(f)
        if stage!='sweep':
            tested.add(key)
print("Continuation candidates", sorted(advanced), file=sys.stderr)
print(''.join(k+'\n' for k in sorted(retry,key=retry.get) if k not in tested and retry[k]<85),end='')
