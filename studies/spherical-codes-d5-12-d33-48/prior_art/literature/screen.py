"""Screen archived published metadata. Run offline, passing --write to regenerate CSVs."""
from collections import Counter
import csv
from fractions import Fraction
import gzip
import hashlib
import io
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parent
DIMS = (*range(5, 13), *range(33, 49))


def table(path, header, rows):
    s = io.StringIO()
    w = csv.writer(s, lineterminator='\n')
    w.writerow(header.split(','))
    w.writerows(rows)
    path = ROOT / path
    expected = s.getvalue().encode('ascii')
    if sys.argv[1:] == ['--write']:
        path.write_bytes(expected)
    elif path.read_bytes() != expected:
        raise ValueError('regeneration mismatch in ' + path.name)


def verify_sources():
    with (ROOT / 'sources.csv').open(encoding='utf-8', newline='') as f:
        files = set()
        for row in csv.DictReader(f):
            name = row['file_if_included']
            if name:
                data = (ROOT / name).read_bytes()
                if name.endswith('.gz'):
                    data = gzip.decompress(data)
                if name in files or len(data) != int(row['bytes']) or hashlib.sha256(data).hexdigest() != row['sha256']:
                    raise ValueError('source mismatch at ' + row['url'])
                files.add(name)
        print('Checked archived response bodies', len(files))


def kissing():
    text = (ROOT / 'kissing.html').read_text(encoding='utf-8')
    rows = []
    for tr in re.findall(r'<tr>(.*?)</tr>', text, re.S):
        td = re.findall(r'<td(?: colspan="2")?>(.*?)</td>', tr, re.S)
        if td:
            if len(td) == 4 and 'colspan="2"' in tr:
                td.insert(2, td[1])
            if len(td) != 5:
                raise ValueError('kissing table format changed')
            rows.append(tuple(map(int, td[:3])))
    if [r[0] for r in rows] != list(range(1,49)):
        raise ValueError('missing kissing table dimensions')
    with (ROOT / 'kissingbounds.txt').open(encoding='ascii',newline='') as f:
        if [tuple(map(int,r)) for r in csv.reader(f)] != rows:
            raise ValueError('MIT base table differs from Cohn page')
    with (ROOT / 'krav.csv').open(encoding='utf-8',newline='') as f:
        upper = {int(r['dimension']): int(r['upper']) for r in csv.DictReader(f)}
    for d,lo,hi in rows:
        if d >= 9 and d != 24 and upper[d] != hi:
            raise ValueError('Cohn and Kravatskiy disagree in dimension ' + str(d))
    table('kissing.csv', 'd,lower,upper', rows[4:])
    print('Kissing rows', len(rows[4:]), 'including 39 cross-checks with Kravatskiy')


def screen():
    cohn = {d: {} for d in DIMS}
    with (ROOT.parent / 'plain.txt').open(encoding='utf-8') as f:
        for line in f:
            d,n,t,*_ = line.strip().split(',')
            d,n = int(d),int(n)
            if d in cohn:
                cohn[d][n] = Fraction(t)
    if any(cohn[d] for d in range(33, 49)):
        raise ValueError('new high-dimensional table rows')
    datasets = {}
    with gzip.open(ROOT/'vahteristo-combined.json.gz', 'rt', encoding='utf-8') as f:
        rows = [(r['D'],r['N'],r['cos']) for r in json.load(f, parse_float=str) if r['D'] in DIMS]
        datasets['Vahteristo'] = rows
    for name, file, dim, size, score in (
        ('Canli', 'canli.tsv', 'd', 'n', 'uploaded_max_cos'),
        ('Kremer', 'kremer-20261209.tsv', 'dim', 'count', 'certified_upper'),
    ):
        with (ROOT / file).open(encoding='utf-8', newline='') as f:
            datasets[name] = [(int(r[dim]),int(r[size]),r[score]) for r in csv.DictReader(f, delimiter='\t') if int(r[dim]) in DIMS]
    best = {}
    print('Archive rows coverage gap>=tick 0<gap<tick gap<=0')
    for name, rows in datasets.items():
        look = {(d,n):t for d,n,t in rows}
        if len(rows) != len(look) or any(d>12 or not 2*d<n<=1024 for d,n,t in rows):
            raise ValueError('unexpected archive coverage')
        bins = Counter()
        for d in range(5, 13):
            bound = incumbent = None
            for n in range(1024, 2*d, -1):
                if n in cohn[d]:
                    bound = cohn[d][n] if bound is None else min(bound,cohn[d][n])
                if (d,n) in look:
                    t = look[d,n]
                    val = (Fraction(t),name,n,t)
                    incumbent = val if incumbent is None else min(val, incumbent)
                if incumbent is None:
                    continue
                gap = bound - incumbent[0]
                if gap >= Fraction(1,10**12):
                    bins['tick'] += 1
                    print('Review', d,n,incumbent[1:])
                elif gap > 0:
                    bins['small'] += 1
                else:
                    bins['none'] += 1
                best[d,n] = min(best.get((d,n),incumbent),incumbent)
        print(name, len(rows),sum(bins.values()),bins['tick'],bins['small'],bins['none'])
    if set(best) != {(d,n) for d in range(5,13) for n in range(2*d+1,1025)}:
        raise ValueError('missing rows')
    table('history.csv', 'd,n,source,m,cosine', [(d,n,*best[d,n][1:]) for d,n in sorted(best)])
    print('Historical rows in d=5..12',sum(map(len,datasets.values())),'distinct targets',len(best))
    print('Historical rows and Cohn table rows in d=33..48',0)


if __name__ == '__main__':
    verify_sources()
    kissing()
    screen()
