"""Recompute supplementary comparisons solely from pinned HTML and JSON."""
import hashlib
import json
from pathlib import Path
import re
from collections import Counter

base = Path(__file__).resolve().parent


def check(dir_path):
    for line in (dir_path / 'receipts.jsonl').read_text().splitlines():
        r = json.loads(line)
        raw = (dir_path / r['file']).read_bytes()
        if len(raw) != r['bytes'] or hashlib.sha256(raw).hexdigest() != r['sha256']:
            raise ValueError(r['file'])


def mint():
    data = {}
    for lo in (8,29,50):
        s = (base / f'mint_d{lo}.html').read_text()
        if 'Upper bound on <i>n</i>' not in s or 'Last update to the database: 2024-09-05' not in s:
            raise ValueError('MinT page')
        for n,d,u in re.findall(r'b=3&amp;s=(\d+)&amp;d=(\d+)&amp;p=sdn&amp;de=1">(\d+)</a>', s):
            if int(d)>int(n):
                if int(u)!=0:
                    raise ValueError((n,d,u))
                continue
            if (int(n),int(d)) in data:
                raise ValueError((n,d))
            data[int(n),int(d)] = int(u)
    if set(data) != {(n,d) for n in range(20,121) for d in range(8,min(n,70)+1)}:
        raise ValueError('MinT coverage')
    return data


def grassl():
    s = (base.parent / 'grassl/gf3.html').read_text()
    D = {(int(n),int(k)):int(u.split('-')[-1]) for n,k,u in re.findall(r'BKLC.php\?q=3&n=(\d+)&k=(\d+)">([0-9-]+)<',s)}
    if len(D) != 243*244//2:
        raise ValueError('Grassl coverage')
    return D


def sambale():
    s = (base / 'sambale_q3.html').read_text()
    D = {(int(n),int(k)):int(u) for n,k,u in re.findall(r'data-t="\\\(\[(\d+),(\d+)\]_3.*?Upper bound (\d+):',s)}
    if len(D) != 64*65//2:
        raise ValueError(('Sambale coverage',len(D)))
    return D


def dim(D,n,d):
    return max((k for k in range(1,n+1) if D[n,k] >= d), default=0)


def maruta(k):
    """Lower limits on the shortest length from Maruta's dimension 5 and 6 tables."""
    if k not in {5, 6}:
        raise ValueError(k)
    s = (base / f'maruta{k}.html').read_text(encoding='shift_jis')
    result = {}
    for row in re.findall(r'<TR>(.*?)</TR>',s,re.S):
        cells = re.findall(r'<TD>(.*?)</TD>',row,re.S)
        if len(cells) != 7:
            continue
        for group in (cells[:3],cells[4:]):
            d, _, L = [re.sub('<.*?>','',item).strip() for item in group]
            if d.isdecimal():
                result[int(d)] = int(L.split('-')[0])
    if len(result) != {5:78,6:110}[k]:
        raise ValueError('Maruta coverage')
    if k == 5:
        # The index explicitly says omitted d attain Griesmer.
        for d in range(1,100):
            result.setdefault(d,sum(-(-d // 3**i) for i in range(k)))
    return result


def comparisons():
    M = mint()
    G = grassl()
    S = sambale()
    L = {k:maruta(k) for k in (5,6)}
    for n,d in sorted(M):
        g = dim(G,n,d)
        m = M[n,d]
        s = dim(S,n,d) if n<=64 else None
        mar = min((k-1 for k in L if n < L[k][d]),default=None)
        candidates = [t for t in (g,m,s,mar) if t is not None]
        yield n,d,g,m,s,mar,min(candidates)


def table(rows):
    yield 'n,d,Grassl,MinT,Sambale,Maruta56,minimum'
    for row in rows:
        n,d,g,m,s,a,u = row
        if g != u or (s is not None and g != s):
            yield ','.join('' if v is None else str(v) for v in row)


def target_rows(rows):
    """Check the literal terms echoed in the OpenAlex queries, then join to the tables."""
    prior = {(n,d):(g,m,s,u) for n,d,g,m,s,a,u in rows}
    s = (base / 'mint31.html').read_text()
    if not re.search(r'Linear \[31,&#160;<span [^>]+>24</span>,&#160;5\].+?Upper bound on <i>n</i>',s):
        raise ValueError('Missing auxiliary MinT cell')
    prior[31,5] = dim(grassl(),31,5), 24, dim(sambale(),31,5), 24
    s = (base / 'mint57.html').read_text()
    if not re.search(r'Linear \[57,&#160;<span [^>]+>7</span>,&#160;35\].+?Upper bound on <i>n</i>',s):
        raise ValueError('Missing dimension seven MinT cell')
    seen = set()
    yield 'query_group,n,k,d,Grassl,MinT,Sambale'
    for group,expected in enumerate([23,23,21,7,2,13,13],start=1):
        r = json.loads((base / f'targets_{group}.json').read_text())
        terms = re.findall(r'"(\d+),(\d+),(\d+)"',r['meta']['x_query']['oql'])
        hits = ['https://doi.org/10.1016/s0166-218x(00)00346-2'] if group == 6 else []
        if len(terms) != expected or r['meta']['count'] != len(hits) or [t['doi'] for t in r['results']] != hits:
            raise ValueError(('OpenAlex scan',group))
        if hits and ('74','10','44') not in terms:
            raise ValueError('Missing published exclusion')
        for n,k,d in sorted(tuple(map(int,t)) for t in terms):
            g,m,s,u = prior[n,d]
            if k != u or k != g or k != m or (s is not None and k != s) or (n,d) in seen:
                raise ValueError(('prior bound or duplicate',n,k,d))
            seen.add((n,d))
            yield ','.join('' if v is None else str(v) for v in (group,n,k,d,g,m,s))


def paper_exclusions(rows):
    """Check the three exclusions explicitly identified in the published review."""
    s = (base / 'degree_mardi.html').read_text()
    review = s.split('>Review text</a></div>',1)[1].split('</p>',1)[0]
    triples = [tuple(map(int,t)) for t in re.findall(r'\[(\d+), (\d+), (\d+)\]', review)]
    if 'nonexistence proofs of ternary linear codes' not in review or triples != [(74,10,44),(82,6,53),(96,6,62)]:
        raise ValueError('Guritman, Hoogweg and Simonis metadata')
    result = []
    for n,d,g,m,s,a,u in rows:
        for x,y,z in triples:
            if d >= z and u >= y + max(0,n-x-(d-z)):
                result.append((n,u,d))
    if result != [(74,10,44)]:
        raise ValueError(('Prior paper implications',result))
    return result


if __name__ == '__main__':
    check(base)
    check(base.parent / 'grassl')
    rows = list(comparisons())
    G = grassl()
    S = sambale()
    print('Cells compared',len(rows))
    print('MinT minus Grassl on k', sorted(Counter(m-g for n,d,g,m,s,a,u in rows).items()))
    print('Sambale minus Grassl on d (n=1..64)', sorted(Counter(S[p]-G[p] for p in S).items()))
    print('Sambale minus Grassl on k (in scope, n<=64)',sorted(Counter(s-g for n,d,g,m,s,a,u in rows if s is not None).items()))
    print('Additional Maruta limits (n,d,k)', [(n,d,a) for n,d,g,m,s,a,u in rows if a is not None and a < min(g,m,g if s is None else s)])
    print('Combined minus Grassl on k', sorted(Counter(u-g for n,d,g,m,s,a,u in rows).items()))
    print('Additional previously published exclusions (n,k,d)',paper_exclusions(rows))
    expected = '\n'.join(table(rows)) + '\n'
    if (base / 'differences.csv').read_text() != expected:
        raise ValueError('differences.csv')
    targets = list(target_rows(rows))
    if (base / 'targets.csv').read_text() != '\n'.join(targets) + '\n':
        raise ValueError('targets.csv')
    print('Grouped target scans checked',len(targets)-1)
    print('All supplementary receipt hashes and both CSV files verified.')
