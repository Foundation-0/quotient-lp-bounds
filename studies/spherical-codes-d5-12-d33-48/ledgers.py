"""Export human-readable comparisons, LP bounds and universal energy coefficients."""
from fractions import Fraction as Q
from pathlib import Path
import csv, json, re, html
from math import ceil, comb
from build import tables, incumbent, T

def save(name,columns,rows):
    with open(name,'w') as f:
        w=csv.writer(f,lineterminator='\n')
        w.writerow(columns.split())
        w.writerows(rows)

def load(name):
    return json.loads(Path(name+'.json').read_text())

def data(name):
    with open(name+'.csv') as f:
        return list(csv.DictReader(f))

def lp():
    def index(name):
        return {(r['d'],Q(r['c'])):r for r in load('certificates/'+name)}
    classic=index('squares')
    extra=index('additional') | index('kissing')
    rows=[]
    for (d,c),r in sorted(classic.items()):
        s=extra.get((d,c),{})
        a,b=r['bound'],s.get('bound','')
        known=int(c==0 or (d,c) in [(6,Q(1,4)),(7,Q(1,3)),(8,Q(1,2))])
        rows.append([d,c,a,b,min(a,b or a),int('atoms' in s or c==Q(1,2)),known])
    save('certificates/bounds.csv','d c square exchange best bracket matched_control',rows)

def energy(d,n,c):
    # Maximize the elementary gap over a rational mesh in [0,c].
    b=Q(n-d,d*(n-1))
    def weight(s):
        return (b*(1-s)**2-(c-s)**2)/((1+c)*(1-c+2*s))
    s=max((c*i/128 for i in range(129)),key=weight)
    w=weight(s)
    return s,w,comb(n,2)*(w/4+(1-w)/(2-2*c))

def main():
    lp()
    pins=list(tables())
    entries=[]
    cases=[]
    for kind in ['packs','binary','splice']:
        for r in load('lifts/'+kind):
            d,n=r['d'],r['N']
            c=Q(d-2*r['distance'],d) if kind=='binary' else Q(1,5)
            size=min(1024,n)
            direct=min(t for pin in pins for t,m in pin[32] if m>=size)
            t,k,m=incumbent(pins,d,size)
            entries.append([kind,d,n,c,size,direct,k,m,t,int(ceil(c*T)<t)])
            cases.append((kind,d,n,c))
    save('lifts/comparisons.csv','kind d N cosine test_N direct32_ticks pole_d pole_N pole_ticks beats_poles',entries)
    for r in data('comparisons'):
        d,n=int(r['d']),int(r['N'])
        c=Q(r['maximum']) if r['kind'] in ('control','tetrahedra') else Q(int(r['new_ticks']),T)
        cases.append(('code',d,n,c))
    for r in data('prior_art/literature/kissing'):
        d=int(r['d'])
        cases.extend([('orthoplex',d,2*d,Q(0)),('kissing',d,int(r['lower']),Q(1,2))])
    save('certificates/energy.csv','kind d N c shift weight Riesz2_upper',
         [[kind,d,n,c,*energy(d,n,c)] for kind,d,n,c in cases])
    credits={(int(i),int(j)):' '.join(html.unescape(re.sub('<[^>]+>','',s.split('<br>')[0])).split())
        for i,j,s in re.findall(r'<a href="/code/(\d+)/(\d+)">.*?</a></td><td>(.*?)</td></tr>',
                                 Path('prior_art/index.html').read_text())}
    rows=[]
    for r in data('comparisons'):
        d,n=int(r['d']),int(r['N'])
        if r['kind']=='control': continue
        if d in range(5,13):
            k,m=d,321 if d==11 and 316<=n<=321 else 326 if d==11 and n==325 else n
        elif n==320: k,m=52,325
        else: k,m=32,n-2*(d-32)
        f=Path('prior_art')/('seeds' if k<=12 else '')/f'{k}-{m}.csv'
        rows.append([d,n,k,m,str(f),f'https://spherical-codes.org/coordinates/{k}/{m}',credits[k,m]])
    save('prior_art/credits.csv','d N seed_d seed_N path URL first_pin_credit',rows)

if __name__=='__main__':main()
