"""Try to carry the largest gain below the original inherited interval."""
from dense import solve
from refine import unit,value,np,Path,table
import csv
from fractions import Fraction

def main():
    bench={int(r['N']):float(r['token']) for r in csv.DictReader(open('prior_art/benchmarks.csv')) if r['d']=='32'}
    dest=Path('search/from179')
    dest.mkdir(exist_ok=True)
    x=unit(np.loadtxt('search/out/32-178.csv',delimiter=','))
    for m in range(177,160,-1):
        a=x@x.T
        np.fill_diagonal(a,0)
        e=np.maximum(1+(a-a.max())/1e-6,0).sum(axis=1)
        idx=int(e.argmax())
        print('delete',m+1,idx+1,flush=True)
        x=np.delete(x,idx,axis=0)
        h=max(1e-4, value(x)-bench[m]+1e-6)
        for j in range(12):
            u,f,it=solve(x,value(x)-h,h)
            gain=value(x)-value(u)
            print(m,j,'%.7g'%h,'%.10g'%(bench[m]-value(u)),it,flush=True)
            if gain>0:
                x=u
            if value(x)>bench[m] and j>=2:
                break
            h*=1.6 if gain>h*.95 else .24
        if value(x)>bench[m]-1.01e-12:
            break
        name=f'32-{m}.csv'
        alt=Path('search/out')/name
        if alt.exists() and value(np.loadtxt(alt,delimiter=','))<value(x):
            break
        np.savetxt(dest/name,x,delimiter=',',fmt='%.18g')
if __name__=='__main__':
    main()
