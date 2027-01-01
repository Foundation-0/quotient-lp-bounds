"""Continue the best sweeps at larger scales, then refine when deleting points."""
import csv
from refine import improve, unit, value, np, Path, table, sys

def advance(x,key,baseline,steps,initial):
    old=value(x)
    h=initial
    for k in range(9):
        u,f,it,m=improve(x,old-h,h,steps)
        score=value(u)
        print(key,k,'%.6g'%h,'%.9g'%(baseline-score),'%.5g'%f,it,m,flush=True)
        gain=old-score
        if gain>1e-15:
            x,old=u,score
        if gain>=.95*h:
            h*=6
        elif gain>=.15*h:
            h*=.55
        else:
            h/=10
            if k>2 or h<2e-12:
                break
    np.savetxt('search/out/'+key+'.csv',x,delimiter=',',fmt='%.18g')
    return x

def main():
    with open('prior_art/benchmarks.csv') as f:
        sizes={f"{r['d']}-{r['N']}":int(r['source_N']) for r in csv.DictReader(f)}
    for key in Path(sys.argv[1]).read_text().split():
        d,n=map(int,key.split('-'))
        x=unit(np.loadtxt('search/out/'+key+'.csv',delimiter=','))
        t=table[key]
        gap=t-value(x)
        if gap>1e-10 or sizes.get(f'{d}-{n-1}')==n:
            x=advance(x,key,t,3100,max(3*gap,2e-10))
        m=n-1
        while sizes.get(f'{d}-{m}')==n:
            a=x@x.T
            np.fill_diagonal(a,0.)
            weights=np.maximum(0,1+(a-a.max())/1.e-8).sum(axis=1)
            i=weights.argmax()
            print('delete',d,m+1,int(i)+1,flush=True)
            x=advance(np.delete(x,i,axis=0),f'{d}-{m}',t,2500,5e-9)
            m-=1
if __name__=='__main__':
    main()
