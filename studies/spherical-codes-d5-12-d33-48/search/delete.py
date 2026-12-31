"""Continue a successful 11-dimensional packing through smaller sizes."""
from refine import unit, value, improve, np, Path, table, sys
def descend(start,stop):
    x=unit(np.loadtxt(f'search/out/11-{start}.csv',delimiter=','))
    for n in range(start,stop-1,-1):
        path=Path(f'search/out/11-{n}.csv')
        if n<start:
            a=x@x.T
            np.fill_diagonal(a,-1)
            k=int(np.maximum(0,1+(a-a.max())/1.e-6).sum(axis=1).argmax())
            print('remove',n+1,k+1,flush=True)
            x=np.delete(x,k,axis=0)
        best=value(x)
        target=table.get(f'11-{n}',table['11-326'])
        if path.exists(): target=min(target,value(np.loadtxt(path,delimiter=',')))
        h=.00004
        for j in range(6):
            y,f,it,m=improve(x,best-h,h,2400)
            t=value(y)
            h*=1.4 if t<best-h*.9 else .22
            if t<best:
                x,best=y,t
            print(n,j,'%.12g'%(target-best),flush=True)
            if h<1e-8:break
        if best<target-1.001e-12:
            np.savetxt(path,x,delimiter=',',fmt='%.18g')
        else: break
if __name__=='__main__':
    descend(int(sys.argv[1]),int(sys.argv[2]))
