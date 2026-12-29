"""Grow a code by two points and a free coordinate, then optimize all points."""
from refine import np,sys,unit,value,fmin_l_bfgs_b

def optimize(x,t):
    def energy(vec):
        raw=vec.reshape(x.shape)
        r=np.linalg.norm(raw,axis=1,keepdims=True)
        v=raw/r
        W=np.maximum(v@v.T-t,0)
        np.fill_diagonal(W,0)
        g=W@v
        g-=v*(g*v).sum(axis=1,keepdims=True)
        return .25*(W*W).sum(),(g/r).ravel()
    u,f,info=fmin_l_bfgs_b(energy,x.ravel(),factr=50,pgtol=1e-10,m=8,maxiter=750)
    return unit(u.reshape(x.shape))

def run(start):
    x=unit(np.loadtxt(f'prior_art/32-{start}.csv',delimiter=','))
    rng=np.random.default_rng(start)
    t=value(x)
    for d in range(33,49):
        n=len(x)+2
        y=np.zeros((n,d))
        y[:-2,:-1]=x
        y[-2:,-1]=[1,-1]
        y[:-2,-1]=rng.uniform(-.95,.95,n-2)*t
        y[-2:,:-1]=rng.normal(size=(2,d-1))*.004
        y=unit(y)
        h=t*.045
        x0,t0=x,t
        for i in range(8):
            y=optimize(y,t-h)
            s=value(y)
            feasible=s<t-h*.9
            if s<t:
                x,t=y,s
            h*=1.1 if feasible else .38
            if t0-t>h*3 and i>=5:break
        print(d,n,'%.10f'%t0,'%.10f'%t,flush=True)
        if t==t0:
            x=np.pad(x0,((0,2),(0,1)))
            x[-2:,-1]=[1,-1]
        else:
            np.savetxt(f'search/high/{d}-{n}.csv',x,delimiter=',',fmt='%.18g')
if __name__=='__main__': run(int(sys.argv[1]))
