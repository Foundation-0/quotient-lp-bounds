"""Continue the largest deletion gain with a fully normalized all-pairs loss."""
from refine import unit,value,np,Path,table,sys,fmin_l_bfgs_b

def solve(x,target,step):
    def loss(z):
        y=x+step*z.reshape(x.shape)
        r=np.linalg.norm(y,axis=1,keepdims=True)
        v=y/r
        h=np.maximum(v@v.T-target,0.)/step
        np.fill_diagonal(h,0.)
        g=h@v
        g-=v*(v*g).sum(axis=1,keepdims=True)
        return .25*np.sum(h*h),(g/r).ravel()
    a,f,meta=fmin_l_bfgs_b(loss,np.zeros(x.size),factr=30,pgtol=1e-9,maxiter=2300,m=10)
    return unit(x+step*a.reshape(x.shape)),f,meta['nit']

def polish(key,origin,h):
    path=Path(f'search/out/{key}.csv')
    t=table[origin]
    x=unit(np.loadtxt(path,delimiter=','))
    for i in range(14):
        old=value(x)
        y,f,it=solve(x,old-h,h)
        diff=old-value(y)
        print(key,i,'%.8g'%h,'%.12g'%(t-value(y)),'%.5g'%f,it,flush=True)
        if diff>1e-15:
            x=y
            np.savetxt(path,x,delimiter=',',fmt='%.18g')
        h=h*1.8 if diff>h*.95 else h*.28
        if h<2e-10:
            break

if __name__=='__main__':
    polish('32-178','32-179',.00025)
