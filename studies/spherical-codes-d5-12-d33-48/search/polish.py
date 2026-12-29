"""Attempt larger feasible decreases by tightening a scaled contact loss."""
from refine import value,unit,table,np,Path,sys,improve
def polish(key):
    path=Path(f'search/out/{key}.csv')
    x=unit(np.loadtxt(path,delimiter=','))
    initial=table[key]
    t=value(x)
    h=max(2.e-10,4*(initial-t))
    for k in range(9):
        y,f,it,m=improve(x,t-h,h,4600)
        s=value(y)
        print(key,k,'%.9g'%(initial-s),it,flush=True)
        scale=4 if s<=t-.95*h else .25
        if s<t:
            t=s
            x=y
            np.savetxt(path,x,delimiter=',',fmt='%.18g')
        h*=scale
        if h<max(1.e-11,(initial-t)/2000):break
if __name__=='__main__':
    for key in sys.argv[1:]:
        polish(key)
