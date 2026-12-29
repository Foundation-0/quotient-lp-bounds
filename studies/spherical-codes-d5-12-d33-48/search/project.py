"""Project the 320-point lift and reoptimize after dropping one to fifteen coordinates."""
from extend import np,sys,unit,value,optimize
from geometry import cgs

def run(d,points):
    rng=np.random.default_rng(d)
    # Dropping tetrahedra leaves zero rows. Perturb the truncated rows before normalizing.
    y=np.array(points,dtype=float)
    y=unit(y[:,:d]+.025*rng.standard_normal((320,d)))
    t=.158-(d-33)*.0038
    best=1
    for i in range(9):
        y=optimize(y,t)
        s=value(y)
        if s<best:
            best=s
            np.savetxt(f'search/projected/{d}-320.csv',y,delimiter=',',fmt='%.18g')
        print(d,i,'%.10g'%s,flush=True)
        t=min(best-.00005, t-.003 if s<t+1e-5 else .55*t+.45*best)
if __name__=='__main__':
    points=list(cgs())[-1][1]
    for d in map(int,sys.argv[1:]):
        run(d,points)
