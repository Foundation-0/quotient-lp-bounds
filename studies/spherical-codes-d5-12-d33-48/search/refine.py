"""One CPU. Read cases from the pinned seed inventory or a list of d-n keys."""
import ctypes
import os
import sys
import time
from pathlib import Path

os.environ.update(CUDA_VISIBLE_DEVICES='', OPENBLAS_NUM_THREADS='1', OMP_NUM_THREADS='1',
                  MKL_NUM_THREADS='1')
import numpy as np
from scipy.optimize import fmin_l_bfgs_b

lib=ctypes.CDLL(str(Path(__file__).with_name('contact.so').resolve()))
ptr=np.ctypeslib.ndpointer(dtype=np.float64, flags='C_CONTIGUOUS')
real=ctypes.c_double
lib.prepare.argtypes=[ctypes.c_int,ctypes.c_int,ptr,real,real,real]
lib.objective.argtypes=[ctypes.c_int,ctypes.c_int,ptr,ptr,ptr,real,real]
lib.objective.restype=real
table={f'{d}-{n}':float(t) for d,n,t,*_ in [s.split(',') for s in Path('prior_art/plain.txt').read_text().splitlines()]
       if int(d) in range(5,13)}
seeds=Path('prior_art/seeds')

def unit(x):
    return x/np.linalg.norm(x,axis=1)[:,None]

def value(x):
    a=unit(x)
    s=a@a.T
    np.fill_diagonal(s,-1.)
    return s.max()

def improve(x,t,h,steps):
    n,d=x.shape
    edges=lib.prepare(n,d,x,t,h,max(2.e-7,5.e4*h))
    if edges<0:
        raise MemoryError()
    def fun(v):
        g=np.empty_like(v)
        f=lib.objective(n,d,x,v,g,t,h)
        return f,g
    z,f,info=fmin_l_bfgs_b(fun,np.zeros(x.size),m=8,pgtol=2e-8,factr=50,maxiter=steps,
                           maxfun=2*steps+50)
    return unit(x+h*z.reshape(x.shape)),f,info['nit'],edges

def refine(key,steps,delta,stages):
    path=Path(f'search/out/{key}.csv')
    x=unit(np.loadtxt(seeds/f'{key}.csv',delimiter=','))
    t=table[key]
    best=t-value(np.loadtxt(path,delimiter=',')) if path.exists() else 0.
    start=time.monotonic()
    for k in range(stages):
        u,f,it,m=improve(x,t-delta,delta,steps)
        gain=t-value(u)
        print(key,k,'%.5g'%delta,'%.9g'%gain,'%.5g'%f,it,m,'%.3f'%(time.monotonic()-start),flush=True)
        if gain>max(1.001e-12,best):
            best=gain
            tmp=path.with_suffix('.tmp')
            np.savetxt(tmp,u,delimiter=',',fmt='%.18g')
            tmp.replace(path)
        if gain<delta*.985:
            break
        x=u
        delta*=8

def batch():
    steps,delta,stages=int(sys.argv[1]),float(sys.argv[2]),int(sys.argv[3])
    if sys.argv[4]!='all':
        for key in Path(sys.argv[4]).read_text().split():
            refine(key,steps,delta,stages)
        return
    seen=set()
    while True:
        files=[line.split('\t')[3] for line in (seeds/'sources.tsv').read_text().splitlines()]
        files=files[int(sys.argv[5])::int(sys.argv[6])]
        for name in files:
            if name not in seen and (seeds/name).exists():
                refine(name[:-4],steps,delta,stages)
                seen.add(name)
        if not Path('search/wait_for_sources').exists() and len(seen)==len(files):
            break
        time.sleep(.3)
if __name__=='__main__':
    batch()
