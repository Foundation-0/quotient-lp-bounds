"""Offline search. Run with CPU BLAS and sdpa-python, see report."""
import os
os.environ['CUDA_VISIBLE_DEVICES'] = ''
import itertools as it
import math
import json
import sys
from pathlib import Path
from fractions import Fraction as R
from functools import lru_cache
if __name__!="__main__" or sys.argv[1:2]!=["replay"]:
    import numpy as np
    from scipy import sparse
    import sdpap

# The search uses products T_i T_j = (T_{i+j}+T_{|i-j|})/2.
def add(*args):
    z={}
    for c,p in args:
        for a,m in p.items():
            z[a]=z.get(a,0)+c*m
    return {a:m for a,m in z.items() if m}

def mul(x,y,avg=False):
    z={}
    for a,m in x.items():
        for b,n in y.items():
            c=m*n/(2**len(a))
            for j in it.product(*[(u+v,abs(u-v)) for u,v in zip(a,b)]):
                key=tuple(sorted(j)) if avg else j
                z[key]=z.get(key,0)+c
    return z

def gegen(n,D,x,q,y):
    p=[q,x]
    for k in range(2,D+1):
        p.append(add(((2*k+n-4)/(k+n-3),mul(x,p[-1])), (-(k-1)/(k+n-3),mul(y,p[-2]))))
    return p

def bases(D,mode):
    for i in range(D+1):
        for j in range(i,D+1-i):
            for k in range(j,D+1-i-j):
                a,b,c,d,e,f=(i,j,k),(j,k,i),(k,i,j),(j,i,k),(i,k,j),(k,j,i)
                if mode==0:
                    yield dict.fromkeys((a,b,c,d,e,f),1)
                elif i<j<k:
                    if mode==1: yield {a:1,b:1,c:1,d:-1,e:-1,f:-1}
                    else:
                        yield {a:1,d:-1,b:-1,f:1}
                        yield {a:1,d:-1,c:-1,e:1}
                elif mode==2 and i<k:
                    yield {(i,k,j):1,(k,i,j):-1}

@lru_cache(None)
def terms(D,mode):
    z=list(bases(D,mode))
    return [[mul(p,q,True) for q in z[:j+1]] for j,p in enumerate(z)]

def model(n,s,D,L,cut):
    m={}
    def put(name,sz,fun):
        m[name]=[[fun(i,j) for i in range(j+1)] for j in range(sz)]
    c={(0,):1}
    x={(1,):1}
    H=gegen(n,L,x,c,c)
    for k in range(1,L+1):
        put('a'+str(k),1,lambda i,j:(1,H[k],{}))
    w={(0,0,0):1}
    u,v,t=[{a:1} for a in [(1,0,0),(0,1,0),(0,0,1)]]
    def factor(a):
        return add((1,w),(-1,mul(a,a)))
    Q=gegen(n-1,D,add((1,t),(-1,mul(u,v))),w,mul(factor(u),factor(v)))
    put('B',2,lambda i,j: [(1,{},{}),(0,c,{}),(0,c,w)][i+j])
    fq=c
    for k in range(D+1):
        def harmonic(i,j):
            p=mul({(i,):1},{(j,):1})
            r=mul(Q[k],{(i,j,0):1},True)
            if k==0: return 1,add((1,p),(1,{(i,):1}),(1,{(j,):1})),r
            return 0,mul(fq,p),r
        put('F'+str(k),D-k+1,harmonic)
        fq=mul(fq,add((1,c),(-1,mul(x,x))))
    for l,h in enumerate([c,add((s,c),(s-1,x),(-1,mul(x,x)))]):
        put('P'+str(l),max(D,L//2)+1-l,lambda i,j:(0,mul(h,mul({(i,):1},{(j,):1})),{}))
    b=[add((s,w),(s-1,y),(-1,mul(y,y))) for y in (u,v,t)]
    g=add((1,w),(2,mul(mul(u,v),t)),*((-1,mul(y,y)) for y in (u,v,t)))
    hs=[w,add(*[(1,p) for p in b]),add(*[(1,mul(p,q)) for p,q in it.combinations(b,2)]),mul(mul(*b[:2]),b[2]),g]
    if cut==1:
        # h = near-zone localizer or extra products
        hs.extend([mul(g,hs[1]),mul(g,hs[2])])
    for l,h in enumerate(hs):
        depth=D-[0,1,2,3,2,3,4][l]
        for mode in range(3):
            prods=terms(depth,mode)
            if prods:
                put('G%d%d'%(l,mode),len(prods),lambda i,j:(0,{},mul(prods[j][i],h,True) if l else prods[j][i]))
    if cut==2:
        for name in ('G00','G40','P0'):
            z=m[name]
            coord=1 if name=='P0' else 2
            vals=[sum(v*math.prod([1,.5,-.5,-1,-.5,.5][i%6] for i in a) for a,v in row[0][coord].items()) for row in z]
            if name=='G40':
                vals=[v/vals[0] for v in vals]
            def shifted(i,j):
                i+=1; j+=1
                pol=add((1,z[j][i][coord]),(-vals[i],z[j][0][coord]),(-vals[j],z[i][0][coord]),(vals[i]*vals[j],z[0][0][coord]))
                return (0,pol,{}) if coord==1 else (0,{},pol)
            put(name,len(z)-1,shifted)
    return m

def solve(n,s,D,L,cut=0,reg=2e-6):
    print('search',n,s,D,L,cut,flush=True)
    reg=float(os.environ.get('PENALTY',reg))
    modeldata=model(n,float(s),D,L,cut)
    rows={(0,):0}
    I,J,V,c=[],[],[],[]
    sizes=[]
    for name,z in modeldata.items():
        size=len(z)
        if name[0]!='a': sizes.append(size)
        for j in range(size):
            for i in range(size):
                obj,p,q=z[max(i,j)][min(i,j)]
                for g in (p,q):
                    for a,v in g.items():
                        if abs(v)>1e-17:
                            I.append(rows.setdefault(a,len(rows)))
                            J.append(len(c))
                            V.append(v)
                c.append(obj+reg*(i==j))
    A=sparse.csc_matrix((V,(I,J)),shape=(len(rows),len(c)))
    b=np.zeros(len(rows)); b[0]=-1
    print('matrix',A.shape,A.nnz,max(sizes),flush=True)
    if cut==2:
        b[0]-=float(s)*0.0002
        b[rows[(1,)]]=0.0002
        b[rows[(0,0,0)]]=-float(s)*0.00006
        b[rows[(0,0,1)]]=0.00006
    K=sdpap.SymCone(l=L,s=tuple(sizes))
    J=sdpap.SymCone(f=len(b))
    opt=dict(epsilonStar=1e-9,epsilonDash=1e-9,lambdaStar=float(os.environ.get('INITIAL','20')),omegaStar=1000.,numThreads=1,maxIteration=100,**{'print':'no'})
    x,y,info,ts,sd=sdpap.solve(A,b,np.array(c),K,J,opt)
    x=np.array(x.todense() if sparse.issparse(x) else x).ravel()
    coeffs={}
    index=0
    for name,z in modeldata.items():
        size=len(z)
        q=x[index:index+size*size].reshape(size,size)
        index+=size*size
        coeffs[name]=(q+q.T)/2
    print('result',1+np.dot(c,x),np.sum(abs(A@x-b)),min(np.linalg.eigvalsh(a)[0] for a in coeffs.values()),max(abs(x)),info,flush=True)
    return coeffs


import verify_spherical_codes as v

def split(p,s):
    # p(x) = p(s) + (s-x) q(x)
    p=p.copy()
    q={}
    for i in range(max((k[0] for k in p),default=0),0,-1):
        if not (w:=p.get((i,),0)): continue
        step={(i-1,): -w*(1 if i==1 else 2)}
        q=v.add((1,q),(1,step))
        p=v.add((1,p),(-1,v.mul(step,v.add((s,v.C),(-1,v.X)))))
    return p.get((0,),0),q

def patch(p,s,contact):
    if contact:
        # Telescoping product, using invariance after averaging.
        out={}
        for (i,j,k),w in p.items():
            (a,f),(b,g),(c,h)=[split({(r,):R(1)},s) for r in (i,j,k)]
            for t,d,l,m in [(f,w,j,k),(g,w*a,k,0),(h,w*a*b,0,0)]:
                for (r,),x in t.items():
                    key=(r,l,m)
                    out[key]=out.get(key,0)+x*d
        p=out
    err=sum(abs(z) for k,z in p.items() if k!=v.ZERO)
    base=p.get(v.ZERO,0)-err
    if contact and base<0: raise ArithmeticError(('slope',float(base)))
    weights=[(*k,w) for k,w in sorted(p.items()) if k!=v.ZERO and w]
    if contact and base: weights.append((*v.ZERO,base))
    return weights,base

def square(A,poly,c):
    if c<0: raise ArithmeticError('negative weight')
    for (i,),x in poly.items():
        for (j,),y in poly.items():
            A[i][j]+=c*x*y

def zeros(n):
    return [[R(0) for _ in range(n)] for _ in range(n)]

def pair_fix(P,s,q,contact):
    # Convert the elementary weighted squares to two Markov-Lukacs matrices.
    lo=v.add((1,v.C),(1,v.X))
    hi=v.add((s,v.C),(-1,v.X))
    def line(h,c,p):
        square(P[0],v.mul(h,p),c/(1+s))
        square(P[1],p,c/(1+s))
    def second(j):
        return {(i,):2 if i else 1 for i in range(j,-1,-2)}
    def term(k,eps,c):
        r=k//2
        if k%2:
            p=v.add((1,second(r)),(-eps,second(r-1)))
            if contact:
                if eps==1: square(P[1],p,c)
                else:
                    line(hi,c*(1-s),p)
                    square(P[0],v.mul(hi,p),c)
            elif eps==1: line(lo,c,p)
            else:
                line(hi,c,p)
                square(P[0],p,c*(1-s))
        elif eps==1:
            if contact: line(hi,2*c,{(r,):1})
            else: square(P[0],{(r,):1},2*c)
        else:
            p=second(r-1)
            if contact:
                square(P[1],p,2*c*(1-s))
                square(P[1],v.mul(hi,p),2*c/(1+s))
                square(P[0],v.mul(v.mul(lo,hi),p),2*c/(1+s))
            else:
                square(P[1],p,2*c)
                line(lo,2*c*(1-s),p)
    if contact:
        norm,q=split(q,s)
    gap=q.get((0,),0)-sum(abs(x) for (k,),x in q.items() if k)
    for (k,),x in q.items():
        if k: term(k,1 if x>0 else -1,abs(x))
    if contact:
        line(hi,gap,v.C)
        return norm
    return gap

def compress(A):
    return [[str(x) for x in row[:j+1]] for j,row in enumerate(A)]

def scale(A,c):
    return [[z*c for z in row] for row in A]

def make(name,d,s,N,D,style,a,B,F,P,G,extra):
    value=1+sum(a)+B[0][0]+sum(map(sum,F[0]))
    o=dict(id=name,d=d,s=str(s),N=N,D=D,style=style,a=list(map(str,a)),B=compress(B),
           F=list(map(compress,F)),P=list(map(compress,P)),G={k:compress(A) for k,A in G.items()},
           patch=[[i,j,k,str(w)] for i,j,k,w in extra],U=str(value),floor=math.floor(value))
    print(name,'U',value,float(value),'floor',o['floor'],flush=True)
    v.verify(o)
    return o

def polish(n,s,D,L,raw,goal=None):
    # Gauss-Newton in square-root coordinates X=YY^t. Equality rows alone.
    modeldata=model(n,float(s),D,L,0)
    rows={(0,):0}
    mats=[]
    for name,z in modeldata.items():
        size=len(z)
        if goal is None and (name=='B' or name.startswith('a')): continue
        entries=[]
        for j in range(size):
            for i in range(size):
                obj,p,q=z[max(i,j)][min(i,j)]
                if goal is not None and obj: p=dict(p,goal=obj)
                entries.append([(rows.setdefault(k,len(rows)),v) for g in [p,q] for k,v in g.items()])
        mats.append((name,entries))
    nrows=len(rows)
    start=np.zeros(nrows)
    start[0]=1
    if goal is not None: start[rows["goal"]]=1-goal
    for name,z in modeldata.items():
        if goal is not None or (name!='B' and not name.startswith('a')): continue
        for j in range(len(z)):
            for i in range(len(z)):
                _,p,q=z[max(i,j)][min(i,j)]
                for g in [p,q]:
                    for k,v in g.items(): start[rows[k]]+=v*raw[name][i,j]
    A={}
    x={}
    for name,entries in mats:
        r=len(raw[name])
        a=np.zeros((nrows,r*r))
        for col,entry in enumerate(entries):
            for i,v in entry: a[i,col]=v
        eig,V=np.linalg.eigh(raw[name])
        x[name]=V*np.sqrt(np.maximum(eig,0))
        A[name]=a
    def residual(x):
        return start+sum(a@(x[k]@x[k].T).ravel() for k,a in A.items())
    for _ in range(15 if goal else 6):
        f=residual(x)
        print('GN',np.linalg.norm(f,1),flush=True)
        if np.linalg.norm(f,1)<(1e-8 if goal else 1e-11): break
        if goal and np.linalg.norm(f,1)>50: break
        M=np.zeros((nrows,nrows))
        J={}
        for k,a in A.items():
            r=len(x[k])
            J[k]=(a.reshape(-1,r)@x[k]).reshape(nrows,-1)*2
            M+=J[k]@J[k].T
        y=np.linalg.solve(M+np.eye(nrows)*1e-14,f)
        x={k:Y-(J[k].T@y).reshape(Y.shape) for k,Y in x.items()}
    out=dict(raw)
    for k,Y in x.items(): out[k]=Y@Y.T
    return out

def lift(raw,D,L,old):
    # Embed a lower-degree feasible point and perturb all new directions.
    out={}
    def put(k,n,indices=None):
        A=np.eye(n)*1e-10
        if k in raw:
            pos=list(range(len(raw[k]))) if indices is None else indices
            A[np.ix_(pos,pos)]+=raw[k]
        out[k]=A
    put("B",2)
    for k in range(1,L+1): put("a"+str(k),1)
    for k in range(D+1): put("F"+str(k),D+1-k)
    for k in range(2): put("P"+str(k),max(D,L//2)+1-k)
    for l,r in enumerate((0,1,2,3,2)):
        for m in range(3):
            z=list(bases(D-r,m))
            put('G%d%d'%(l,m),len(z),[i for i,p in enumerate(z) if sum(next(iter(p)))<=old-r])
    return out


def extend(raw,n,s,D,L,old,goal):
    # Full degree extension. The Jacobian is built from symmetric matrix
    # factors, and assembled one block at a time to limit peak memory.
    raw=lift(raw,D,L,old)
    keys=[(i,) for i in range(L+1)]
    keys.extend((i,j,k) for i in range(2*D+1) for j in range(i,2*D-i+1)
                for k in range(j,2*D-i-j+1))
    rows={q:i for i,q in enumerate(keys)}
    m=len(rows)+1
    b=np.zeros(m)
    b[0]=1
    b[-1]=1-goal
    data=model(n,float(s),D,L,0)
    terms.cache_clear()
    A={}
    x={}
    while data:
        name,z=data.popitem()
        r=len(z)
        a=np.zeros((m,r,r))
        for i,row in enumerate(z):
            for j,(obj,p,q) in enumerate(row):
                a[-1,i,j]=obj
                for g in (p,q):
                    for t,w in g.items(): a[rows[t],i,j]=w
                if j<i: a[:,j,i]=a[:,i,j]
        eig,V=np.linalg.eigh(raw[name])
        x[name]=V*np.sqrt(np.maximum(eig,0))
        A[name]=a.reshape(m,-1)
    for itn in range(15):
        f=b+sum(a@(x[k]@x[k].T).ravel() for k,a in A.items())
        print('degree',D,'iteration',itn,'one-norm',np.linalg.norm(f,1),flush=True)
        if np.linalg.norm(f,1)<1e-8 or np.linalg.norm(f,1)>100: break
        M=np.zeros((m,m))
        J={}
        for k,a in A.items():
            r=len(x[k])
            J[k]=(a.reshape(-1,r)@x[k]).reshape(m,-1)
            M+=J[k]@J[k].T
        y=np.linalg.solve(M+np.eye(m)*1e-14,f)
        x={k:Y-0.5*(J[k].T@y).reshape(Y.shape) for k,Y in x.items()}
        del J
    return {k:Y@Y.T for k,Y in x.items()}


def grid(name,d,s,N,D,L,style,raw):
    s=R(s)
    if D<=10 and style=='bv' and (raw['B'][1,1]<1e-4 or D>=9):
        raw=polish(d,s,D,L,raw)
    return {k:[[round(float(row[j])*10**15) for j in range(i+1)] for i,row in enumerate(raw[k])] for k in raw}

def exact(name,d,s,N,D,L,style,raw):
    s=R(s)
    contact=style=='contact'
    def convert(mat):
        n=len(mat)
        A=zeros(n)
        den=10**15
        for i in range(n):
            for j in range(i+1):
                A[i][j]=A[j][i]=R(mat[i][j],den)
        bump=1
        while True:
            try:
                v.ldl(A)
                return A
            except v.Invalid:
                for i in range(n): A[i][i]+=R(bump,den)
                bump*=10
                if bump>10**10: raise
    a=[max(R(0),R(raw['a'+str(k)][0][0],10**15)) for k in range(1,L+1)]
    B=convert(raw['B'])
    F=[convert(raw['F'+str(k)]) for k in range(D+1)]
    P=[convert(raw['P0']),convert(raw['P1'])]
    G={k:convert(raw[k]) for k in raw if k.startswith('G')}
    if contact:
        # Undo the constrained basis in the pair block.
        z=[v.add((1,{(r,):1}),(-v.at({(r,):1},s),v.C)) for r in range(1,len(P[0])+1)]
        M=zeros(len(z)+1)
        for i,row in enumerate(P[0]):
            for j,x in enumerate(row):
                for (k,),b in z[i].items():
                    for (l,),c in z[j].items():
                        M[k][l]+=b*x*c
        P[0]=M
    f2,f3,_=v.assemble(d,D,a,B,F)
    diff=v.add((-1,f3),(-1,v.triangle_sos(s,D,style,G)))
    extra,delta=patch(diff,s,contact)
    if contact: delta=v.at(diff,s)
    B[1][1]+=delta
    if B[1][1]<=0: raise ArithmeticError('B22')
    B[0][0]=B[0][1]**2/B[1][1]
    residual=v.add((1-delta,v.C),(-1,f2),(-1,v.interval_sos(s,P)))
    norm=pair_fix(P,s,residual,contact)
    if norm<=0: raise ArithmeticError('pair')
    q=1/norm
    U=1+q*(B[0][0]+sum(a)+sum(map(sum,F[0])))
    # Exact upward rounding only in the unused B11 coordinate.
    B[0][0]+=(R(math.ceil(U*10000),10000)-U)*norm
    return make(name,d,s,N,D,style,[x*q for x in a],scale(B,q),[scale(M,q) for M in F],
                [scale(M,q) for M in P],{k:scale(M,q) for k,M in G.items()},
                [(i,j,k,w*q) for i,j,k,w in extra])

def control(name):
    d,s,p=(3,R(223607,500000),[R(223607,500000)]) if name=='ico' else (8,R(1,2),[0,R(1,2)])
    z=v.C
    for root in p:
        z=v.mul(z,v.add((root,v.C),(1,v.X)))
    m=len(p)+1
    P=[zeros(m+1),zeros(m)]
    square(P[1],z,R(1))
    f=v.add((-1,v.interval_sos(s,P)))
    a=[R(0)]*(2*m+1)
    h=v.gegen(d,2*m,v.C,v.X,v.C)
    for k in reversed(range(len(a))):
        a[k]=R(f.get((k,),0),h[k][k,])
        f=v.add((1,f),(-a[k],h[k]))
    return make(name,d,s,0,0,'lp',[x/a[0] for x in a[1:]],zeros(2),[zeros(1)],
                [scale(M,1/a[0]) for M in P],{},[])

def write(o,folder='certificates'):
    path=Path(folder)
    path.mkdir(exist_ok=True)
    (path/(o['id']+'.json')).write_text(json.dumps(o,separators=(',',':'))+'\n')

def lp_proof(d,s,size):
    # Hold the mass fixed and maximize the worst finite slack.
    from scipy.optimize import linprog
    m=4000
    t=np.linspace(-1,float(s),m+1)
    z=[t*0+1,t]
    for k in range(2,121):
        z.append(((2*k+d-4)*t*z[-1]-(k-1)*z[-2])/(k+d-3))
    A=np.c_[-np.array(z[1:]),np.ones(len(z)-1)]
    lp=linprog(np.r_[np.zeros(m+1),-1],A,np.ones(len(A)),np.ones((1,m+2))*np.r_[np.ones(m+1),0],[size-1],method='highs')
    if not lp.success or lp.x[-1]<=0: raise ValueError('no LP obstruction',d,s,size)
    weights={str(-1+(1+s)*R(i,m)):round(f*10**10) for i,f in enumerate(lp.x[:-1]) if f>1e-10}
    weights[max(weights,key=weights.get)]+=(size-1)*10**10-sum(weights.values())
    return [size,[[k,str(R(w,10**10))] for k,w in weights.items()]]


def search(name,row):
    d,s,N,D,L,style,_,_=row
    s=R(s)
    init,penalty=85,0.000018
    if name=='cell24': init,penalty=20,0.000002
    if name=='b4': init,penalty=100,0.000002
    if name in ('t15','t17','b5','b62'): init,penalty=140,0.000002
    if name=='t16': init,penalty=20,0.000002
    if name=='t28': init,penalty=35,0.00035
    os.environ.update(INITIAL=str(init),PENALTY=str(penalty))
    arg=R(757,1000) if name=='t28' else s
    raw=solve(d,arg,D,L,2 if style=='contact' else 0)
    if name=='t28':
        raw=polish(d,arg,D,L,raw,27.97)
        if s!=arg: raw=polish(d,s,D,L,raw,27.996)
    return grid(name,d,s,N,D,L,style,raw)


def main():
    if len(sys.argv)<3 or sys.argv[1] not in ('replay','solve','lp'):
        sys.exit("usage: generate_spherical_codes.py replay|solve|lp OUTPUT [IDs...]")
    mode,out,*names=sys.argv[1:]
    rows=v.catalog()
    if mode=='lp':
        baselines=v.load((v.ROOT/'lp_obstructions.json').read_bytes())
        at_s=dict(s13='269/1000',s16='71/200',s19='2/5',s21='11/25')
        lp={}
        for key,(size,_) in baselines.items():
            d,s,*rest=rows[key]
            s=R(at_s.get(key,s))
            lp[key]=lp_proof(d,s,size)
            v.obstruction(lp[key],d,s,size-1)
        Path(out).write_text(json.dumps(lp,indent=1)+'\n')
        return
    for name in names or rows:
        row=rows[name]
        if not row[3]:
            o=control(name)
        else:
            if mode=='solve':
                raw=search(name,row)
            else:
                raw=json.loads((v.ROOT/'seeds'/(name+'.json')).read_bytes())
            o=exact(name,*row[:6],raw)
        write(o,out)

if __name__=='__main__':
    main()
