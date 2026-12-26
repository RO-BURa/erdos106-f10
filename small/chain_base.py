# Exact proof that nine intervals in [0,3] with load <= 3, four of them pairwise disjoint, have total <= 17/2.
# Sweep over the left ends. State: which intervals have started, which of them have ended. Every leaf gets nonnegative rational multipliers.
# Variables: d0..d3,x0..x3 for the chain, d4..d8,x4..x8 for the others (sorted by left ends).
import numpy as np,json,gzip,sys,itertools,time
from fractions import Fraction as F
from scipy.optimize import linprog
n=9;TARGET=F(17,2)
d=lambda i:i;x=lambda i:9+i
BASE=[]
for i in range(n):BASE.append(({x(i):1,d(i):1},3));BASE.append(({x(i):-1},0))
for i in range(3):BASE.append(({x(i):1,d(i):1,x(i+1):-1},0))
for i in range(4,8):BASE.append(({x(i):1,x(i+1):-1},0))
for i in range(n):BASE.append(({d(j):1 for j in range(n) if j!=i},8))        # eight intervals: Theorem 2
BASE.append(({d(j):1 for j in range(4,9)},6))                                 # five intervals: Theorem 1
def mat(R):
    A=np.zeros((len(R),18));b=np.zeros(len(R))
    for i,(f,h) in enumerate(R):
        b[i]=h
        for a,v in f.items():A[i,a]=v
    return A,b
c=np.r_[-np.ones(9),np.zeros(9)];st=dict(lp=0,leaf=0,node=0)
def bound(R):
    A,b=mat(R);st['lp']+=1;z=linprog(c,A_ub=A,b_ub=b,bounds=(None,None),method='highs-ds')
    if z.status==2:return None,None
    return (-z.fun if z.status==0 else 99.),(-z.ineqlin.marginals if z.status==0 else None)
def exact(R,y):
    for D in(60,2000,10**6):
        Y=[F(float(v)).limit_denominator(D) if v>1e-9 else F(0) for v in y];t=[F(0)]*18;v=F(0)
        for k,(f,h) in zip(Y,R):
            if k:
                v+=k*h
                for a,q in f.items():t[a]+=k*q
        if t==[1]*9+[0]*9 and v<=TARGET:return {i:str(k) for i,k in enumerate(Y) if k}
    return None
LEAF=[]
def go(q,o,act,R,path):
    """q chain intervals and o others have started; act: started and not known to have ended"""
    st['node']+=1;v,y=bound(R)
    if v is None:raise Exception('infeasible node needs a Farkas certificate')
    if v<=8.5+1e-9:
        e=exact(R,y)
        if e is None:raise Exception('no exact certificate %r %r'%(v,path))
        st['leaf']+=1;LEAF.append([path,e]);return
    if q==4 and o==5:raise Exception('OPEN %r %r'%(v,path))
    for new in ([q] if q<4 else [])+([4+o] if o<5 else []):
        old=[a for a in act]
        for k in range(len(old)+1):
            for end in itertools.combinations(old,k):
                rest=[a for a in old if a not in end]
                if new<4 and any(a<4 for a in rest):continue
                R2=R+[({x(a):1,d(a):1,x(new):-1},0) for a in end]
                # the next left end is not before the last one
                if path:R2.append(({x(path[-1][0]):1,x(new):-1},0))
                R2.append(({d(a):1 for a in rest+[new]},3))
                go(q+(new<4),o+(new>3),rest+[new],R2,path+[[new,list(end)]])
if __name__=='__main__':
    t0=time.time();go(0,0,[],BASE,[]);print(st,'%.0fs'%(time.time()-t0));gzip.open('chain.json.gz','wt').write(json.dumps(LEAF,separators=(',',':')))
