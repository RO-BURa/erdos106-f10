"""ten squares parallel to the axes, container = square of side 3 turned by t. every square contains exactly one point of (a,b)+Z^2, all different.
LP: rows and columns of the pattern are ordered; maximise the sum of sides."""
import numpy as np, itertools, sys
from scipy.optimize import linprog
def cont(t):            # container corners: O=(0,0), side directions u=(c,s), v=(-s,c);  0<=p.u<=3, 0<=p.v<=3
    return np.array([np.cos(t),np.sin(t)]),np.array([-np.sin(t),np.cos(t)])
def lp(S,t,box=1.0):
    u,v=cont(t);S=sorted(S);n=len(S);N=3*n+2;A=[];b=[]   # x_i,y_i lower-left, d_i ; a,b
    def add(c,r):
        z=np.zeros(N)
        for k,q in c:z[k]+=q
        A.append(z);b.append(r)
    pos={p:i for i,p in enumerate(S)}
    for (p,q),i in pos.items():
        X,Y,D=3*i,3*i+1,3*i+2;a,bb=3*n,3*n+1
        add([(X,1),(a,-1)],p);add([(a,1),(X,-1),(D,-1)],-p);add([(Y,1),(bb,-1)],q);add([(bb,1),(Y,-1),(D,-1)],-q)
        for w in(u,v):
            lo=min(0,w[0])+min(0,w[1]);hi=max(0,w[0])+max(0,w[1])
            add([(X,-w[0]),(Y,-w[1]),(D,-lo)],0);add([(X,w[0]),(Y,w[1]),(D,hi)],3)
        for r in range(1,5):
            if (p+r,q) in pos:j=pos[p+r,q];add([(X,1),(D,1),(3*j,-1)],0);break
        for r in range(1,5):
            if (p,q+r) in pos:j=pos[p,q+r];add([(Y,1),(D,1),(3*j+1,-1)],0);break
    c=np.zeros(N);c[2:3*n:3]=-1
    r=linprog(c,A_ub=np.array(A),b_ub=b,bounds=[(None,None),(None,None),(0,2)]*n+[(None,None)]*2)
    return (-r.fun,r.x) if r.status==0 else (None,None)
def patterns(t,m=60):   # all ten-point subsets of lattice points inside the container, over offsets on a grid
    u,v=cont(t);P=set()
    g=np.arange(-4,8);G=np.array([(p,q) for p in g for q in g])
    for a in (np.arange(m)+.5)/m:
        for b in (np.arange(m)+.5)/m:
            Q=G+[a,b];ok=(Q@u>=0)&(Q@u<=3)&(Q@v>=0)&(Q@v<=3);k=ok.sum()
            if k>=10:P.add(tuple(map(tuple,G[ok])))
    out=set()
    for p in P:
        for s in itertools.combinations(p,10):
            mx=min(x for x,_ in s);my=min(y for _,y in s);out.add(tuple(sorted((x-mx,y-my) for x,y in s)))
    return out
if __name__=="__main__":
    for t in(.02,.05,.1,.15,.2,.25,.3,.4,.5,.6,.7,.785):
        P=patterns(t);R=[(lp(s,t)[0],s) for s in P];R=[r for r in R if r[0]];R.sort(reverse=True)
        print(t,len(P),[round(r[0],4) for r in R[:5]],R[0][1] if R else '',flush=True)
