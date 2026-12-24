# relaxation + area (sum d^2 <= 1, by cutting planes) + line argument excluded sizes; optional fixed tilt of the single tilted square with neighbour rows
import numpy as np,sys,time,t as B
from t import *
from collections import defaultdict
def relax2(n,m,lab,cuts,hook=None):
    N=4*n;r=[];c=[];v=[];b=[]
    def row(t,rhs):
        k=len(b);b.append(rhs)
        for j,a in t:r.append(k);c.append(j);v.append(a)
    for i in range(n):
        row([(n+i,-1),(i,1)],0);row([(n+i,1),(i,-R2 if i<m else -1)],0)
        for q in(2,3):row([(q*n+i,1),(n+i,1)],1)
    for (i,j),(ax,sg) in lab.items():
        if sg<0:i,j=j,i
        q=(2+ax)*n;row([(q+i,1),(i,1),(j,1),(q+j,-1),(n+j,-1)],0)
        for a,o in((i,j),(j,i)):
            if a<m:
                for u in(1.1,1.2,1.3,R2):
                    f=(u-1)**2/(2*u);d=.5-.5/u**2;row([(a,1+f-d*u),(n+a,d),(o,1)],1)
    for s0 in cuts:row([(i,2*s0[i]) for i in range(n)],1+float(s0@s0))
    cst=np.zeros(N);cst[:n]=-1
    z=linprog(cst,A_ub=csr_matrix((v,(r,c)),shape=(len(b),N)),b_ub=b,bounds=(0,1),method='highs')
    return (-z.fun,z.x.reshape(4,n)) if z.status==0 else (0,None)
def solve(n,m,lab):
    k=int((n-1)**.5);cuts=[np.full(n,1/k)]
    for _ in range(12):
        f,X=relax2(n,m,lab,cuts)
        if X is None or f<=k+1e-7:return f,X
        a=float(X[0]@X[0])
        if a<=1+1e-6:return f,X
        cuts.append(X[0]/a**.5 if a>1 else X[0]);cuts.append(X[0].copy())
    return f,X
def run(n,m,T,seed):
    g=np.random.default_rng(seed);t0=time.time();k=int((n-1)**.5);best=(0,None);st=0;ov=0;cnt=0;hist=defaultdict(float)
    while time.time()-t0<T:
        st+=1;cur=0;X=None;stall=0;s=np.full(n,1/k)*g.uniform(.5,1.3,n);s[:m]*=g.uniform(1,1.6,m);w=s.copy();w[:m]*=g.uniform(1,R2,m)
        P=np.vstack([s,w,g.uniform(0,1,(2,n))*(1-w)])
        while stall<60 and time.time()-t0<T:
            f,Y=solve(n,m,lab_relax(P));cnt+=1
            stall=0 if f>cur+1e-6 else stall+1
            if Y is not None and f>=cur-1e-9:cur,X=f,Y
            if X is None:break
            P=X+g.normal(0,g.choice([.01,.03,.08,.2]),X.shape)*(g.random(n)<.5);P[1]=np.maximum(P[0],P[1])
        ov+=cur>k+1e-5
        if cur>best[0]:best=(cur,X)
    return n,m,best,st,ov,cnt
if __name__=='__main__':
    from multiprocessing import Pool
    J=[(5,1),(5,5),(10,0),(10,1),(10,2),(10,10)]
    with Pool(2) as p:
        for n,m,b,st,ov,cnt in p.starmap(run,[(n,m,150,3) for n,m in J],chunksize=1):
            print('n',n,'tilted',m,'best %.4f'%b[0],'starts',st,'over',ov,'steps',cnt,flush=True)
            if ov:print('   s',b[1][0].round(3),'\n   u',(b[1][1]/np.maximum(b[1][0],1e-9)).round(2),'area %.3f'%(b[1][0]**2).sum())
