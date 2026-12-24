# largest total of n squares (any tilts) in a W x H rectangle, H=1
from t import *
def realR(n,th,lab,W,H):
    N=3*n;r=[];c=[];v=[];b=[]
    def row(t,rhs):
        k=len(b);b.append(rhs)
        for j,a in t:r.append(k);c.append(j);v.append(a)
    for i in range(n):
        e=ext(th[i],0)
        for q,S in((1,W),(2,H)):row([(q*n+i,1),(i,e)],S);row([(q*n+i,-1),(i,e)],0)
    for (i,j),ph in lab.items():
        C,S=np.cos(ph),np.sin(ph);row([(n+i,C),(2*n+i,S),(n+j,-C),(2*n+j,-S),(i,ext(th[i],ph)),(j,ext(th[j],ph))],0)
    cst=np.zeros(N);cst[:n]=-1
    z=linprog(cst,A_ub=csr_matrix((v,(r,c)),shape=(len(b),N)),b_ub=b,bounds=(0,None),method='highs')
    return (-z.fun,z.x.reshape(3,n)) if z.status==0 else (0,None)
def go(n,m,W,T,seed):
    g=np.random.default_rng(seed);t0=time.time();best=(0,None,None);st=0
    while time.time()-t0<T:
        st+=1;th=np.zeros(n);th[:m]=g.uniform(0,np.pi/2,m)*g.choice([.1,1]);P=np.vstack([np.full(n,(W/n)**.5)*g.uniform(.4,1.2,n),g.uniform(.1,.9,n)*W,g.uniform(.1,.9,n)]);cur=0;X=None;sl=0
        while sl<50 and time.time()-t0<T:
            tt=th.copy();tt[:m]=np.clip(tt[:m]+g.normal(0,g.choice([0,.02,.1,.3]),m),0,np.pi/2)
            f,Y=realR(n,tt,lab_real(P,tt),W,1);sl=0 if f>cur+1e-7 else sl+1
            if Y is not None and f>=cur-1e-9:cur,X,th=f,Y,tt
            if X is None:break
            P=X+g.normal(0,g.choice([.01,.03,.1,.25]),X.shape)*(g.random(n)<.5)
        if cur>best[0]:best=(cur,X,th.copy())
    return n,m,W,best,st
if __name__=='__main__':
    from multiprocessing import Pool
    J=[(5,m,W) for W in(1.05,1.15,1.3,1.5,1.7,2.,2.4) for m in(0,1,5)]
    with Pool(2) as p:
        for n,m,W,b,st in p.starmap(go,[(n,m,W,45,3) for n,m,W in J],chunksize=1):
            print('W %.2f tilted %d best %.5f  W+H %.2f  diff %.5f'%(W,m,b[0],W+1,b[0]-W-1),'starts',st,'s',b[1][0].round(3),flush=True)
