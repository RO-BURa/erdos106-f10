# Test: sides of any packing of (tilted) squares can be scheduled: job i has length d_i and load d_i on [0,1], total load <= 1.
from look import *
import time
def realw(n,th,lab,wt):
    N=3*n;r=[];c=[];v=[];b=[]
    def row(t,rhs):
        k=len(b);b.append(rhs)
        for j,a in t:r.append(k);c.append(j);v.append(a)
    for i in range(n):
        e=ext(th[i],0)
        for q in(1,2):row([(q*n+i,1),(i,e)],1);row([(q*n+i,-1),(i,e)],0)
    for (i,j),ph in lab.items():
        C,S=np.cos(ph),np.sin(ph);row([(n+i,C),(2*n+i,S),(n+j,-C),(2*n+j,-S),(i,ext(th[i],ph)),(j,ext(th[j],ph))],0)
    cst=np.zeros(N);cst[:n]=-wt
    z=linprog(cst,A_ub=csr_matrix((v,(r,c)),shape=(len(b),N)),b_ub=b,bounds=(0,1),method='highs')
    return (-z.fun,z.x.reshape(3,n)) if z.status==0 else (0,None)
def test(n,m,seed,T):
    g=np.random.default_rng(seed);t0=time.time();ok=bad=skip=0;ex=None;mt=0
    while time.time()-t0<T:
        wt=g.uniform(.3,1,n)**g.choice([.3,1,2]);th=np.zeros(n);th[:m]=g.choice([g.uniform(0,np.pi/2),np.pi/4])+g.normal(0,g.choice([0,.1,.5]),m)
        th=np.mod(th,np.pi/2);P=np.vstack([np.full(n,1/n**.5)*g.uniform(.4,1,n),g.uniform(.15,.85,(2,n))]);cur=0;X=None;sl=0
        while sl<25:
            tt=th.copy();tt[:m]=np.clip(tt[:m]+g.normal(0,g.choice([0,.03,.15]),m),0,np.pi/2)
            f,Y=realw(n,tt,lab_real(P,tt),wt);sl=0 if f>cur+1e-6 else sl+1
            if Y is not None and f>=cur-1e-9:cur,X,th=f,Y,tt
            if X is None:break
            P=X+g.normal(0,g.choice([.01,.03,.1]),X.shape)*(g.random(n)<.5)
        if X is None:continue
        d=np.sort(X[0])[::-1];d=np.floor(d*1e6)/1e6;d=d[d>1e-4]
        z=sched(d)
        if z==0:ok+=1;mt=max(mt,d.sum())
        elif z==2:
            bad+=1
            if ex is None or d.sum()>ex[0]:ex=(d.sum(),d,X,th.copy())
        else:skip+=1
    return n,m,ok,bad,skip,ex,mt
if __name__=='__main__':
    from multiprocessing import Pool
    J=[(4,4),(5,5),(6,6),(7,7),(6,1),(8,1),(8,8),(10,1)]
    with Pool(2) as p:
        for n,m,ok,bad,sk,ex,mt in p.starmap(test,[(n,m,5,130) for n,m in J],chunksize=1):
            print('n',n,'tilted',m,'schedulable',ok,'NOT',bad,'skipped',sk,flush=True)
            if ex:print('   example total %.4f'%ex[0],'sides',ex[1].round(4),'tilts',ex[3].round(3))
