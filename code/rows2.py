# attack from nearly equal sides: cap on the sides, then climb the total among packings that cannot be split into k rows
from bins import *
import time
def cap(n,th,lab,c,wt):
    N=3*n;r=[];cc=[];v=[];b=[]
    def row(t,rhs):
        k=len(b);b.append(rhs)
        for j,a in t:r.append(k);cc.append(j);v.append(a)
    for i in range(n):
        e=ext(th[i],0)
        for q in(1,2):row([(q*n+i,1),(i,e)],1);row([(q*n+i,-1),(i,e)],0)
    for (i,j),ph in lab.items():
        C,S=np.cos(ph),np.sin(ph);row([(n+i,C),(2*n+i,S),(n+j,-C),(2*n+j,-S),(i,ext(th[i],ph)),(j,ext(th[j],ph))],0)
    cst=np.zeros(N);cst[:n]=-wt
    z=linprog(cst,A_ub=csr_matrix((v,(r,cc)),shape=(len(b),N)),b_ub=b,bounds=[(0,c)]*n+[(0,1)]*(2*n),method='highs')
    return z.x.reshape(3,n) if z.status==0 else None
def att(n,m,T,seed):
    g=np.random.default_rng(seed);k=int((n-1)**.5);t0=time.time();top=[0,None,None,None];inn=0;tries=0
    while time.time()-t0<T:
        tries+=1;th=np.zeros(n);th[:m]=g.choice([np.pi/4,g.uniform(0,np.pi/2)])+g.normal(0,.05,m);th=np.clip(th,0,np.pi/2)
        c=g.uniform(1/(k+1),1.12/k);P=np.vstack([np.full(n,c),g.uniform(.12,.88,(2,n))]);cur=0;X=None;sl=0;inside=False
        while sl<(80 if inside else 40) and time.time()-t0<T:
            tt=th.copy();tt[:m]=np.clip(tt[:m]+g.normal(0,g.choice([0,.02,.1,.3]),m),0,np.pi/2);c2=c
            if inside:c2=min(1,c*g.choice([1,1.01,1.05,1.3]))
            Y=cap(n,tt,lab_real(P,tt),c2,np.ones(n) if not inside or g.random()<.5 else g.uniform(.7,1,n));sl+=1
            if Y is None:continue
            tot=Y[0].sum();B=bins(Y[0],k)[0]>1+2e-6
            if inside and not B:continue
            if B and not inside:inside=True;inn+=1;cur=0
            if tot>cur+1e-6:sl=0
            if tot>=cur-1e-9:cur,X,th=tot,Y,tt
            if B and tot>top[0]:top=[tot,Y.copy(),tt.copy(),bins(Y[0],k)[0]]
            P=X+g.normal(0,g.choice([.005,.02,.06,.2]),X.shape)*(g.random(n)<.5)
    return n,m,tries,inn,top
if __name__=='__main__':
    from multiprocessing import Pool
    J=[(5,0),(5,1),(5,5),(5,5),(10,0),(10,0),(10,1),(10,1),(10,10),(10,10)]
    with Pool(2) as p:
        for n,m,tr,inn,t in p.starmap(att,[(n,m,112,170+i) for i,(n,m) in enumerate(J)],chunksize=1):
            print('n',n,'may tilt',m,'starts',tr,'entered',inn,'largest total not splittable %.4f'%t[0],'' if t[1] is None else 'best row %.4f sides %s tilts %s'%(t[3],np.sort(t[1][0])[::-1].round(3),t[2][:m].round(2)[:6]),flush=True)
