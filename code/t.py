import numpy as np,sys,time
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
R2=2**.5
# mode 'relax': only scheduling + size inequalities, tilt widths w in [s, sqrt2 s] for the first m squares, w=s for others
# mode 'real' : true separation with an edge normal, angles fixed inside each LP
def relax(n,m,lab):
    N=4*n; r=[];c=[];v=[];b=[]                       # s,w,x,y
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
                for u in(1.1,1.2,1.3,R2):            # s+s*phi(w/s)+s' <=1, tangents, phi=(u-1)^2/2u
                    f=(u-1)**2/(2*u);d=.5-.5/u**2;row([(a,1+f-d*u),(n+a,d),(o,1)],1)
    cst=np.zeros(N);cst[:n]=-1
    z=linprog(cst,A_ub=csr_matrix((v,(r,c)),shape=(len(b),N)),b_ub=b,bounds=(0,1),method='highs')
    return (-z.fun,z.x.reshape(4,n)) if z.status==0 else (0,None)
def lab_relax(X):
    s,w,p=X[0],X[1],X[2:];n=len(s);L={}
    for i in range(n):
        for j in range(i+1,n):
            o=[]
            for ax in(0,1):
                o.append((p[ax,j]+w[j]-p[ax,i]-s[i]-s[j],ax,1));o.append((p[ax,i]+w[i]-p[ax,j]-s[i]-s[j],ax,-1))
            t=max(o);L[i,j]=(t[1],t[2])
    return L
def ext(th,ph):                                       # half extent of unit square with tilt th in direction ph
    return (abs(np.cos(ph-th))+abs(np.sin(ph-th)))/2
def dirs(th,i,j):
    return [th[k]+q*np.pi/2 for k in(i,j) for q in range(4)]
def real(n,th,lab):
    N=3*n;r=[];c=[];v=[];b=[]
    def row(t,rhs):
        k=len(b);b.append(rhs)
        for j,a in t:r.append(k);c.append(j);v.append(a)
    for i in range(n):
        e=ext(th[i],0)
        for q in(1,2):row([(q*n+i,1),(i,e)],1);row([(q*n+i,-1),(i,e)],0)
    for (i,j),ph in lab.items():
        C,S=np.cos(ph),np.sin(ph);row([(n+i,C),(2*n+i,S),(n+j,-C),(2*n+j,-S),(i,ext(th[i],ph)),(j,ext(th[j],ph))],0)
    cst=np.zeros(N);cst[:n]=-1
    z=linprog(cst,A_ub=csr_matrix((v,(r,c)),shape=(len(b),N)),b_ub=b,bounds=(0,1),method='highs')
    return (-z.fun,z.x.reshape(3,n)) if z.status==0 else (0,None)
def lab_real(X,th):
    n=len(th);L={}
    for i in range(n):
        for j in range(i+1,n):
            L[i,j]=max((np.cos(p)*(X[1,j]-X[1,i])+np.sin(p)*(X[2,j]-X[2,i])-ext(th[i],p)*X[0,i]-ext(th[j],p)*X[0,j],p) for p in dirs(th,i,j))[1]
    return L
def run(mode,n,m,T,seed,smin=0):
    g=np.random.default_rng(seed);t0=time.time();best=(0,);cnt=0;starts=0;over=0;k=int((n-1)**.5)
    while time.time()-t0<T:
        starts+=1;cur=0;X=None;stall=0
        s=np.full(n,k/n*g.uniform(.6,1))*g.uniform(.5,1.2,n)
        if mode=='relax':
            w=s.copy();w[:m]*=g.uniform(1,R2,m);P=np.vstack([s,w,g.uniform(0,1,(2,n))*(1-w)])
        else:
            th=np.zeros(n);th[:m]=g.uniform(0,np.pi/2,m);P=np.vstack([s,g.uniform(.15,.85,(2,n))])
        while stall<60 and time.time()-t0<T:
            if mode=='relax':f,Y=relax(n,m,lab_relax(P));tt=None
            else:
                tt=th if X is None else np.clip(th+np.r_[g.normal(0,g.choice([0,.01,.05,.2]),m)*(g.random(m)<.4),np.zeros(n-m)],0,np.pi/2);f,Y=real(n,tt,lab_real(P,tt))
            cnt+=1
            if f>cur+1e-7:stall=0
            else:stall+=1
            if f>=cur-1e-9 and Y is not None:cur,X=f,Y;th=tt
            if cur>best[0]+1e-9:best=(cur,X.copy(),None if tt is None else th.copy())
            if X is None:break
            P=X+g.normal(0,g.choice([.01,.03,.08,.2]),X.shape)*(g.random(X.shape[1])<.5)
            if mode=='relax':P[1]=np.maximum(P[0],P[1])
        over+=cur>k+1e-6
    return best,cnt,starts,over
if __name__=='__main__':
    T=float(sys.argv[1]);from multiprocessing import Pool
    jobs=[tuple(x.split(':')) for x in sys.argv[2:]]
    with Pool(2) as P:
        for (mo,n,m),z in zip(jobs,P.starmap(run,[(mo,int(n),int(m),T,7+i) for i,(mo,n,m) in enumerate(jobs)],chunksize=1)):
            b,cnt,st,ov=z;print(mo,'n',n,'tilted',m,'best %.6f'%b[0],'LPs',cnt,'starts',st,'over k:',ov,flush=True)
            if mo=='relax' and b[0]>int((int(n)-1)**.5)+1e-6:print('   s',b[1][0].round(3),'\n   u',(b[1][1]/np.maximum(b[1][0],1e-9)).round(3))
