# exactly two squares enter P's box, at the lower left (1) and upper left (2) corner; stand-in blocked: r1,r3>=h, g1+g3>=h; all others stay outside the box
from t import *
import sys,time
def lp(n,t,lab,bl,pmin):
    N=3*n;r=[];c=[];v=[];b=[];U=np.cos(t)+np.sin(t);h=U-1
    th=np.zeros(n);th[0]=t
    def row(q,rhs):
        k=len(b);b.append(rhs)
        for j,a in q:r.append(k);c.append(j);v.append(a)
    for i in range(n):
        e=ext(th[i],0)
        for q in(1,2):row([(q*n+i,1),(i,e)],1);row([(q*n+i,-1),(i,e)],0)
    lab=dict(lab);lab[0,1]=np.pi+t;lab[0,2]=np.pi/2+t
    for (i,j),ph in lab.items():
        C,S=np.cos(ph),np.sin(ph);row([(n+i,C),(2*n+i,S),(n+j,-C),(2*n+j,-S),(i,ext(th[i],ph)),(j,ext(th[j],ph))],0)
    for i in range(3,n):                      # square i outside the box: side bl[i] in 0..3
        ax,sg=divmod(bl[i],2);q=(1+ax)*n;s=1 if sg else -1
        row([(q+i,-s),(q,s),(i,.5),(0,U/2)],0)
    for i in(1,2):row([(n,1),(0,-U/2+h),(n+i,-1),(i,-.5)],0)       # right end >= box left + h
    row([(2*n+2,1),(2,-.5),(2*n+1,-1),(1,-.5),(0,-1)],0)            # vertical gap <= p
    row([(2*n,1),(0,-U/2),(2*n+1,-1),(1,-.5)],0);row([(2*n+2,1),(2,-.5),(2*n,-1),(0,-U/2)],0)
    row([(0,-1)],-pmin)
    cst=np.zeros(N);cst[:n]=-1
    z=linprog(cst,A_ub=csr_matrix((v,(r,c)),shape=(len(b),N)),b_ub=b,bounds=(0,1),method='highs')
    return (-z.fun,z.x.reshape(3,n)) if z.status==0 else (0,None)
def bl_of(X,t):
    U=np.cos(t)+np.sin(t);L={}
    for i in range(3,X.shape[1]):
        o=[]
        for ax in(0,1):
            for sg in(0,1):o.append(((1 if sg else -1)*(X[1+ax,i]-X[1+ax,0])-X[0,i]/2-X[0,0]*U/2,2*ax+sg))
        L[i]=max(o)[1]
    return L
def go(n,t,pm,T,seed):
    g=np.random.default_rng(seed);k=int((n-1)**.5);t0=time.time();best=(0,None);st=0;th=np.zeros(n);th[0]=t
    while time.time()-t0<T:
        st+=1;p=g.uniform(.1,.6)*2/k;p=min(p,.6);s=np.full(n,(k-p)/(n-1))*g.uniform(.5,1.2,n);s[0]=p;P=np.vstack([s,g.uniform(.1,.9,(2,n))])
        P[1,0]=g.uniform(.4,.8);P[2,0]=g.uniform(.35,.65);P[1,1:3]=P[1,0]-(p+s[1:3])/2+.02;P[2,1]=P[2,0]-(p+s[1])/2;P[2,2]=P[2,0]+(p+s[2])/2;cur=0;X=None;sl=0
        while sl<60 and time.time()-t0<T:
            f,Y=lp(n,t,lab_real(P,th),bl_of(P,t),pm);sl=0 if f>cur+1e-6 else sl+1
            if Y is not None and f>=cur-1e-9:cur,X=f,Y
            if X is None:break
            P=X+g.normal(0,g.choice([.01,.03,.1,.25]),X.shape)*(g.random(n)<.5)
        if cur>best[0]:best=(cur,X)
    return n,t,pm,best,st
if __name__=='__main__':
    from multiprocessing import Pool
    J=[(5,.1,.03),(5,.4,.03),(5,.4,.3),(10,.1,.03),(10,.3,.03),(10,.7,.03),(10,.1,.2),(10,.3,.2),(10,.5,.2),(10,.7,.2)]
    with Pool(2) as q:
        for n,t,pm,(f,X),st in q.starmap(go,[(n,t,pm,105,9) for n,t,pm in J],chunksize=1):
            k=int((n-1)**.5)
            if X is None:print(n,t,pm,'none found',st,flush=True);continue
            p=X[0,0];h=p*(np.cos(t)+np.sin(t)-1);print('n',n,'tilt',t,'p>=',pm,'starts',st,'best %.5f'%f,'p %.3f loss/h %.3f loss/p %.3f'%(p,(k-f)/h,(k-f)/p),flush=True)
            if t in(.1,.3,.4):
                for i in range(n):
                    e=X[0,i]*(ext(t,0) if i==0 else .5);print('   %.4f x %.4f..%.4f y %.4f..%.4f'%(X[0,i],X[1,i]-e,X[1,i]+e,X[2,i]-e,X[2,i]+e),['tilted','A','C'][i] if i<3 else '')
