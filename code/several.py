# Theorem 20: checks of Lemma 19, of the waste inequality and of the one-variable inequality (floating point)
import numpy as np,sys
from t import real,lab_real
from multiprocessing import Pool
def poly(x,y,p,t):
    c,s=np.cos(t),np.sin(t);return np.array([[x+p/2*(a*c-b*s),y+p/2*(a*s+b*c)] for a,b in((-1,-1),(1,-1),(1,1),(-1,1))])
def clip(P,n,k):                                   # part of P with n.x<=k
    o=[];m=len(P)
    for i in range(m):
        a,b=P[i],P[(i+1)%m];da,db=a@n-k,b@n-k
        if da<=0:o.append(a)
        if da*db<0:o.append(a+(b-a)*da/(da-db))
    return np.array(o).reshape(-1,2)
def area(P):
    if len(P)<3:return 0.
    x,y=P.T;return abs(x@np.roll(y,-1)-y@np.roll(x,-1))/2
def corners(P,x,y,p,t):                            # areas of the convex polygon P in the four corner triangles of the box of (x,y,p,t)
    c,s=np.cos(t),np.sin(t);w=p*(c+s)/2
    for n,k in(((1,0),x+w),((-1,0),w-x),((0,1),y+w),((0,-1),w-y)):
        P=clip(P,np.array(n,float),k)
        if len(P)<3:return [0,0,0,0]
    o=np.array([x,y]);return [area(clip(P,-np.array(e),-(o@np.array(e))-p/2)) for e in((c,s),(s,-c),(-s,c),(-c,-s))]
def disjoint(A,B):
    for P,Q in((A,B),(B,A)):
        for i in range(2):
            e=P[i+1]-P[i];
            if (P@e).max()<=(Q@e).min() or (Q@e).max()<=(P@e).min():return True
    return False
def geo(seed):
    g=np.random.default_rng(seed);C={};bad=0;n=0
    while n<150000:
        t=g.uniform(.01,np.pi/2-.01,2);p=g.uniform(.05,1,2);d=g.uniform(-1.3,1.3,2)
        A=poly(0,0,p[0],t[0]);B=poly(d[0],d[1],p[1],t[1])
        if max(abs(d))>(p[0]*(np.cos(t[0])+np.sin(t[0]))+p[1]*(np.cos(t[1])+np.sin(t[1])))/2 or not disjoint(A,B):continue
        n+=1;a=sum(v>1e-12 for v in corners(B,0,0,p[0],t[0]));b=sum(v>1e-12 for v in corners(A,d[0],d[1],p[1],t[1]))
        k=(min(a,b),max(a,b));C[k]=C.get(k,0)+1;bad+=k[1]>1
    return C,bad
def pack(a):
    N,seed=a;g=np.random.default_rng(seed);import time;t0=time.time();n=10;k=3;out=[]
    while time.time()-t0<100:
        th=np.zeros(n);th[:N]=g.uniform(.05,np.pi/2-.05,N);s=np.full(n,.3)*g.uniform(.5,1.2,n);P=np.vstack([s,g.uniform(.15,.85,(2,n))]);cur=0;X=None;st=0
        while st<30:
            f,Y=real(n,th,lab_real(P,th));st=0 if f>cur+1e-6 else st+1
            if Y is not None and f>=cur-1e-9:
                cur,X=f,Y
                if min(Y[0,:N])>.02:
                    E=k*f-k*k;K=k*Y[0,:N];Q=[poly(Y[1,i],Y[2,i],Y[0,i],th[i]) for i in range(N)]
                    for j in range(N):
                        C=[corners(Q[i],Y[1,j],Y[2,j],Y[0,j],th[j]) for i in range(N) if i!=j]
                        fr=sum(all(c[q]<=1e-9 for c in C) for q in range(4))
                        if K[j]<=2**.5:out.append((.5-.5*((K-1)**2).sum()-.5*fr*K[j]**2*np.sin(th[j])*np.cos(th[j])/4-E,fr))
            if X is None:break
            P=X+g.normal(0,g.choice([.01,.03,.1]),X.shape)*(g.random(n)<.5);P[0]=np.maximum(P[0],.03)
    return N,out
if __name__=='__main__':
    u=np.linspace(1,2**.5,200001);m=(u*u-1)/2
    for N,mu,C in((2,.36,.4),(3,.135,.453),(4,.046,.482)):
        a=(5-N)/(8*N);print('N',N,'one variable, min slack %.6f'%min((1+mu)*C-.5+N/2-N*(1+mu-mu/u)**2/(2*(1+2*a*m))),'bound for k=3: %.4f'%(3+C/3))
    with Pool(2) as q:
        for C,b in q.map(geo,[1,2]):print('blocked corners',{tuple(map(int,z)):v for z,v in sorted(C.items())},'violations',b)
        for N,o in q.map(pack,[(2,3),(3,4),(4,5)],chunksize=1):o=np.array(o);print('N',N,'boxes',len(o),'min slack of the waste inequality %.4f'%o[:,0].min(),'min free corners',int(o[:,1].min()),'promised',5-N)
