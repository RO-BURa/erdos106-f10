from sur2 import *
import sur
def corners(X,t):
    s=X[0];p=s[0];W=p*(np.cos(t)+np.sin(t));bx,by=X[1,0]-W/2,X[2,0]-W/2;hit=set()
    for i in range(1,len(s)):
        l,r=X[1,i]-s[i]/2-bx,X[1,i]+s[i]/2-bx;d,u=X[2,i]-s[i]/2-by,X[2,i]+s[i]/2-by
        if r>1e-6 and l<W-1e-6 and u>1e-6 and d<W-1e-6:hit.add((int((l+r)/2>W/2),int((d+u)/2>W/2)))
    return len(hit)
def cls(seed,T):
    g=np.random.default_rng(seed);t0=time.time();R=[]
    while time.time()-t0<T:
        n=10;th=np.zeros(n);th[0]=g.uniform(.03,np.pi/4);P=np.vstack([np.full(n,.3)*g.uniform(.4,1.3,n),g.uniform(.15,.85,(2,n))]);cur=0;X=None;sl=0
        while sl<8:
            f,Y=real(n,th,lab_real(P,th));sl=0 if f>cur+1e-6 else sl+1
            if Y is not None and f>=cur-1e-9:cur,X=f,Y
            if X is None:break
            if X[0,0]>.05:
                a,b=interval(X,th[0],0),interval(X,th[0],1)
                if max(a,b)<X[0,0]-1e-6:
                    h=X[0,0]*(np.cos(th[0])+np.sin(th[0])-1);R.append((corners(X,th[0]),cur,(X[0,0]-max(a,b))/h))
            P=X+g.normal(0,g.choice([.01,.03,.1]),X.shape)*(g.random(n)<.5);P[0,0]=max(P[0,0],.12)
    return R
src=open('sur.py').read()
def deep(t,e,T,seed):
    # total in the four-corner case when both directions are blocked to depth e*h
    g=np.random.default_rng(seed);n=10;t0=time.time();best=(0,None)
    while time.time()-t0<T:
        th=np.zeros(n);th[0]=t;p=g.uniform(.15,.45);s=np.full(n,(3-p)/9)*g.uniform(.6,1.2,n);s[0]=p;P=np.vstack([s,g.uniform(.1,.9,(2,n))]);P[1:,0]=g.uniform(.4,.6,2)
        for a,(dx,dy) in zip(range(1,5),((-1,-1),(1,-1),(-1,1),(1,1))):P[1,a]=P[1,0]+dx*(p+s[a])/2;P[2,a]=P[2,0]+dy*(p+s[a])/2
        cur=0;X=None;sl=0
        while sl<40 and time.time()-t0<T:
            f,Y=realC(n,th,lab_real(P,th),e,.1);sl=0 if f>cur+1e-6 else sl+1
            if Y is not None and f>=cur-1e-9:cur,X=f,Y
            if X is None:break
            P=X+g.normal(0,g.choice([.01,.03,.1,.25]),X.shape)*(g.random(n)<.5)
        if cur>best[0]:best=(cur,X)
    return t,e,best
if __name__=='__main__':
    from multiprocessing import Pool
    with Pool(2) as p:
        R=sum(p.starmap(cls,[(21,110),(22,110)]),[])
        from collections import Counter
        print('blocked',len(R),'corners entered',Counter(r[0] for r in R),'max total by corners',{c:round(max(r[1] for r in R if r[0]==c),3) for c in set(r[0] for r in R)})
        J=[(t,e,35,3) for t in(.1,.3,.6) for e in(0,.1,.3,.6)]
        for t,e,b in p.starmap(deep,J,chunksize=1):
            if b[1] is None:print(t,e,'infeasible');continue
            q=b[1][0,0];h=q*(np.cos(t)+np.sin(t)-1);print('tilt',t,'depth',e,'best %.4f'%b[0],'p %.3f loss/h %.3f'%(q,(3-b[0])/h),flush=True)
