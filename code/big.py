# Blocked configurations of one tilted square P. Blockers = upright squares that enter P's box. h = p(u-1).
# Question: if the squares of side < h that enter the box are ignored, is P still blocked, and how large is the total then?
from deep import *
def without(X,t):
    p=X[0,0];U=np.cos(t)+np.sin(t);h=p*(U-1);keep=[0]
    for i in range(1,X.shape[1]):
        ent=all(abs(X[q,i]-X[q,0])<(X[0,i]+p*U)/2-1e-7 for q in(1,2))
        if not(ent and X[0,i]<h-1e-9):keep.append(i)
    return X[:,keep],X.shape[1]-len(keep)
def go(seed,T,mode):
    g=np.random.default_rng(seed);t0=time.time();R=[];n=10
    while time.time()-t0<T:
        th=np.zeros(n);t=th[0]=g.choice([g.uniform(.03,.3),g.uniform(.3,np.pi/4)]);p=g.uniform(.12,.45);s=np.full(n,(3-p)/9)*g.uniform(.5,1.2,n);s[0]=p
        P=np.vstack([s,g.uniform(.1,.9,(2,n))]);P[1:,0]=g.uniform(.35,.65,2)
        if mode:
            for a,(dx,dy) in zip(range(1,5),((-1,-1),(1,-1),(-1,1),(1,1))):P[1,a]=P[1,0]+dx*(p+s[a])/2;P[2,a]=P[2,0]+dy*(p+s[a])/2
        cur=0;X=None;sl=0
        while sl<40 and time.time()-t0<T:
            f,Y=(realC(n,th,lab_real(P,th),g.choice([0,.02,.2]),.12) if mode else real(n,th,lab_real(P,th)));sl+=1
            if Y is not None:
                q=Y[0,0];h=q*(np.cos(t)+np.sin(t)-1)
                if q>.1:
                    a,b=interval(Y,t,0),interval(Y,t,1)
                    if max(a,b)<q-1e-6:
                        Z,r=without(Y,t);a2,b2=interval(Z,t,0),interval(Z,t,1);still=max(a2,b2)<q-1e-6
                        R.append((still,r,f,(3-f)/h,t,q,Y))
                if f>=cur-1e-9:
                    if f>cur+1e-6:sl=0
                    cur,X=f,Y
            if X is None:break
            P=X+g.normal(0,g.choice([.01,.03,.1,.25]),X.shape)*(g.random(n)<.5)
    return R
if __name__=='__main__':
    from multiprocessing import Pool
    with Pool(2) as p:R=sum(p.starmap(go,[(1,280,1),(2,280,1),(3,200,0),(4,200,0)],chunksize=1),[])
    for st in(False,True):
        Q=[r for r in R if r[0]==st]
        if not Q:continue
        b=max(Q,key=lambda r:r[2]);l=min(Q,key=lambda r:r[3])
        print('still blocked' if st else 'freed by moving small ones',len(Q),'max total %.5f (tilt %.3f p %.3f)'%(b[2],b[4],b[5]),'min loss/h %.3f (total %.5f tilt %.3f)'%(l[3],l[2],l[4]))
        if st:
            for lo,hi in((0,.1),(.1,.2),(.2,.4),(.4,.8)):
                z=[r for r in Q if lo<=r[4]<hi]
                if z:m=min(z,key=lambda r:r[3]);print('   tilt',lo,hi,'count',len(z),'min loss/h %.3f total %.4f'%(m[3],m[2]))
            Y=l[6];t=l[4]
            for i in np.argsort(-Y[0]):
                e=Y[0,i]*(ext(t,0) if i==0 else .5);print('   %.4f x %.4f..%.4f y %.4f..%.4f'%(Y[0,i],Y[1,i]-e,Y[1,i]+e,Y[2,i]-e,Y[2,i]+e),'tilted' if i==0 else '')
