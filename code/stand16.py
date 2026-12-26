# how often Theorem 16 / Corollary 18 apply to packings of ten squares with m tilted ones met by the search (sides >= .03, tilts >= .03)
from t import *
from multiprocessing import Pool
def solve(X,th,skip=None,eps=1e-7):
    n=len(th);p,x,y=X;c,s=np.cos(th),np.sin(th);w=p*(c+s)/2;T=[i for i in range(n) if th[i]>1e-9 and i!=skip]
    N=[lambda i:(c[i],s[i]),lambda i:(s[i],-c[i]),lambda i:(-s[i],c[i]),lambda i:(-c[i],-s[i])]  # outer normal is minus this
    def bey(i,e,j,box=True):
        a,b=N[e](i);r=w[j]*(abs(a)+abs(b)) if box else p[j]*(abs(a*c[j]+b*s[j])+abs(a*s[j]-b*c[j]))/2
        return (x[j]-x[i])*a+(y[j]-y[i])*b+r<=-p[i]/2+eps
    dis=lambda i,j:max(abs(x[i]-x[j]),abs(y[i]-y[j]))>=w[i]+w[j]-eps
    ok={}
    for i in T:
        for e in range(4):
            if skip is not None and not bey(i,e,skip,False):
                # box of i against the square skip itself
                k=skip;q=[(1,0),(0,1),(c[k],s[k]),(-s[k],c[k])]
                if not any(abs((x[i]-x[k])*a+(y[i]-y[k])*b)>=w[i]*(abs(a)+abs(b))+p[k]*(abs(a*c[k]+b*s[k])+abs(a*s[k]-b*c[k]))/2-eps for a,b in q):continue
            if all(j in T or j==i or j==skip or dis(i,j) or bey(i,e,j) for j in range(n)):ok.setdefault(i,[]).append(e)
    if any(i not in ok for i in T):return False
    def go(k,ch):
        if k==len(T):return True
        i=T[k];return any(all(dis(i,j) or bey(i,e,j) or bey(j,f,i) for j,f in ch.items()) and go(k+1,{**ch,i:e}) for e in ok[i])
    return go(0,{})
def job(a):
    m,seed,Tm=a;g=np.random.default_rng(seed);t0=time.time();n=10;out=[]
    while time.time()-t0<Tm:
        th=np.zeros(n);th[:m]=g.uniform(.03,np.pi/2-.03,m)*g.choice([.15,1]);s=np.full(n,.3)*g.uniform(.5,1.2,n);P=np.vstack([s,g.uniform(.15,.85,(2,n))]);cur=0;X=None;st=0
        while st<40 and time.time()-t0<Tm:
            f,Y=real(n,th,lab_real(P,th));st=0 if f>cur+1e-6 else st+1
            if Y is not None and f>=cur-1e-9:
                cur,X=f,Y
                if Y[0].min()>=.03 and f>=2:out.append((f,solve(Y,th),any(solve(Y,th,q) for q in range(m))))
            if X is None:break
            P=X+g.normal(0,g.choice([.01,.03,.08,.2]),X.shape)*(g.random(n)<.5);P[0]=np.maximum(P[0],.05)
    return m,out
if __name__=='__main__':
    with Pool(2) as q:
        for m,o in q.imap(job,[(m,5,100) for m in(1,2,3,5,7,10)]):
            o=np.array(o,float);print('tilted',m,'packings',len(o),'best %.4f'%(o[:,0].max() if len(o) else 0))
            for lo in(2,2.5,2.8,2.9):
                z=o[o[:,0]>=lo] if len(o) else o
                if len(z):print('   total>=%.1f: %6d  Thm16 %.3f  Cor18 %.3f'%(lo,len(z),z[:,1].mean(),max(z[:,1].mean(),np.mean((z[:,1]+z[:,2])>0))),flush=True)
