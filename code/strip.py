"""Random tests of Theorem 55: the inequality (55.1) for pairs, and a search for stacks in a strip of width 1. Needs scipy."""
import numpy as np
R=np.random.default_rng(0);w=-9;N=4000000
t=R.random((2,N))*np.pi/2;t[:, :N//4]*=.1;t[0,N//4:N//2]=t[1,N//4:N//2]
c,s=np.cos(t),np.sin(t);u=c+s;g=1-1/u;e=np.array(R.dirichlet((.5,.5,.5),N)).T
r=1-g[0]-g[1];d=g+r*e[:2];q=np.where(R.random(N)<.5,c[0]/np.maximum(s[0],1e-9),np.where(R.random(N)<.5,c[1]/np.maximum(s[1],1e-9),R.exponential(1,N)))
dl=np.minimum(q*(1-c),c-q*(u-1));phi=-q*(1-d[0]-d[1])+(1-d[0])*dl[0]+(1-d[1])*dl[1]
rhs=d[0]*(u[1]-1)+d[1]*(u[0]-1)+(1-d[0]-d[1])*np.minimum(u[0]-1,u[1]-1)
print('largest (left - right) %.2e'%(phi-rhs).max())
import numpy as np
from scipy.optimize import differential_evolution
def ov(s1,t1,s2,t2):
    c=np.cos([t1,t2]);S=np.sin([t1,t2]);s=np.array([s1,s2]);best=0
    for j in(0,1):
        if S[j]<1e-9:continue
        q=c[j]/S[j];best=max(best,q-(s*np.maximum(q*c,q*(c+S)-c)).sum())
    return best
def height(s,t):             # t in (-45,45]; two orientations per contact
    u=np.cos(t)+abs(np.sin(t));h=(s*u).sum()
    for i in range(len(s)-1):
        a=[x%(np.pi/2) for x in(t[i],t[i+1])];b=[(-x)%(np.pi/2) for x in(t[i],t[i+1])]
        h-=max(ov(s[i],a[0],s[i+1],a[1]),ov(s[i],b[0],s[i+1],b[1]))
    return h
if __name__=="__main__":
    # largest total for height n-1, by penalty; sides s=r/u, r<=1
    for n in(2,3,4,5):
        def f(z):
            t=z[n:]*np.pi/4;u=np.cos(t)+abs(np.sin(t));s=z[:n]/u;return -(s.sum()-20*max(0,height(s,t)-(n-1)))
        best=min((differential_evolution(f,[(0.01,1)]*n+[(-1,1)]*n,seed=k,maxiter=1500,popsize=15,tol=1e-12) for k in range(4)),key=lambda o:o.fun)
        z=best.x;t=z[n:]*45;print(n,'largest total %.6f'%-best.fun,'bound',n-1,np.round(z[:n],3),np.round(t,1),flush=True)
def geometry(N=60000,seed=5):
    """real stacks: every square is moved down until it touches the ones below; height minus total, when total > n-1"""
    R=np.random.default_rng(seed);w=9;cnt=0
    def V(s,t):
        c,d=np.cos(t),np.sin(t);return s/2*np.array([[c-d,d+c],[-c-d,-d+c],[-c+d,-d-c],[c+d,d-c]])
    def drop(P,Q):                                        # smallest y-shift of Q (x fixed) so that Q lies above P
        r=-9.
        for A,B,sg in((P,Q,1),(Q,P,-1)):
            for x,y in A:                                # vertical distance from each vertex to the other square
                lo=[];
                for i in range(4):
                    (a,b),(e,f)=B[i],B[(i+1)%4]
                    if min(a,e)<=x<=max(a,e) and abs(a-e)>1e-12:lo.append(b+(f-b)*(x-a)/(e-a))
                if lo:r=max(r,y-min(lo) if sg==1 else max(lo)-y)
        return r
    for _ in range(N):
        n=R.integers(2,5);d=R.dirichlet(np.full(n+1,.6))[:n];t=R.uniform(-1,1,n)*np.pi/4*R.choice([.05,.3,1]);
        if R.random()<.3:t[:]=t[0]
        u=np.cos(t)+abs(np.sin(t));s=np.minimum(1-d,1/u)
        if s.sum()<=n-1:continue
        cnt+=1;S=[];top=0
        for i in range(n):
            h=s[i]*u[i]/2;x=R.choice([h,1-h,R.uniform(h,1-h) if h<.5 else .5]);P=V(s[i],t[i])+[x,0];y=h
            for Q in S:y=max(y,drop(Q,P))
            S.append(P+[0,y]);top=max(top,S[-1][:,1].max())
        w=min(w,top-s.sum())
    print('real stacks',cnt,'smallest height - total %.2e'%w)
if __name__=="__main__":geometry()
