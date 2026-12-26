import sys,random,time,numpy as np,collections
from first import deriv
from tight import graph,lp
from scipy.optimize import linprog
def stab(P,k):
    """smallest weight of axis-parallel lines (not along an edge) such that every square is met with weight >= 1"""
    A=[]
    for ax in(1,2):
        c=sorted({round(v,7) for p in P for v in(p[ax],p[ax]+p[0])})
        for a,b in zip(c,c[1:]):
            if b-a>1e-5:A.append([1. if p[ax]<(a+b)/2<p[ax]+p[0] else 0. for p in P])
    A=np.array(A);z=linprog(np.ones(len(A)),A_ub=-A.T,b_ub=-np.ones(len(P)),method='highs');return z.fun if z.status==0 else 99
if __name__=='__main__':
    seed,TL=int(sys.argv[1]),float(sys.argv[2]);k=int(sys.argv[3]);n=k*k+1;rng=random.Random(seed);t0=time.time();C=collections.Counter();ex=[]
    while time.time()-t0<TL:
        E=graph(n,k,rng);z=lp(n,k,E,-np.ones(n))
        if -z.fun<k*k-1e-6:continue
        V=[lp(n,k,E,np.r_[[rng.gauss(0,1) for _ in range(n)]],k*k).x for _ in range(3)]
        for r in range(2):
            x=V[0] if r==0 else sum(a*v for a,v in zip(np.random.default_rng(rng.randrange(10**9)).dirichlet([1]*3),V))
            if x[:n].min()<1e-4:C['zero size']+=1;continue
            P=[(x[i],x[n+i],x[2*n+i]) for i in range(n)];v=stab(P,k);C['cover %d'%k if v<k+1e-6 else 'more']+=1
            if v>k+1e-6:ex.append((v,P))
    print(C);ex.sort(key=lambda q:q[0]);print(collections.Counter(round(v,3) for v,_ in ex).most_common(12))
    seen=set()
    for v,P in ex:
        q=tuple(np.round(np.sort([p[0] for p in P]),2))
        if q in seen or len(seen)>3:continue
        seen.add(q);print(round(v,4),'first order %.4f'%deriv(P,k)[0][0],[tuple(float(a) for a in np.round(p,3)) for p in P])
