import sys,random,time,numpy as np,collections
from tight import graph,lp
from lines import stab
def M(P,ax,a,k):return [sum(p[ax]<a+i<p[ax]+p[0] for i in range(k)) for p in P]
if __name__=='__main__':
    seed,TL,k=int(sys.argv[1]),float(sys.argv[2]),int(sys.argv[3]);n=k*k+1;rng=random.Random(seed);t0=time.time();C=collections.Counter()
    while time.time()-t0<TL:
        E=graph(n,k,rng);z=lp(n,k,E,-np.ones(n))
        if -z.fun<k*k-1e-6:continue
        V=[lp(n,k,E,np.array([rng.gauss(0,1) for _ in range(n)]),k*k).x for _ in range(3)]
        for r in range(2):
            x=V[0] if r==0 else sum(a*v for a,v in zip(np.random.default_rng(rng.randrange(10**9)).dirichlet([1]*3),V))
            P=[(x[i],x[n+i],x[2*n+i]) for i in range(n)]
            if min(x[:n])<1e-6:
                g=np.allclose(np.sort(x[:n])[1:],1,atol=1e-6);C['size 0, others all 1' if g else 'size 0, OTHER']+=1;continue
            S=[]
            for ax in(1,2):
                c=sorted({round(v%1,8) for p in P for v in(p[ax],p[ax]+p[0])}|{0,1});S.append([(M(P,ax,(a+b)/2,k),b-a) for a,b in zip(c,c[1:]) if b-a>1e-6])
            s=[{sum(m) for m,_ in q} for q in S];one=any(all(v==1 for v in m) for q in S for m,_ in q)
            typ='A' if one else 'B' if all(q=={k*k} for q in s) else 'OTHER'
            C[typ,'cover' if stab(P,k)<k+1e-6 else 'no cover']+=1
    for a in sorted(C.items(),key=str):print(k,a)
