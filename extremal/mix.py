import sys,random,time,numpy as np,collections
from first import deriv
from tight import graph,lp
seed,TL=int(sys.argv[1]),float(sys.argv[2]);k=3;n=10;rng=random.Random(seed);t0=time.time();C=collections.Counter();best=[];neg=[]
while time.time()-t0<TL:
    E=graph(n,k,rng);z=lp(n,k,E,-np.ones(n))
    if -z.fun<k*k-1e-6:continue
    V=[lp(n,k,E,np.array([rng.gauss(0,1) for _ in range(n)]),k*k).x for _ in range(4)]
    if any(v is None for v in V):continue
    if max(np.ptp([v[i] for v in V]) for i in range(n))<1e-6:C['fixed sizes']+=1;continue
    w=np.random.default_rng(rng.randrange(10**9)).dirichlet([rng.choice([.4,1,3])]*4);x=sum(a*v for a,v in zip(w,V))
    if x[:n].min()<.02:C['tiny']+=1;continue
    C['mixed']+=1;b,c=deriv([(x[i],x[n+i],x[2*n+i]) for i in range(n)],k)
    m=np.min(x[:n]);C['zero derivative' if b[0]>-1e-6 else 'negative']+=1
    if b[0]>1e-6:C['POSITIVE']+=1;best.append((b,[tuple(np.round((x[i],x[n+i],x[2*n+i]),4)) for i in range(n)]))
    neg.append((b[0],m,tuple(np.round(np.sort(x[:n]),2)),b[1]))
print(C)
for b in sorted(best,key=lambda q:-q[0][0])[:2]:print(b)
neg.sort(key=lambda q:-q[0])
for q in neg[:6]:print(q[0],q[1],*q[2],q[3][0],q[3][2])
