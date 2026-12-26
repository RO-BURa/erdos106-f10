import sys,random,time;sys.path.append('../extremal')
from second import *
from third import third
from tight import graph,lp
from lines import stab
k=int(sys.argv[1]);TL=float(sys.argv[2]);rng=random.Random(int(sys.argv[3]));n=k*k+1;t0=time.time();R=collections.Counter();mx=-9
while time.time()-t0<TL:
    E=graph(n,k,rng);z=lp(n,k,E,-np.ones(n))
    if -z.fun<k*k-1e-6:continue
    V=[lp(n,k,E,np.array([rng.gauss(0,1) for _ in range(n)]),k*k).x for _ in range(4)]
    for g in range(6):
        x=V[g] if g<2 else sum(a*v for a,v in zip(np.random.default_rng(rng.randrange(10**9)).dirichlet([.6]*4),V))
        if x[:n].min()<2e-2:continue
        P=[[float(x[n+i]),float(x[2*n+i]),float(x[i])] for i in range(n)]
        # skip points where two different coordinates almost agree
        if any(1e-6<abs(u-v)<1e-3 for a in(0,1) for c in [sorted([p[a] for p in P]+[p[a]+p[2] for p in P])] for u,v in zip(c,c[1:])):R['skipped']+=1;continue
        if stab([(p[2],p[0],p[1]) for p in P],k)<k+1e-6:continue
        kind='vertex' if g<2 else 'inner'
        try:v,why,ori=test(P,k)
        except Exception as e:R['error '+repr(e)[:50]]+=1;continue
        if v<-1e-3:R[kind+' closed']+=1;mx=max(mx,v)
        elif v>97:R[kind+' '+str(why)]+=1;print('!!',v,why,ori,P)
        else:
            if v<1e-4:
                m,o=third(P,ori,why);good=all(q[1]!='tie' or (q[2] or 0)>.1 for q in o);R[kind+(' tie closed' if good else ' TIE OPEN')]+=1
                if not good:print('tie',P,o)
            else:R[kind+' OPEN']+=1;print('??',round(v,4),why,ori,P)
print(k,dict(R),'largest',mx)
