"""Independent check of the list of faces: random packings with total k^2, made in another way, must lie on a listed face."""
import sys,random,time,numpy as np,collections
sys.path.insert(0,'../extremal')
from tight import graph,lp
from lines import stab
k=int(sys.argv[1]);n=k*k+1;L=np.array([[ord(c)-48 for c in s] for s in sorted(set(open(sys.argv[2]).read().split()))],np.int8);PR=[(i,j) for i in range(n) for j in range(i+1,n)]
rng=random.Random(int(sys.argv[4]));t0=time.time();R=collections.Counter()
def code(p,s): # lines l+ hit, or gap
    q=[l for l in range(k) if p<=l+1e-9 and p+s>l+1e-9];return (tuple(q),None) if q else ((),next(l for l in range(k+1) if (l==0 or p>l-1+1e-9) and (l==k or p+s<=l+1e-9)))
while time.time()-t0<float(sys.argv[3]):
    E=graph(n,k,rng);z=lp(n,k,E,-np.ones(n))
    if -z.fun<k*k-1e-6:continue
    V=[lp(n,k,E,np.array([rng.gauss(0,1) for _ in range(n)]),k*k).x for _ in range(3)]
    for x in (V[0],.31*V[0]+.27*V[1]+.42*V[2]):
        if x[:n].min()<1e-4:continue
        x=np.round(x,9);Q=[(x[i],x[n+i],x[2*n+i]) for i in range(n)];C=[(code(p[1],p[0]),code(p[2],p[0])) for p in Q]
        a_=stab(Q,k)<k+1e-6
        def key(i):
            (a,ga),(b,gb)=C[i];A=k*(k+1)
            if a and b:return (0,k*a[0]+b[0])
            return (1,a[0]*(k+1)+gb if a else A+b[0]*(k+1)+ga if b else 2*A+ga*(k+1)+gb)
        o=sorted(range(n),key=key);ks=[key(i) for i in o];import itertools
        groups=[list(g) for _,g in itertools.groupby(o,key=key)];ok=False
        for pr in itertools.product(*[itertools.permutations(g) for g in groups]):
            P=[Q[i] for g in pr for i in g];M=np.zeros((len(PR),4),bool)
            for r,(i,j) in enumerate(PR):
                a,b=P[i],P[j];M[r]=[a[1]+a[0]<=b[1]+1e-6,b[1]+b[0]<=a[1]+1e-6,a[2]+a[0]<=b[2]+1e-6,b[2]+b[0]<=a[2]+1e-6]
            if M[np.arange(len(PR)),L].all(1).any():ok=True;break
        R[('A ' if a_ else 'B ')+('in the list' if ok else 'missing')]+=1
        if not ok and not a_:print('!!',Q)
print(k,dict(R))
