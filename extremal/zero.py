# packings with one very small square: nine squares near the 3x3 table or other total-3 packings, tenth of size eps. tilts of the big ones h, of the small one arbitrary
import sys,random,time,numpy as np,inspect,collections
from attack import local
from tight import graph,lp
from scipy.optimize import linprog
exec(inspect.getsource(local).replace('tr=.35','tr=.08;c0=c.copy()').replace('bd.append((max(0,c[i,q]-tr),c[i,q]+tr))','bd.append((fix if (q==2 and i==small) else (max(0,c0[i,q]-tr),c0[i,q]+tr)))'))
seed,TL,k=int(sys.argv[1]),float(sys.argv[2]),int(sys.argv[3]);n=k*k+1;rng=random.Random(seed);t0=time.time();B=collections.defaultdict(lambda:(-9,));cnt=0
while time.time()-t0<TL:
    E=graph(n,k,rng);z=lp(n,k,E,-np.ones(n))
    if -z.fun<k*k-1e-6:continue
    x=lp(n,k,E,np.array([rng.gauss(0,1) for _ in range(n)]),k*k).x;s=np.sort(x[:n])
    if s[0]>1e-6 or s[1]<.05:continue
    small=int(np.argmin(x[:n]));P=[(x[i],x[n+i],x[2*n+i]) for i in range(n)];cnt+=1
    for eps in(.02,.05):
        fix=(eps,eps)
        for h in(.005,.02,.06):
            for _ in range(4):
                th=np.zeros(n);th[small]=rng.choice([0,rng.uniform(-.78,.78),.4,-.4,.15,-.15]);S=rng.sample(range(n),rng.choice([1,2,4,n]))
                for i in S:
                    if i!=small:th[i]=rng.choice([1,-1])*h*rng.choice([1,rng.random()])
                b=local(P,th,k);v=(b-k*k)
                if b>0:
                    # hill climb
                    for _ in range(25):
                        q=th.copy();i=rng.randrange(n);q[i]=rng.uniform(-.78,.78) if i==small else rng.uniform(-h,h)
                        if np.abs(np.delete(q,small)).max()<h/2:continue
                        w=local(P,q,k)-k*k
                        if w>v:v,th=w,q
                    if v>B[eps,h][0]:B[eps,h]=(v,np.round(th,3).tolist(),small)
print(cnt);[print(a,'%.6f'%v[0],v[1:]) for a,v in sorted(B.items())]
