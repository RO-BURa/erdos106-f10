import sys,random,time,numpy as np,collections,inspect
from attack import local
from tight import graph,lp
from lines import stab
from scipy.optimize import linprog
exec(inspect.getsource(local).replace('tr=.35','tr=.08;c0=c.copy()').replace('bd.append((max(0,c[i,q]-tr),c[i,q]+tr))','bd.append((max(0,c0[i,q]-tr),c0[i,q]+tr))'))
seed,TL,k=int(sys.argv[1]),float(sys.argv[2]),int(sys.argv[3]);n=k*k+1;rng=random.Random(seed);t0=time.time();h=.04;out=[];cnt=0
def f(P,th):return (local(P,th*h,k)-k*k)/h**2/np.abs(th).max()**2
while time.time()-t0<TL:
    E=graph(n,k,rng);z=lp(n,k,E,-np.ones(n))
    if -z.fun<k*k-1e-6:continue
    x=lp(n,k,E,np.array([rng.gauss(0,1) for _ in range(n)]),k*k).x;P=[(x[i],x[n+i],x[2*n+i]) for i in range(n)]
    if x[:n].min()<.05 or stab(P,k)<k+1e-6:continue
    cnt+=1;I=np.eye(n);s=[(max((f(P,sg*I[i]),sg) for sg in(1,-1)),i) for i in range(n)];s.sort(reverse=True)
    th=I[s[0][1]]*s[0][0][1];b=s[0][0][0];b1=b
    if b<-.02:continue
    for _ in range(120):
        q=th.copy();i=rng.randrange(n);q[i]=rng.choice([0,rng.uniform(-1,1),q[i]+rng.gauss(0,.2),1,-1]);q=np.clip(q,-1,1)
        if np.abs(q).max()<.3:continue
        v=f(P,q)
        if v>=b:b,th=v,q
    out.append((b,b1,np.round(th,2),P))
out.sort(key=lambda o:-o[0]);print(cnt,'special packings,',len(out),'soft ones; best second-order value %.5f'%(out[0][0] if out else -9))
for b,b1,th,P in out[:4]:print('%.5f single %.5f'%(b,b1),[float(a) for a in th],[tuple(float(a) for a in np.round(p,3)) for p in P])
