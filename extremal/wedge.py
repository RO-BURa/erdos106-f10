# tiny square of size e, one neighbour tilted by rho*e with rho near 1: second-order test with exact trigonometry
import sys,numpy as np,inspect,random
from nz3 import solve
from attack import local
from scipy.optimize import linprog
exec(inspect.getsource(local).replace('tr=.35','tr=.12;c0=c.copy()').replace('bd.append((max(0,c[i,q]-tr),c[i,q]+tr))','bd.append((fix if (q==2 and i==n-1) else (max(0,c0[i,q]-tr),c0[i,q]+tr)))'))
k=int(sys.argv[1]);rng=random.Random(5);N=k*k;n=N+1;import time;t0=time.time();TL=float(sys.argv[2])
V={3:((1,1),(1,0),(0,0)),2:((1,1),(1,0),(0,0))}[k];best={}
jobs=[(v,q,sg,rho,tau) for v in V for q in range(N) for sg in(1,-1) for rho in(.6,.95,1.,1.1) for tau in(0,.04,-.04)];rng.shuffle(jobs)
for v,q0,sg,rho,tau in jobs:
    if time.time()-t0>TL:break
    r=solve(k,*v,tau if tau>=0 else np.pi/2+tau,True,full=True,fixT={q0:sg*rho},tl=20)
    f,x=r[0],r[1]
    for e in(.04,):
        P=[]
        for i in range(k):
            for j in range(k):
                q=4*(i*k+j);s=1+e*x[q];P.append((s,i+.5+e*x[q+1]-s/2,j+.5+e*x[q+2]-s/2))
        P.append((e,v[0]+e*x[4*N]-e/2,v[1]+e*x[4*N+1]-e/2));fix=(e,e)
        th=np.array([e*x[4*q+3] for q in range(N)]+[tau]);b=local(P,th,k)-k*k
        for it in range(60):
            p=th.copy()
            for _ in range(rng.choice([1,1,2])):
                w=rng.randrange(n);p[w]+=rng.choice([1,-1])*10**rng.uniform(-4,-1.6)
            if abs(p[q0])<.5*e:continue
            w=local(P,p,k)-k*k
            if w>b+1e-11:b,th=w,p
        key=(v,rho);val=(b/e**2,f,q0,sg,tau,np.round(th/e,2).tolist())
        if key not in best or val[0]>best[key][0]:best[key]=val
for a in sorted(best):print(a,'max (T-9)/e^2 = %.4f  first order %.4f'%best[a][:2],best[a][2:],flush=True)
