# exact trigonometry near the grid: start from the first-order optimum, tenth square of fixed size e and tilt tau, optimise the tilts of the others
import sys,numpy as np,inspect,random
from nearzero_tilted import solve
from attack import local
from scipy.optimize import linprog
exec(inspect.getsource(local).replace('tr=.35','tr=.12;c0=c.copy()').replace('bd.append((max(0,c[i,q]-tr),c[i,q]+tr))','bd.append((fix if (q==2 and i==n-1) else (max(0,c0[i,q]-tr),c0[i,q]+tr)))'))
k=int(sys.argv[1]);rng=random.Random(5)
for v in ({3:((1,1),(1,0),(0,0)),4:((1,1),)}[k]):
    for tau in(.03,.08,.15,.3):
        f,x,N=solve(k,*v,tau,False,full=True)
        for e in(.03,.1,.2):
            P=[]
            for i in range(k):
                for j in range(k):
                    q=4*(i*k+j);s=1+e*x[q];P.append((s,i+.5+e*x[q+1]-s/2,j+.5+e*x[q+2]-s/2))
            P.append((e,v[0]+e*x[4*N]-e/2,v[1]+e*x[4*N+1]-e/2));fix=(e,e);n=N+1
            th=np.zeros(n);th[-1]=tau;b0=b=local(P,th,k)-k*k
            for it in range(260):
                q=th.copy();m=rng.choice([1,1,2,3])
                for _ in range(m):q[rng.randrange(N)]+=rng.choice([1,-1])*10**rng.uniform(-4,-1.3)
                w=local(P,q,k)-k*k
                if w>b+1e-10:b,th=w,q
            print(k,v,'tau %.2f e %.2f first order %.2e | exact, others upright %.2e, others tilted %.2e, largest other tilt %.4f'%(tau,e,f*e,b0,b,np.abs(th[:-1]).max()),flush=True)
