import random,sys,numpy as np,collections
from scipy.optimize import linprog
def graph(n,k,rng):
    p=rng.random();grid=rng.random()<.8
    cx=[rng.randrange(k+1) if grid else rng.random()*k for _ in range(n)];cy=[rng.randrange(k+1) if grid else rng.random()*k for _ in range(n)]
    q=[rng.random() for _ in range(2*n)];E=[]
    fl=rng.choice([0,0,.05,.1])
    for i in range(n):
        for j in range(i):
            dx,dy=abs(cx[i]-cx[j]),abs(cy[i]-cy[j]);a=0 if dx>dy or (dx==dy and rng.random()<p) else 1
            if rng.random()<fl:a=1-a
            c=cx if a==0 else cy;E.append((a,)+((i,j) if (c[i],q[a*n+i])<(c[j],q[a*n+j]) else (j,i)))
    return E
def lp(n,k,E,obj,tot=None):
    A=[];b=[]
    for a,i,j in E:
        r=np.zeros(3*n);r[i]=1;r[n*(a+1)+i]=1;r[n*(a+1)+j]=-1;A.append(r);b.append(0)
    for a in(0,1):
        for i in range(n):r=np.zeros(3*n);r[i]=1;r[n*(a+1)+i]=1;A.append(r);b.append(k)
    kw={}
    if tot is not None:kw=dict(A_eq=np.r_[np.ones(n),np.zeros(2*n)][None],b_eq=[tot])
    return linprog(np.r_[obj,np.zeros(2*n)],A_ub=np.array(A),b_ub=b,method='highs-ds',**kw)
if __name__=='__main__':
    k=int(sys.argv[2]) if len(sys.argv)>2 else 3;n=k*k+1;rng=random.Random(int(sys.argv[1]));C=collections.Counter();t=0;pos={}
    import time;T=time.time();N=0
    while time.time()-T<float(sys.argv[3] if len(sys.argv)>3 else 250):
        N+=1;E=graph(n,k,rng);z=lp(n,k,E,-np.ones(n))
        if -z.fun<k*k-1e-6:continue
        t+=1
        for _ in range(4):
            o=np.array([rng.random() for _ in range(n)]);y=lp(n,k,E,o,k*k)
            if y.status==0:
                v=tuple(np.round(np.sort(y.x[:n]),4));C[v]+=1;pos.setdefault(v,[tuple(np.round(y.x[[i,n+i,2*n+i]],3)) for i in range(n)])
    print(N,t,len(C))
    for v,c in C.most_common(40):print(c,*['%g'%x for x in v])
