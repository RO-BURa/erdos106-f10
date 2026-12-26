"""Random order graphs of k^2+1 squares: smallest weight of paths that cover all of them (Theorem 40). The largest value is k. Needs scipy."""
import numpy as np,random,sys
from scipy.optimize import linprog
def val(n,k,rng):
    px=list(range(n));py=list(range(n));rng.shuffle(px);rng.shuffle(py)
    p=rng.random();G=[[],[]]
    grid=rng.random()<.6;cx=[rng.randrange(k+1) if grid else rng.random()*k for _ in range(n)];cy=[rng.randrange(k+1) if grid else rng.random()*k for _ in range(n)]
    for i in range(n):
        for j in range(i):
            dx,dy=abs(cx[i]-cx[j]),abs(cy[i]-cy[j]);a=0 if (dx>dy or (dx==dy and rng.random()<p)) else 1
            if rng.random()<.1:a=1-a
            c,q=(cx,px) if a==0 else (cy,py)
            o=(c[i],q[i])<(c[j],q[j]);G[a].append((i,j) if o else (j,i))
    # max sum s, start x_i>=0, x_j>=x_i+s_i, x_i+s_i<=1 (both axes)
    A=[];b=[]
    for a in(0,1):
        for i,j in G[a]:
            r=np.zeros(3*n);r[i]=1;r[n*(a+1)+i]=1;r[n*(a+1)+j]=-1;A.append(r);b.append(0)
        for i in range(n):r=np.zeros(3*n);r[i]=1;r[n*(a+1)+i]=1;A.append(r);b.append(1)
    return -linprog([-1]*n+[0]*(2*n),A_ub=np.array(A),b_ub=b,method='highs').fun
if __name__!="__main__":N0=0
rng=random.Random(1)
for k,N in(((2,4000),(3,6000),(4,1500)) if __name__=="__main__" else ()):
    v=[val(k*k+1,k,rng) for _ in range(N)];print('k',k,'max weight',max(v),'share with exactly k: %.3f'%np.mean([x>k-1e-7 for x in v]))
