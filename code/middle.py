"""Test of Theorem 40: random order graphs and random tilts. The largest total that the conditions for pairs allow is compared with
k^2 + (sum of the (k-1)^2 largest s(1-1/u)). Units of 1/k. Needs scipy."""
import numpy as np,random
from scipy.optimize import linprog
def run(k,rng):
    n=k*k+1;p=rng.random();grid=rng.random()<.7
    cx=[rng.randrange(k+1) if grid else rng.random()*k for _ in range(n)];cy=[rng.randrange(k+1) if grid else rng.random()*k for _ in range(n)]
    q=[rng.random() for _ in range(2*n)];u=np.array([1+rng.choice([0,1,1])*rng.random()*(2**.5-1) for _ in range(n)]);B=(u+1/u)/2;A=[];b=[]
    for i in range(n):
        for a in(0,1):
            r=np.zeros(3*n);r[i]=u[i];r[n*(a+1)+i]=1;A.append(r);b.append(k)                 # start + s u <= k
        for j in range(i):
            dx,dy=abs(cx[i]-cx[j]),abs(cy[i]-cy[j]);a=0 if dx>dy or (dx==dy and rng.random()<p) else 1
            if rng.random()<.1:a=1-a
            c=cx if a==0 else cy;f,g=(i,j) if (c[i],q[a*n+i])<(c[j],q[a*n+j]) else (j,i)
            r=np.zeros(3*n);r[n*(a+1)+f]=1;r[f]+=B[f];r[g]+=B[g]-u[g];r[n*(a+1)+g]=-1;A.append(r);b.append(0) # end_g - start_f >= beta_f+beta_g
    z=linprog(-np.r_[np.ones(n),np.zeros(2*n)],A_ub=np.array(A),b_ub=b,method='highs');s=z.x[:n]
    return -z.fun-k*k-np.sort(s*(1-1/u))[::-1][:(k-1)**2].sum(),-z.fun-k*k
if __name__=='__main__':
    rng=random.Random(2)
    for k,N in((2,5000),(3,5000),(4,800)):
        v=[run(k,rng) for _ in range(N)];print('k',k,'largest violation %.2e'%max(x for x,_ in v),'largest excess %.4f'%max(y for _,y in v))
