"""Random test of Theorem 53: m = 5, ..., 8 squares with any tilts, random order graphs, linear programs. Needs scipy."""
import numpy as np
from scipy.optimize import linprog
R=np.random.default_rng(3);FF={5:2,6:7/3,7:2.5,8:8/3}
for m,f in FF.items():
    w=-9;mu=m-2*f
    for _ in range(4000):
        gr=R.random()<.6;c=R.integers(0,4,(m,2))+1e-3*R.random((m,2)) if gr else R.random((m,2))*3;u=1+(R.random(m)<.7)*R.random(m)*(2**.5-1);B=(u+1/u)/2;A=[];b=[]
        for i in range(m):
            for a in(0,1):
                r=np.zeros(3*m);r[i]=u[i];r[m*(a+1)+i]=1;A.append(r);b.append(1)
            for j in range(i):
                a=int(abs(c[i,1]-c[j,1])>abs(c[i,0]-c[j,0]));x,h=(i,j) if c[i,a]<c[j,a] else (j,i);r=np.zeros(3*m);r[x]=B[x];r[h]=B[h]-u[h];r[m*(a+1)+x]=1;r[m*(a+1)+h]=-1;A.append(r);b.append(0)
        z=linprog(-np.r_[np.ones(m),np.zeros(2*m)],A_ub=np.array(A),b_ub=b,method='highs');s=z.x[:m];q=np.sort(s*(1-1/u))[::-1];k=int(mu+1e-9);w=max(w,-z.fun-f-q[:k].sum()-(mu-k)*(q[k] if k<m else 0))
    print(m,'weight sum %.3f'%mu,'largest violation %.2e'%w)
