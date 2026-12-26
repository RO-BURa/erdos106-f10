# Theorem 29 on grids, and the same idea for Corollary 11a. Floating point.
import numpy as np
from math import *
from scipy.optimize import minimize
u=np.linspace(1,sqrt(2),4001);m=(u*u-1)/2
def E(N,mu,e,k=3,c=None,kap=None):
    al=(5-N)/(4*N) if c is None else c
    C=k*k-2*k*k*e+(k*k+1)*e*e
    g=((mu*(1-1/u)+2*e)**2/(4*(1+al*m))-e*e)
    if kap: C-=max(0,e-kap)**2
    return (C+N*g.max())/(2*e+mu),u[g.argmax()]
for k in(3,):
  for N in(1,2,3,4):
    best=min((E(N,mu,e,k)[0],mu,e) for mu in np.linspace(.0,2.5,126) for e in np.linspace(.85,1.02,86))
    old=min((E(N,mu,1.,k)[0],mu) for mu in np.linspace(0,2.5,251))
    r=E(N,best[1],best[2],k);W=k*k-2*k*k*best[2]+(k*k+1)*best[2]**2-2*best[2]*best[0]
    print(N,'E %.4f total %.4f mu %.2f e %.3f'%(best[0],k+best[0]/k,best[1],best[2]),'old',round(old[0],4),'u*',r[1],'K dev<=',sqrt(max(W,0)))
# one tilted, corners entered j, centre e
def one(beta,j,k=3):
    out=0
    for uu in np.linspace(1.0005,sqrt(2),600):
        mm=(uu*uu-1)/2;t=np.arctan2(1,1)-np.arccos(min(1,uu/sqrt(2)));c,s=cos(t),sin(t);b=beta(c,s)
        K=np.linspace(.05,1.41,1400);e=np.linspace(.8,1.05,126)[:,None]
        B=K+(k*k*(1-e)**2-K*K*(1+(8-j)*mm/4))/(2*e);F=np.minimum(b*K,B.min(0));out=max(out,F.max())
    return out
for n,b,j in(('adj',lambda c,s:(1-s)*(1-c)/(1+s*c),2),('three',lambda c,s:(1-c)*(c+s-s*s)/(c+s+s*s*c),3),('four',lambda c,s:1-1/(c+s),4)):
    v=one(b,j);print(n,v,3+v/3)
