# Theorem 26: random test of step 1, and the constants. Floating point.
import numpy as np
from math import *
# A. level sets: a square Q (tilt t) under a square U (tilt s), touching or not: integral of the vertical gap over a set of length l is >= kappa l^2/2
rng=np.random.default_rng(3)
def low(x,cx,cy,d,t):
    v=[(cx+d/2*(a*cos(t)-b*sin(t)),cy+d/2*(a*sin(t)+b*cos(t))) for a,b in((-1,-1),(1,-1),(1,1),(-1,1))]
    lo=np.full_like(x,np.inf);hi=np.full_like(x,-np.inf)
    for i in range(4):
        (p,q),(r,z)=v[i],v[(i+1)%4]
        if abs(p-r)<1e-12:continue
        m=(x>=min(p,r))&(x<=max(p,r));y=q+(z-q)*(x-p)/(r-p);lo[m]=np.minimum(lo[m],y[m]);hi[m]=np.maximum(hi[m],y[m])
    return lo,hi
mn=9
for _ in range(20000):
    s,t=rng.uniform(-pi/4,pi/4,2);d,e=rng.uniform(.2,1.5,2);x=np.linspace(-2,2,4001);cx=rng.uniform(-1,1)
    f=low(x,0,0,d,t)[1];b=low(x,cx,0,e,s)[0];m=np.isfinite(f)&np.isfinite(b)
    if m.sum()<50:continue
    z=np.sort((b-f)[m]);z-=z[0]
    A=np.cumsum(z)*(x[1]-x[0]);l=np.arange(len(z))*(x[1]-x[0]);k=abs(abs(sin(2*t))-abs(sin(2*s)))/2
    if k<1e-3:continue
    mn=min(mn,((A[40:]+2e-3*l[40:])/(k*l[40:]**2/2)).min())
print('gap area / bound, minimum',mn)
# B. constants
def best(n,k,ms):
    r=1-1/np.sqrt(1+2*ms);B=(9,0,0)
    for w in np.linspace(0,.999,2000):
        g=(1-w+w*r)/np.sqrt(1+ms/n);i=g.argmax();v=k*w+sqrt(n)*g[i]
        if v<B[0]:B=(v,w,ms[i],g.argmax())
    return B
ms=np.linspace(0,.5,20001)
for k in(2,3,4,5):print(k,best(k*k+1,k,ms)[:3],sqrt(k*k+1))
u=np.linspace(1,sqrt(2),20001);m=(u*u-1)/2;n=10
# exactly N tilted: T <= 3w + sqrt(J(1-w)^2+N max (1-w/u)^2/(1+m/n))
for N in range(1,11):
    B=(9,)
    for w in np.linspace(0,.6,1201):
        g=((1-w/u)**2/(1+m/n)).max();v=3*w+sqrt((n-N)*(1-w)**2+N*g);B=min(B,(v,w))
    # all tilted ones have sc>=m0 : pure area
    print(N,'%.4f w=%.3f'%B,{T:round(sqrt((n-N)+N/(1+sin(2*radians(T))/2/n)),4) for T in(10,20,30,45)})
# polynomial certificate for the general bound
for k,om,T in((3,.055,3.1541),(2,.118,2.2116)):
    n=k*k+1;G=((T-k*om)/sqrt(n))**2
    c=[G/(2*n),0,G*(1-1/(2*n))-1,2*om,-om*om]
    f=np.polyval(c,u);i=f.argmin();u0=round(u[i],3);A=c[0];q,r=np.polydiv(c,[1,-2*u0,u0*u0]);print(k,'min',f.min(),'u0',u0,'q',q,'r',r,'rest',np.polyval(r,1),np.polyval(r,1.4143),'factor',np.polyval(q,1))
