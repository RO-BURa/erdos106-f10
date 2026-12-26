# numerical check of every inequality used in the proof of Theorem 14 (grids, floating point)
import numpy as np
r2=2**.5;Es=2*(r2-1)/3;sq=np.linspace(0,1,401)
worst={}
def chk(name,slack):
    m=float(np.min(slack));worst[name]=min(worst.get(name,9e9),m)
def parts(a,b):
    # F(sigma,tau)=ab s t+phi+ +psi+ ; brute maximum on the triangle
    S,T=np.meshgrid(sq,sq);ok=S+T<=1+1e-12
    ph=np.maximum((a*(1-S)+2)**2/(4*(1+a/b))-1,0);ps=np.maximum((b*(1-T)+2)**2/(4*(1+b/a))-1,0)
    return np.max((a*b*S*T+ph+ps)[ok])
for t in np.linspace(.01,np.pi/4,60):
    c,s=np.cos(t),np.sin(t);u=c+s
    for K in np.linspace(.02,r2,60):
        a,b=K*s,K*c
        chk('A: sum of gains <= ab/4, K<=sqrt2',a*b/4-parts(a,b))
        chk('A: inside square side <= 1/2',.5-a*b/(a+b))
        for x,y in((a,b),(b,a)):
            chk('A: y(x+8)<=12',12-y*(x+8));chk('two stacked',16+12*x/y-8*y-4*x-2*x*y-x*x)
        E=min(K*(1-1/u),K-K*K*(u*u+1)/4);chk('A: bound',Es-E)
    for K in np.linspace(r2,2,200):
        if K-K*K/2<=Es or K*(1-1/u)<=Es or K-(u*u+1)/2<=Es:continue
        a,b=K*s,K*c;need=(r2-1)/6
        chk('B: gains <= ab/2-need',a*b/2-need-parts(a,b));chk('B: ab>=.5',a*b-.5);chk('B: inside <=1/2',.5-a*b/(a+b))
        chk('B: three stacked',3*(1-b/3)**2-a*b/2)
        for x,y in((a,b),(b,a)):chk('two stacked',16+12*x/y-8*y-4*x-2*x*y-x*x)
for k,v in worst.items():print('%-42s min slack %.6f'%(k,v))
print('constant',Es,'k=3 bound',3+Es/3,'k=2',2+Es/2)
