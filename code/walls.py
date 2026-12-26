# Random tests of Theorems 9, 11 and 24, and the constants in Theorem 25. Floating point.
import numpy as np
from math import *
rng=np.random.default_rng(5)
# 1. free intervals: random groups of vertices in the corner triangles (each square given by its inner vertex); worst case: squares extend to the outside
def runs(ok,dx):
    m=r=0
    for v in ok:
        r=r+1 if v else 0;m=max(m,r)
    return m*dx
def beta(name,c,s):
    if c<s:c,s=s,c
    u=c+s
    return dict(adj=(1-s)*(1-c)/(1+s*c),opp=(1-c)*(u-1)/(s+2*c),three=(1-c)*(c+s-s*s)/(c+s+s*s*c),four=1-1/u)[name]
worst={}
G=1201
for it in range(6000):
    t=rng.uniform(.02,pi/2-.02);c,s=cos(t),sin(t);u=c+s;h=u-1
    name,C=[('adj',('LL','UL')),('adj',('LL','LR')),('opp',('LL','UR')),('opp',('UL','LR')),('three',('LL','UL','LR')),('three',('UL','UR','LR')),('four',('LL','UL','LR','UR')),('single',('LL','UR'))][it%8]
    g=(np.arange(G)+.5)*u/G;V=np.zeros((2,G)) 
    I={}
    for k in C:
        a,b=(s,c) if k in('LL','UR') else (c,s)
        n=1 if name=='single' and k=='UR' else rng.integers(1,6)
        l=rng.random(n);l=np.where(rng.random(n)<.3,np.round(l*4)/4,l);sl=np.where(rng.random(n)<.8,1,rng.random(n))
        r=a*l*sl;q=b*(1-l)*sl
        X=u-g if 'R' in k else g;Y=u-g if k[0]=='U' else g
        V[0]+=np.max((X[None]<r[:,None])*q[:,None],0);V[1]+=np.max((Y[None]<q[:,None])*r[:,None],0)
    b=0 if name=='single' else beta(name,c,s)
    m=max(runs(v<=h+b+1e-9,u/G) for v in V)-(1-b)
    worst[name]=min(worst.get(name,9),m)
print('slack of the free interval (>= about -0.002 from the grid):',{k:round(v,4) for k,v in worst.items()})
# 2. wall waste on random packings, raster
def tilt_pack(n,tmin,J):
    S=[]
    tries=0
    while len(S)<n and tries<4000:
        tries+=1;i=len(S);t=0 if i<J else rng.uniform(tmin,pi/2-tmin);d=rng.uniform(.05,.3);u=cos(t)+sin(t);w=d*u/2
        x,y=rng.uniform(w,1-w,2)
        if rng.random()<.8:
            k=rng.integers(4);x,y=[(w,y),(1-w,y),(x,w),(x,1-w)][k]
        P=(x,y,d,t);ok=True
        for q in S:
            for A,B in((P,q),(q,P)):pass
            def sep(A,B):
                for e in(A[3],A[3]+pi/2):
                    D=abs((B[0]-A[0])*cos(e)+(B[1]-A[1])*sin(e));f=B[3]-e
                    if D>=A[2]/2+B[2]/2*(abs(cos(f))+abs(sin(f))):return True
                return False
            if not(sep(P,q) or sep(q,P)):ok=False;break
        if ok:S.append(P)
    return S
mn=9;R=600;gx=(np.arange(R)+.5)/R;X,Y=np.meshgrid(gx,gx)
for it in range(250):
    J=int(rng.integers(0,5));tm=rng.uniform(.05,.78);S=tilt_pack(10,tm,J);N=len(S)-min(J,len(S));m=sin(tm)*cos(tm)
    if N<1:continue
    cov=np.zeros((R,R),bool)
    for x,y,d,t in S:
        a=(X-x)*cos(t)+(Y-y)*sin(t);b=-(X-x)*sin(t)+(Y-y)*cos(t);cov|=(abs(a)<d/2)&(abs(b)<d/2)
    Su=sum(q[2] for q in S[:J])
    if Su>=2:continue
    for w in((2-Su)/(N/m+4),):
        st=(X<w)|(X>1-w)|(Y<w)|(Y>1-w);W=(st&~cov).mean();mn=min(mn,W-m*(2-Su)**2/(N+4*m))
print('wall waste minus bound, minimum',mn)
# 3. bounds from Theorem 24 if J squares are upright
for T in(10,20,30,45):
    m=sin(radians(T))*cos(radians(T));print(T,[round(max(S+sqrt(max(0,(10-J)*(1-(S*S/J if J else 0)-m*(2-S)**2/(10-J+4*m)))) for S in (np.linspace(0,min(2,sqrt(J)),4000) if J else [0.])),4) for J in range(6)])
print('t0',degrees(asin(2*10/36)/2),'t1',degrees(asin(.75)/2), '3/cos t0',3/cos(asin(20/36)/2))
