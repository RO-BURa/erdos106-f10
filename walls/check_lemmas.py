"""Random tests of the ingredients of Theorem 53. This is not part of the proof."""
import numpy as np
R=np.random.default_rng(5)
def poly(x,y,d,t):
    c,s=np.cos(t),np.sin(t);return np.array([[x,y],[x+d*c,y+d*s],[x+d*(c-s),y+d*(s+c)],[x-d*s,y+d*c]])
def clip(P,n,k):                      # part of P with n.p<=k
    if len(P)==0:return P
    v=P@n-k;Q=[]
    for i in range(len(P)):
        j=(i+1)%len(P)
        if v[i]<=0:Q.append(P[i])
        if v[i]*v[j]<0:Q.append(P[i]+(P[j]-P[i])*v[i]/(v[i]-v[j]))
    return np.array(Q).reshape(-1,2)
def ar(P):
    if len(P)<3:return 0.
    x,y=P.T;return abs(np.dot(x,np.roll(y,-1))-np.dot(y,np.roll(x,-1)))/2
def disj(P,Q):
    for A in(P,Q):
        for i in range(4):
            e=A[(i+1)%4]-A[i];n=np.array([e[1],-e[0]])
            if min(Q@n)>=max(P@n)-1e-12 or min(P@n)>=max(Q@n)-1e-12:return True
    return False
ex=np.array([1.,0]);ey=np.array([0,1.])
# 1. half coverage: squares above the line y=0 with side >= DS, tilt against it in [rho,90-rho], q<=DS sin rho, window [0,L]
worst=-9
for _ in range(1500):
    rho=np.radians(R.uniform(8,45));DS=.35;q=R.uniform(.3,1)*DS*np.sin(rho);L=R.uniform(.2,1.2);S=[];x=-1.5
    for k in range(60):
        d=R.uniform(DS,1.1) if R.random()<.7 else DS;t=R.uniform(rho,np.pi/2-rho) if R.random()<.5 else (rho if R.random()<.5 else np.pi/2-rho)
        P=poly(R.uniform(-1.2,L+1.2),0 if R.random()<.8 else R.uniform(0,q),d,t)
        # push to the left as far as possible against the others
        if all(disj(P,Q) for Q in S):
            for st in(.2,.05,.01,.002):
                while P[:,0].max()>-1.5 and all(disj(P-[st,0],Q) for Q in S):P=P-[st,0]
                 
            S.append(P)
    cov=sum(ar(clip(clip(clip(P,ey,q),-ex,0),ex,L)) for P in S);worst=max(worst,cov-(L*q/2+q*q/np.tan(rho)/4))
print('half coverage: largest (covered - bound) %.4f'%worst)
# 2. a convex set outside the square [0,D]^2 meets at most one of the two shortened strips
bad=0
for _ in range(200000):
    D=1.;q=R.uniform(.02,.2);p=np.array([D+R.uniform(0,q),R.uniform(0,D-q)]);r=np.array([R.uniform(0,D-q),D+R.uniform(0,q)]);s=np.linspace(0,1,101)[:,None];z=p*(1-s)+r*s
    if not ((z[:,0]<=D+1e-12)&(z[:,1]<=D+1e-12)).any():bad+=1
print('one strip per square: violations',bad)
# 3. level line: squares that come within w of the wall have disjoint chords at height h; chord and area against the formulas of the program
def area(e,m,K,T):
    e=min(max(e,0),T);p=min(K*m,T/2);b=T-p
    if e<=p:return e*e/(2*m)
    r=p*p/(2*m)
    if e<=b:return r+p/m*(e-p)
    return r+p/m*(b-p)+((T-b)**2-(T-e)**2)/(2*m)
w1=w2=0
for _ in range(20000):
    d,t,y0,w,h=R.uniform(.05,1.8),R.uniform(.002,np.pi/4),R.uniform(0,.2),.2,.45;m=np.sin(t)*np.cos(t);T=d*(np.sin(t)+np.cos(t));P=poly(0,y0,d,t)
    w1=max(w1,abs(ar(clip(P,ey,w))-area(w-y0,m,d/np.cos(t),T)))
    H=1e-6;w2=max(w2,abs(ar(clip(clip(P,ey,h+H),-ey,-h+H))/(2*H)-max(0,min((h-y0)/m,d/np.cos(t),(T-h+y0)/m))))
print('area formula: largest error %.1e, chord formula: %.1e'%(w1,w2))
# 4. common w x w square of a corner square
w3=-9
for _ in range(40000):
    w=.2;d,t,x0,y0=R.uniform(2**.5*w,1.6),R.uniform(0,np.pi/4),R.uniform(0,w),R.uniform(0,w);P=poly(x0+d*np.sin(t),y0,d,t)
    w3=max(w3,(w-x0)*(w-y0)-d*np.sin(t)*(w-y0)-(w-x0)**2*np.tan(t)/2-ar(clip(clip(P,ex,w),ey,w)))
print('common square: largest (bound - area) %.1e'%w3)
# 5. half coverage with squares that cross the line of the side beyond its ends
# squares outside F=[-1,0]x[0,1]: line x=0 is the side of F, window y in [0,1], strip 0<x<q. squares may cross x=0 above y=1 and below y=0
F=poly(-1,0,1.,0);worst=-9;w0=-9
for _ in range(150):
    rho=np.radians(R.uniform(10,45));DS=.35;q=R.uniform(.3,1)*DS*np.sin(rho);S=[]
    for k in range(45):
        d=R.uniform(DS,1.1) if R.random()<.5 else DS;t=R.choice([rho,np.pi/2-rho,R.uniform(rho,np.pi/2-rho)])
        # first ones near the two ends
        y=R.uniform(-1.3,1.6);x=R.uniform(-.8,.6);P=poly(x,y,d,t)
        if not disj(P,F) or any(not disj(P,Q) for Q in S):continue
        for st in(.1,.03,.01,.002):                          # move towards the window centre / the side of F
            for rep in range(25):
                mv=np.array([-st,0]) if R.random()<.5 else np.array([0,st*np.sign(.5-P[:,1].mean())])
                if disj(P+mv,F) and all(disj(P+mv,Q) for Q in S):P=P+mv
        S.append(P)
    def inside(P):return ar(clip(clip(clip(clip(P,ex,q),-ex,0),ey,1.),-ey,0))
    cov=sum(inside(P) for P in S);ct=1/np.tan(rho);worst=max(worst,cov-(q/2+q*q*ct/4+q*q*ct));w0=max(w0,(cov-q/2)/(q*q*ct))
print('with crossing squares: largest (covered - bound) %.4f, largest excess in units of q^2 cot rho: %.3f (bound 1.25)'%(worst,w0))
