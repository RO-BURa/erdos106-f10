"""Grid with a tiny tenth square of tilt tau (size 1 after scaling) at the vertex (vx,vy). The other squares may change size, move and tilt, all to first order.
Largest value of 1 + sum of the changes of the sides; free=False keeps the other squares upright (Theorem 21)."""
import numpy as np,sys,time
from scipy.optimize import milp,LinearConstraint,Bounds
def solve(k,vx,vy,tau,free=True,BM=24.,tl=120,full=False,diag='all',fixT=None):
    N=k*k;I=lambda i,j:i*k+j;S=lambda q:4*q;X=lambda q:4*q+1;Y=lambda q:4*q+2;T=lambda q:4*q+3;px,py=4*N,4*N+1;nb=4*N+2;R=[];nv=nb;C,Sn=np.cos(tau),np.sin(tau);w=(C+Sn)/2
    def le(d,r=0):R.append((d,r))
    def E(q,side,h):return {X(q):1,S(q):(.5 if side=='R' else -.5),T(q):-h} if side in 'LR' else {Y(q):1,S(q):(.5 if side=='T' else -.5),T(q):h}
    def com(*z):
        d={}
        for f,a in z:
            for c,v in a.items():d[c]=d.get(c,0)+f*v
        return d
    def alt(o):
        nonlocal nv
        z=[]
        for d,r in o:z.append(nv);nv+=1;le({**d,z[-1]:BM},r+BM)
        le({v:-1 for v in z},-1)
    for i in range(k):
        for j in range(k):
            q=I(i,j)
            for h in(-.5,.5):
                if i==0:le(com((-1,E(q,'L',h))))
                else:le(com((1,E(I(i-1,j),'R',h)),(-1,E(q,'L',h))))
                if i==k-1:le(E(q,'R',h))
                if j==0:le(com((-1,E(q,'B',h))))
                else:le(com((1,E(I(i,j-1),'T',h)),(-1,E(q,'B',h))))
                if j==k-1:le(E(q,'T',h))
    for i in range(k-1):
        for j in range(k-1):
            if diag=='none' or (diag=='here' and (i+1,j+1)!=(vx,vy)):continue
            a,b=I(i,j),I(i+1,j+1);alt([(com((1,E(a,'R',.5)),(-1,E(b,'L',-.5))),0),(com((1,E(a,'T',.5)),(-1,E(b,'B',-.5))),0)])
            a,b=I(i,j+1),I(i+1,j);alt([(com((1,E(a,'R',-.5)),(-1,E(b,'L',.5))),0),(com((1,E(b,'T',-.5)),(-1,E(a,'B',.5))),0)])
    P={px:1};Q={py:1}
    if vx==0:le({px:-1},-w)
    if vx==k:le({px:1},-w)
    if vy==0:le({py:-1},-w)
    if vy==k:le({py:1},-w)
    if vx>0 and vy>0:
        q=I(vx-1,vy-1);A,B=E(q,'R',.5),E(q,'T',.5);alt([(com((1,A),(-1,P)),-w),(com((1,B),(-1,Q)),-w),(com((C,A),(Sn,B),(-C,P),(-Sn,Q)),-.5)])
    if vx<k and vy<k:
        q=I(vx,vy);A,B=E(q,'L',-.5),E(q,'B',-.5);alt([(com((-1,A),(1,P)),-w),(com((-1,B),(1,Q)),-w),(com((-C,A),(-Sn,B),(C,P),(Sn,Q)),-.5)])
    if vx<k and vy>0: # lower right square
        q=I(vx,vy-1);A,B=E(q,'L',.5),E(q,'T',-.5);alt([(com((-1,A),(1,P)),-w),(com((1,B),(-1,Q)),-w),(com((-Sn,A),(C,B),(Sn,P),(-C,Q)),-.5)])
    if vx>0 and vy<k: # upper left
        q=I(vx-1,vy);A,B=E(q,'R',-.5),E(q,'B',.5);alt([(com((1,A),(-1,P)),-w),(com((-1,B),(1,Q)),-w),(com((Sn,A),(-C,B),(-Sn,P),(C,Q)),-.5)])
    A=np.zeros((len(R),nv));b=np.zeros(len(R))
    for r,(d,q) in enumerate(R):
        for c,v in d.items():A[r,c]+=v
        b[r]=q
    c=np.zeros(nv);c[0:4*N:4]=-1;lb=np.full(nv,-BM/6);ub=np.full(nv,BM/6);lb[nb:]=0;ub[nb:]=1
    if not free:lb[3:4*N:4]=ub[3:4*N:4]=0
    if fixT:
        for q,v in fixT.items():lb[T(q)]=ub[T(q)]=v
    z=milp(c,constraints=LinearConstraint(A,-np.inf,b),bounds=Bounds(lb,ub),integrality=np.r_[np.zeros(nb),np.ones(nv-nb)],options=dict(time_limit=tl,mip_rel_gap=1e-7))
    return (1-z.fun,z.status,np.abs(z.x[3:4*N:4]).max()) if not full else (1-z.fun,z.x,N)
if __name__=='__main__':
    k=int(sys.argv[1])
    for v in {2:((0,0),(1,0),(1,1)),3:((0,0),(1,0),(2,0),(1,1),(2,1)),4:((1,1),(2,1),(2,2),(1,2))}[k]:
        for tau in(.05,.15,.3,.5,np.pi/4):
            a=solve(k,*v,tau,False);b=solve(k,*v,tau,True);print(k,v,'tau %.2f upright %.5f%s tilts free %.5f%s largest tilt %.2f'%(tau,a[0],'?' if a[1] else '',b[0],'?' if b[1] else '',b[2]),flush=True)
