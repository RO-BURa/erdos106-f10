"""Nine unit squares of the 3x3 grid with small tilts t_i, a tenth square of size of the same order at a grid vertex: first-order problem."""
import numpy as np,sys
from scipy.optimize import milp,LinearConstraint,Bounds
def solve(k,vx,vy,BM=30.,ef=None):
    N=k*k;I=lambda i,j:i*k+j;S=lambda q:4*q;X=lambda q:4*q+1;Y=lambda q:4*q+2;T=lambda q:4*q+3;e=4*N;ex,ey=e+1,e+2;nb=e+3;R=[];nv=nb
    def le(d,r=0):R.append((d,r))
    # edges to first order; left edge of q at height h (from its centre): X - S/2 - T*h ; right: X + S/2 - T*h ; bottom at w: Y - S/2 + T*w ; top: Y + S/2 + T*w
    def E(q,side,h):
        return {X(q):1,S(q):(.5 if side=='R' else -.5),T(q):-h} if side in 'LR' else {Y(q):1,S(q):(.5 if side=='T' else -.5),T(q):h}
    def sub(a,b):
        d=dict(a)
        for c,v in b.items():d[c]=d.get(c,0)-v
        return d
    for i in range(k):
        for j in range(k):
            q=I(i,j)
            for h in(-.5,.5):
                if i==0:le(sub({},E(q,'L',h)))
                else:le(sub(E(I(i-1,j),'R',h),E(q,'L',h)))
                if i==k-1:le(E(q,'R',h))
                if j==0:le(sub({},E(q,'B',h)))
                else:le(sub(E(I(i,j-1),'T',h),E(q,'B',h)))
                if j==k-1:le(E(q,'T',h))
    def alt(o):
        nonlocal nv
        z=[]
        for d,r in o:z.append(nv);nv+=1;le({**d,z[-1]:BM},r+BM)
        le({v:-1 for v in z},-1)
    for i in range(k-1):
        for j in range(k-1):
            a,b=I(i,j),I(i+1,j+1);alt([(sub(E(a,'R',.5),E(b,'L',-.5)),0),(sub(E(a,'T',.5),E(b,'B',-.5)),0)])
            a,b=I(i,j+1),I(i+1,j);alt([(sub(E(a,'R',-.5),E(b,'L',.5)),0),(sub(E(b,'T',-.5),E(a,'B',.5)),0)])
    # tenth square: corner (ex,ey), side e, relative to the vertex (vx,vy)
    if vx==0:le({ex:-1})
    if vx==k:le({ex:1,e:1})
    if vy==0:le({ey:-1})
    if vy==k:le({ey:1,e:1})
    for i,j,cx,cy in((vx-1,vy-1,'R','T'),(vx,vy-1,'L','T'),(vx-1,vy,'R','B'),(vx,vy,'L','B')):
        if not(0<=i<k and 0<=j<k):continue
        q=I(i,j);h=.5 if cy=='T' else -.5;w=.5 if cx=='R' else -.5;A=E(q,cx,h);B=E(q,cy,w)
        alt([(sub(A,{ex:1}) if cx=='R' else sub({ex:1,e:1},A),0),(sub(B,{ey:1}) if cy=='T' else sub({ey:1,e:1},B),0)])
    A=np.zeros((len(R),nv));b=np.zeros(len(R))
    for r,(d,q) in enumerate(R):
        for c,v in d.items():A[r,c]+=v
        b[r]=q
    c=np.zeros(nv);c[0:4*N:4]=-1;c[e]=-1;out=[]
    for q in range(N):
        for sg in(1,-1):
            lb=np.full(nv,-BM/6);ub=np.full(nv,BM/6);lb[nb:]=0;ub[nb:]=1;lb[e]=0;lb[3:4*N:4]=-1;ub[3:4*N:4]=1;lb[T(q)]=ub[T(q)]=sg
            if ef is not None:lb[e]=ub[e]=ef
            z=milp(c,constraints=LinearConstraint(A,-np.inf,b),bounds=Bounds(lb,ub),integrality=np.r_[np.zeros(nb),np.ones(nv-nb)],options=dict(time_limit=60));out.append((-z.fun,q,sg,z.x[e],z.status))
    return max(out)
if __name__=='__main__':
    k=int(sys.argv[1])
    for v in((0,0),(1,0),(1,1))+(((1,2),(2,2),(2,0)) if k==4 else ()):print(k,v,[(ef,round(float(solve(k,*v,ef=ef)[0]),4)) for ef in(0,.05,.25,.5,.75,.95,1,1.05,1.25,1.5,2,3)],flush=True)
