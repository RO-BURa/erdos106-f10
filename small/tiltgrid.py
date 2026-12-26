# limit p -> 0 with nine (k^2) big squares that may tilt by angles of order p: first-order problem, linear in (u, centre, tilt)
import numpy as np,sys
from scipy.optimize import milp,LinearConstraint,Bounds
from scipy.sparse import csr_matrix
def solve(k,r,c,t,BM=8.,tilts=True,tl=200,lim=3.):
    N=k*k;U=lambda i,j:i*k+j;X=lambda i,j:N+i*k+j;Y=lambda i,j:2*N+i*k+j;T=lambda i,j:3*N+i*k+j;px,py=4*N,4*N+1;nb=4*N+2;rows=[];b=[]
    C,S=np.cos(t),np.sin(t);w=(C+S)/2;nv=[nb]
    def add(*ds):
        d={}
        for f,q in ds:
            for a,v in q.items():d[a]=d.get(a,0)+f*v
        return d
    def le(d,rhs):rows.append(d);b.append(rhs)
    def alt(o):
        z=[]
        for d,rhs in o:
            v=nv[0];nv[0]+=1;z.append(v);le(add((1,d),(BM,{v:1})),rhs+BM)
        le({v:-1 for v in z},-1)
    # corner (sx,sy) of square (i,j): deviation from its grid position
    cx=lambda i,j,sx,sy:{X(i,j):1,U(i,j):sx/2,T(i,j):-sy/2}
    cy=lambda i,j,sx,sy:{Y(i,j):1,U(i,j):sy/2,T(i,j):sx/2}
    for i in range(k):
        for s in(-1,1):
            le(add((-1,cx(i,0,-1,s))),0);le(cx(i,k-1,1,s),0);le(add((-1,cy(0,i,s,-1))),0);le(cy(k-1,i,s,1),0)
            for j in range(k-1):
                le(add((1,cx(i,j,1,s)),(-1,cx(i,j+1,-1,s))),0);le(add((1,cy(j,i,s,1)),(-1,cy(j+1,i,s,-1))),0)
    for i in range(k+1):
        for j in range(k+1):
            Q={}
            for n,a,e,sx,sy in(('A',i-1,j-1,1,1),('B',i-1,j,-1,1),('C',i,j-1,1,-1),('D',i,j,-1,-1)):
                if 0<=a<k and 0<=e<k:Q[n]=(cx(a,e,sx,sy),cy(a,e,sx,sy),sx,sy)
            if len(Q)==4:
                alt([(add((1,Q['A'][0]),(-1,Q['D'][0])),0),(add((1,Q['A'][1]),(-1,Q['D'][1])),0)])
                alt([(add((1,Q['C'][0]),(-1,Q['B'][0])),0),(add((1,Q['B'][1]),(-1,Q['C'][1])),0)])
            if (i,j)==(r,c):
                if i==0:le({py:-1},-w)
                if i==k:le({py:1},-w)
                if j==0:le({px:-1},-w)
                if j==k:le({px:1},-w)
                for tx,ty,sx,sy in Q.values():
                    a,e=(C,S) if sx==sy else (S,C)
                    alt([(add((sx,tx),(-sx,{px:1})),-w),(add((sy,ty),(-sy,{py:1})),-w),(add((sx*a,tx),(sy*e,ty),(-sx*a,{px:1}),(-sy*e,{py:1})),-.5)])
    n=nv[0];ri=[];ci=[];v=[]
    for a,d in enumerate(rows):
        for q_,x_ in d.items():ri.append(a);ci.append(q_);v.append(x_)
    cst=np.zeros(n);cst[:N]=-1;lo=np.r_[np.full(nb,-lim),np.zeros(n-nb)];hi=np.r_[np.full(nb,lim),np.ones(n-nb)]
    if not tilts:lo[3*N:4*N]=hi[3*N:4*N]=0
    z=milp(cst,constraints=LinearConstraint(csr_matrix((v,(ri,ci)),shape=(len(rows),n)),-np.inf,b),bounds=Bounds(lo,hi),integrality=np.r_[np.zeros(nb),np.ones(n-nb)],options=dict(time_limit=tl,mip_rel_gap=1e-7))
    return 1-z.fun,1-z.mip_dual_bound,z
if __name__=='__main__':
    from multiprocessing import Pool
    J=[(2,1,1,.1),(2,1,1,.3),(3,1,1,.02),(3,1,1,.1),(3,1,1,.2),(3,1,1,.3),(3,1,1,.5),(3,1,1,.7853),(3,0,1,.1),(3,0,2,.1),(3,0,0,.1),(4,1,1,.15)]
    def show(a,z):print(a,'max %.6f bound %.6f'%z[:2],z[2].status,'max |tilt| %.4f'%abs(z[2].x[3*a[0]**2:4*a[0]**2]).max(),flush=True)
    with Pool(2) as q:
        for a,z in zip(J,q.starmap(solve,J,chunksize=1)):show(a,z)
