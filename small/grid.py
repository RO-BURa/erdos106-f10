# limit problem p -> 0: k^2 upright squares near the k x k grid, one tilted square of size 1 (units of p) at a crossing. maximise 1 + sum u
import numpy as np,sys
from scipy.optimize import milp,LinearConstraint,Bounds
from scipy.sparse import csr_matrix
def solve(k,r,c,t,BM=12.,diag=True):
    N=k*k;U=lambda i,j:i*k+j;X=lambda i,j:N+i*k+j;Y=lambda i,j:2*N+i*k+j;px,py=3*N,3*N+1;nb=3*N+2;rows=[];b=[]
    C,S=np.cos(t),np.sin(t);w=(C+S)/2;nv=[nb]
    def le(d,rhs):rows.append(d);b.append(rhs)
    def add(*ds):
        d={}
        for q in ds:
            for a,v in q.items():d[a]=d.get(a,0)+v
        return d
    neg=lambda d:{a:-v for a,v in d.items()}
    def alt(opts):                                       # at least one of the constraints d<=rhs
        z=[]
        for d,rhs in opts:
            v=nv[0];nv[0]+=1;z.append(v);le(add(d,{v:BM}),rhs+BM)
        le({v:-1 for v in z},-1)
    for i in range(k):
        le({X(i,0):-1},0);le({X(i,k-1):1,U(i,k-1):1},0);le({Y(0,i):-1},0);le({Y(k-1,i):1,U(k-1,i):1},0)
        for j in range(k-1):le({X(i,j):1,U(i,j):1,X(i,j+1):-1},0);le({Y(j,i):1,U(j,i):1,Y(j+1,i):-1},0)
    q={}
    for i in range(0,k+1):
        for j in range(0,k+1):                           # crossing between rows i-1,i and columns j-1,j
            A=({X(i-1,j-1):1,U(i-1,j-1):1},{Y(i-1,j-1):1,U(i-1,j-1):1}) if i>0 and j>0 else None
            B=({X(i-1,j):1},{Y(i-1,j):1,U(i-1,j):1}) if i>0 and j<k else None
            Cc=({X(i,j-1):1,U(i,j-1):1},{Y(i,j-1):1}) if i<k and j>0 else None
            D=({X(i,j):1},{Y(i,j):1}) if i<k and j<k else None
            if diag and A and D and 0<i<k and 0<j<k:alt([(add(A[0],neg(D[0])),0),(add(A[1],neg(D[1])),0)]);alt([(add(Cc[0],neg(B[0])),0),(add(B[1],neg(Cc[1])),0)])
            if (i,j)==(r,c):
                P={px:1};Q={py:1}
                if i==0:le({py:-1},-w)
                if i==k:le({py:1},-w)
                if j==0:le({px:-1},-w)
                if j==k:le({px:1},-w)
                sc=lambda d,f:{a:v*f for a,v in d.items()}
                if A:alt([(add(A[0],neg(P)),-w),(add(A[1],neg(Q)),-w),(add(sc(A[0],C),sc(A[1],S),{px:-C,py:-S}),-.5)])
                if D:alt([(add(neg(D[0]),P),-w),(add(neg(D[1]),Q),-w),(add(sc(D[0],-C),sc(D[1],-S),{px:C,py:S}),-.5)])
                if B:alt([(add(neg(B[0]),P),-w),(add(B[1],neg(Q)),-w),(add(sc(B[0],-S),sc(B[1],C),{px:S,py:-C}),-.5)])
                if Cc:alt([(add(Cc[0],neg(P)),-w),(add(neg(Cc[1]),Q),-w),(add(sc(Cc[0],S),sc(Cc[1],-C),{px:-S,py:C}),-.5)])
    n=nv[0];ri=[];ci=[];v=[]
    for a,d in enumerate(rows):
        for q_,x in d.items():ri.append(a);ci.append(q_);v.append(x)
    cst=np.zeros(n);cst[:N]=-1;lo=np.r_[np.full(nb,-BM/3),np.zeros(n-nb)];hi=np.r_[np.full(nb,BM/3),np.ones(n-nb)]
    z=milp(cst,constraints=LinearConstraint(csr_matrix((v,(ri,ci)),shape=(len(rows),n)),-np.inf,b),bounds=Bounds(lo,hi),integrality=np.r_[np.zeros(nb),np.ones(n-nb)],options=dict(time_limit=100,mip_rel_gap=1e-9))
    return 1-z.fun,z
if __name__=='__main__':
    for k in(2,3,4):
        for t in(.1,.3,.6,np.pi/4):
            o=[]
            for r in range(k+1):
                for c in range(k+1):
                    if r+c<=k:
                        e,z=solve(k,r,c,t);o.append('%d%d:%+.4f%s'%(r,c,e,'' if z.status==0 else '?'))
            print('k',k,'t %.2f'%t,' '.join(o),flush=True)
