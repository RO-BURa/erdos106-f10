# 3x3 pattern of nine upright squares and one tilted square of side K in [K0,K1] (big square [0,3]^2), P anywhere, all separations allowed. Maximise the total.
import numpy as np,sys
from scipy.optimize import milp,LinearConstraint,Bounds
from scipy.sparse import csr_matrix
def solve(t,K0,K1,k=3,tl=120,cuts=True,force=None):
    N=k*k;D=lambda i,j:i*k+j;X=lambda i,j:N+i*k+j;Y=lambda i,j:2*N+i*k+j;PX,PY,KK=3*N,3*N+1,3*N+2;nv=[3*N+3];rows=[];b=[]
    C,S=np.cos(t),np.sin(t);w=(C+S)/2;M=2.*k
    le=lambda d,h:(rows.append(d),b.append(h))
    def alt(o,names=None):
        z=[]
        for d,h,m in o:
            v=nv[0];nv[0]+=1;z.append(v);e=dict(d);e[v]=m;le(e,h+m)
        le({v:-1 for v in z},-1);return z
    for i in range(k):
        le({X(i,k-1):1,D(i,k-1):1},k);le({Y(k-1,i):1,D(k-1,i):1},k)
        for j in range(k-1):le({X(i,j):1,D(i,j):1,X(i,j+1):-1},0);le({Y(j,i):1,D(j,i):1,Y(j+1,i):-1},0)
    for i in range(k-1):
        for j in range(k-1):
            alt([({X(i,j):1,D(i,j):1,X(i+1,j+1):-1},0,k),({Y(i,j):1,D(i,j):1,Y(i+1,j+1):-1},0,k)])
            alt([({X(i+1,j):1,D(i+1,j):1,X(i,j+1):-1},0,k),({Y(i,j+1):1,D(i,j+1):1,Y(i+1,j):-1},0,k)])
    le({PX:1,KK:w},k);le({PY:1,KK:w},k);le({PX:-1,KK:w},0);le({PY:-1,KK:w},0)
    if cuts:
        for i in range(N):le({q:1 for q in range(N) if q!=i},N-1)
    zz={}
    for i in range(k):
        for j in range(k):
            x,y,d=X(i,j),Y(i,j),D(i,j)
            zz[i,j]=alt([({x:1,d:1,PX:-1,KK:w},0,k+1),({x:-1,PX:1,KK:w},0,k+1),({y:1,d:1,PY:-1,KK:w},0,k+1),({y:-1,PY:1,KK:w},0,k+1),
              ({x:C,y:S,d:C+S,PX:-C,PY:-S,KK:.5},0,M),({x:-C,y:-S,PX:C,PY:S,KK:.5},0,M),({x:S,d:S,y:-C,PX:-S,PY:C,KK:.5},0,M),({x:-S,y:C,d:C,PX:S,PY:-C,KK:.5},0,M)])
    n=nv[0];ri=[];ci=[];v=[]
    for a,dd in enumerate(rows):
        for q,x in dd.items():ri.append(a);ci.append(q);v.append(x)
    c=np.zeros(n);c[:N]=-1;c[KK]=-1;lo=np.zeros(n);hi=np.r_[np.full(3*N+2,float(k)),K1,np.ones(n-3*N-3)];lo[KK]=K0
    z=milp(c,constraints=LinearConstraint(csr_matrix((v,(ri,ci)),shape=(len(rows),n)),-np.inf,b),bounds=Bounds(lo,hi),integrality=np.r_[np.zeros(3*N+3),np.ones(n-3*N-3)],options=dict(time_limit=tl,mip_rel_gap=1e-7))
    return -z.fun-N,-z.mip_dual_bound-N,z
def job(a):
    e,bd,z=solve(*a,tl=280);x=z.x;return 't %.3f K in [%.2f,%.2f] '%a+'E %.5f bound %.5f K %.3f E/K %.5f '%(e,bd,x[29],e/x[29])+'P %s sizes %s'%(x[27:29].round(3),x[:9].round(3))
if __name__=='__main__':
    from multiprocessing import Pool
    J=[(t,a,b) for a,b in((.2,.3),(.3,.4),(.4,.5),(.5,.7),(.7,1.),(1.,1.4)) for t in(.15,.4,.785)]
    with Pool(2) as q:
        for l in q.imap(job,J):print(l,flush=True)
