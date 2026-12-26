"""First-order effect of small tilts at an extremal upright packing: maximise sum of d(side) for tilts t, |t|<=1, one of them +-1."""
import numpy as np,random,sys,time,collections
from tight import graph,lp
from scipy.optimize import milp,LinearConstraint,Bounds
EPS=1e-7
def deriv(P,k,which=None,BM=40):
    # P: list (s,x,y). variables per square: ds,cx,cy (centre shifts), t ; binaries for corner contacts. returns max over normalisations
    n=len(P);R=[];nv=4*n;B=[]
    S=lambda i:4*i;CX=lambda i:4*i+1;CY=lambda i:4*i+2;T=lambda i:4*i+3
    rows=[]
    def le(d,rhs=0):rows.append((d,rhs))
    for i,(s,x,y) in enumerate(P):
        for sg in(1,-1):
            if x<EPS:le({CX(i):-1,S(i):.5,T(i):sg*s/2})
            if x+s>k-EPS:le({CX(i):1,S(i):.5,T(i):sg*s/2})
            if y<EPS:le({CY(i):-1,S(i):.5,T(i):sg*s/2})
            if y+s>k-EPS:le({CY(i):1,S(i):.5,T(i):sg*s/2})
    def contact(i,j,ax,lo,hi):
        # i before j along ax, common edge, other coordinate in [lo,hi]. right edge of i at height h: c_i + s_i/2 - sgn*t_i (h - mid_i)
        o=[]
        for h in(lo,hi):
            mi=P[i][2-ax]+P[i][0]/2;mj=P[j][2-ax]+P[j][0]/2;g=-1 if ax==0 else 1
            d={(CX,CY)[ax](i):1,S(i):.5,(CX,CY)[ax](j):-1,S(j):.5,T(i):g*(h-mi),T(j):-g*(h-mj)};o.append(d)
        return o
    corner=[]
    for i in range(n):
        for j in range(i):
            (s,x,y),(r,u,v)=P[i],P[j]
            ox=(max(x,u),min(x+s,u+r));oy=(max(y,v),min(y+s,v+r));lx=ox[1]-ox[0];ly=oy[1]-oy[0]
            if lx<-EPS or ly<-EPS:continue
            if lx>EPS and ly>EPS:raise Exception('overlap %g %g'%(lx,ly))
            if ly>EPS:rows+= [(d,0) for d in contact(*((i,j) if x<u else (j,i)),0,*oy)]
            elif lx>EPS:rows+= [(d,0) for d in contact(*((i,j) if y<v else (j,i)),1,*ox)]
            else:corner.append((contact(*((i,j) if x<u else (j,i)),0,oy[0],oy[1])[0],contact(*((i,j) if y<v else (j,i)),1,ox[0],ox[1])[0]))
    for a,b in corner:
        z=nv;nv+=1
        # corner contact: separated if either condition holds (first order)
        rows.append(({**a,z:-BM},0));rows.append(({**b,z:BM},BM))
    A=np.zeros((len(rows),nv));rhs=np.zeros(len(rows))
    for r,(d,q) in enumerate(rows):
        for c,v in d.items():A[r,c]+=v
        rhs[r]=q
    c=np.zeros(nv);c[0:4*n:4]=-1;best=(-9,None)
    for i in range(n):
        for sg in(1,):          # t -> -t is not a symmetry of the packing, so both signs
            for sg in(1,-1):
                lb=np.full(nv,-BM/8);ub=np.full(nv,BM/8);lb[4*n:]=0;ub[4*n:]=1;lb[3:4*n:4]=-1;ub[3:4*n:4]=1;lb[T(i)]=ub[T(i)]=sg
                z=milp(c,constraints=LinearConstraint(A,-np.inf,rhs),bounds=Bounds(lb,ub),integrality=np.r_[np.zeros(4*n),np.ones(nv-4*n)])
                if z.x is None:continue
                if -z.fun>best[0]:best=(-z.fun,(i,sg,np.round(z.x[3:4*n:4],3)))
    return best,len(corner)
if __name__=='__main__':
    seed,k,tl=int(sys.argv[1]),int(sys.argv[2]),float(sys.argv[3]);n=k*k+1;rng=random.Random(seed);t0=time.time();res={};cnt=collections.Counter()
    while time.time()-t0<tl:
        E=graph(n,k,rng);z=lp(n,k,E,-np.ones(n))
        if -z.fun<k*k-1e-6:continue
        for _ in range(2):
            W=[lp(n,k,E,np.array([rng.gauss(0,1) for _ in range(n)]),k*k).x]
            x=W[0]
            if x[:n].min()<1e-6:cnt['zero']+=1;continue
            key=tuple(np.round(np.sort(x[:n]),3));cnt[key]+=1
            if cnt[key]>6:continue
            P=[(x[i],x[n+i],x[2*n+i]) for i in range(n)]
            b,c=deriv(P,k)
            if key not in res or b[0]>res[key][0]:res[key]=(b[0],b[1],P)
    print(dict(zero=cnt['zero'],types=len(res)))
    for key,(v,w,P) in sorted(res.items(),key=lambda q:-q[1][0]):print('%.4f'%v,*['%g'%a for a in key],'|',w[0],w[1],w[2])
    v,w,P=max(res.values(),key=lambda q:q[0]);print([tuple(np.round(p,4)) for p in P])
