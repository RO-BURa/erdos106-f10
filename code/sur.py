# P = square 0 tilted, others upright. 'bad' = both the x- and y- free measure for a stand-in of side p is < p.
from t import *
def free(X,t,ax):
    """measure of the points of P's projection on axis ax where the other squares leave at least p on the perpendicular line"""
    s=X[0];q=X[1:] if ax==0 else X[[2,1]];p=s[0];W=p*(np.cos(t)+np.sin(t));lo,hi=q[0,0]-W/2,q[0,0]+W/2
    e=np.unique(np.clip(np.r_[lo,hi,q[0,1:]-s[1:]/2,q[0,1:]+s[1:]/2],lo,hi));mid=(e[1:]+e[:-1])/2
    load=((np.abs(mid[:,None]-q[0,1:])<s[1:]/2)*s[1:]).sum(1)
    return (np.diff(e)*(load<=1-p+1e-9)).sum()
def realC(n,th,lab,eps,pmin):
    """real packing LP; squares 1..4 sit in the LL,LR,UL,UR corners of P's box and intrude so that both directions are bad"""
    import scipy.sparse as sp
    N=3*n;r=[];c=[];v=[];b=[]
    def row(t,rhs):
        k=len(b);b.append(rhs)
        for j,a in t:r.append(k);c.append(j);v.append(a)
    for i in range(n):
        e=ext(th[i],0)
        for q in(1,2):row([(q*n+i,1),(i,e)],1);row([(q*n+i,-1),(i,e)],0)
    for (i,j),ph in lab.items():
        C,S=np.cos(ph),np.sin(ph);row([(n+i,C),(2*n+i,S),(n+j,-C),(2*n+j,-S),(i,ext(th[i],ph)),(j,ext(th[j],ph))],0)
    U=np.cos(th[0])+np.sin(th[0]);h=U-1
    # x-gap between right end of a left square and left end of a right square <= p(1-eps*h); same for y
    for a in(1,3):
        for d in(2,4):row([(n+d,1),(d,-.5),(n+a,-1),(a,-.5),(0,-(1-eps*h))],0)
        # they reach the box edge on the outer side
    for a in(1,2):
        for d in(3,4):row([(2*n+d,1),(d,-.5),(2*n+a,-1),(a,-.5),(0,-(1-eps*h))],0)
    # the two left squares overlap in the x-range of the box: right end >= box left; outer end <= box edge
    for a in(1,3):row([(n+0,1),(0,-U/2),(n+a,-1),(a,-.5)],0);row([(n+a,1),(a,-.5),(n,-1),(0,U/2)],0)
    for a in(2,4):row([(n+a,1),(a,-.5),(n+0,-1),(0,-U/2)],0);row([(n,1),(0,U/2),(n+a,-1),(a,-.5)],0)
    for a in(1,2):row([(2*n+0,1),(0,-U/2),(2*n+a,-1),(a,-.5)],0);row([(2*n+a,1),(a,-.5),(2*n,-1),(0,U/2)],0)
    for a in(3,4):row([(2*n+a,1),(a,-.5),(2*n+0,-1),(0,-U/2)],0);row([(2*n,1),(0,U/2),(2*n+a,-1),(a,-.5)],0)
    row([(0,-1)],-pmin)
    cst=np.zeros(N);cst[:n]=-1
    z=linprog(cst,A_ub=csr_matrix((v,(r,c)),shape=(len(b),N)),b_ub=b,bounds=(0,1),method='highs')
    return (-z.fun,z.x.reshape(3,n)) if z.status==0 else (0,None)
def bad(n,t,pmin,T,seed):
    g=np.random.default_rng(seed);t0=time.time();best=(0,None);st=0
    while time.time()-t0<T:
        th=np.zeros(n);th[0]=t;p=max(pmin,g.uniform(.1,.5));s=np.full(n,g.uniform(.1,.35))*g.uniform(.6,1.2,n);s[0]=p;P=np.vstack([s,g.uniform(.1,.9,(2,n))])
        P[1:,0]=g.uniform(.4,.6,2)
        for a,(dx,dy) in zip(range(1,5),((-1,-1),(1,-1),(-1,1),(1,1))):P[1,a]=P[1,0]+dx*(p+s[a])/2;P[2,a]=P[2,0]+dy*(p+s[a])/2
        cur=0;X=None;sl=0;st+=1
        while sl<40 and time.time()-t0<T:
            f,Y=realC(n,th,lab_real(P,th),.0,pmin);sl=0 if f>cur+1e-6 else sl+1
            if Y is not None and f>=cur-1e-9:cur,X=f,Y
            if X is None:break
            P=X+g.normal(0,g.choice([.01,.03,.1,.25]),X.shape)*(g.random(n)<.5)
        if cur>best[0]:best=(cur,X)
    return n,t,pmin,best,st
def surv(seed,T):
    """climb real packings with one tilted square, count local optima and whether a stand-in exists"""
    g=np.random.default_rng(seed);t0=time.time();out=[]
    while time.time()-t0<T:
        n=10;th=np.zeros(n);th[0]=g.uniform(.03,np.pi/4);P=np.vstack([np.full(n,.3)*g.uniform(.5,1.3,n),g.uniform(.15,.85,(2,n))]);cur=0;X=None;sl=0
        while sl<15:
            f,Y=real(n,th,lab_real(P,th));sl=0 if f>cur+1e-6 else sl+1
            if Y is not None and f>=cur-1e-9:cur,X=f,Y
            if X is None:break
            if X[0,0]>.08:
                a,b=free(X,th[0],0),free(X,th[0],1);out.append((cur,max(a,b)>=X[0,0]-1e-7))
            P=X+g.normal(0,g.choice([.01,.03,.1]),X.shape)*(g.random(n)<.5);P[0,0]=max(P[0,0],.15)
    return out
if __name__=='__main__':
    from multiprocessing import Pool
    with Pool(2) as p:
        O=sum(p.starmap(surv,[(1,60),(2,60)]),[]);A=[f for f,o in O if o];B=[f for f,o in O if not o]
        print('packings',len(O),'stand-in exists',len(A),'max',max(A),'| none',len(B),'max',max(B) if B else None)
        J=[(n,t,pm,25,5) for n in(5,10) for t in(.05,.2,.5,np.pi/4) for pm in(.1,.3)]
        for n,t,pm,b,st in p.starmap(bad,J,chunksize=1):print('n',n,'tilt %.2f'%t,'p>=',pm,'starts',st,'four-corner best %.4f'%b[0],'' if b[1] is None else 's '+str(b[1][0].round(3)),flush=True)
