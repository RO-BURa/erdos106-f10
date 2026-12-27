"""Ties, any tilts. A class = relative interior of a face of the tie set, given by its vertices V (the grid may be one of them).
For every choice of the axes at the corner contacts: a cover such that for every scenario either G<0 in the class, or G=0 and multipliers mu exist with
 (a) coefficient 0 for the tilts of all other squares, (b) the first-order inequalities give g_U <= -kappa*tau and g_U <= -eps*|l_i| + C*tau for all i."""
import sys;exec(open('families.py').read().split("if __name__=='__main__':\n    TL")[0].replace("ARG=list(sys.argv)","ARG=['x','3']"))
import pickle
np.seterr(all='ignore')
from scipy.optimize import linprog
class Obj:pass
def fam(V):
    s=Fam.__new__(Fam);s.F=Obj();p=V.mean(0);s.F.x=p;s.lo=[[p[3*i+a] for i in range(n)] for a in(0,1)];s.hi=[[p[3*i+a]+p[3*i+2] for i in range(n)] for a in(0,1)]
    s.cache={};s.V=V;s.grid=np.ones(len(V),bool);s.more=True;s.y=None;s.cert=[];s.poss=lambda f:False;s.rows()
    # corner contacts: if the squares are separated along the axis a only, the inequality for the other axis is reversed
    s.nrev=len(s.R)
    s.R+=[(-r[0],{i:-f for i,f in r[1].items()},r[2],(r[3][0],1-r[3][1])) for r in s.R if r[3] is not None]
    s.cover();return s
EPSL=.02
def tiecheck(s,J,lam,sc,ori,which=None):
    m,sv,su,good,v,u=sc;a,_,_,up,b=J[:5]
    R=[r for r in s.R+s.extra() if r[3] is None or ori.get(r[3][0])==r[3][1]];N=len(R);V=s.V;nV=len(V)
    if b:return None
    fx=np.zeros(4*n);fx[4*u+a]+=1;fx[4*u+2]-=.5;fx[4*v+a]-=1;fx[4*v+2]-=.5
    keep=[q for q in range(4*n) if q%4!=3];nm_=N+3                       # mu, nu, alpha_v, alpha_u
    F0=np.array([r[0] for r in R]+[np.where(np.arange(4*n)%4==2,-1.,0)])   # rows of the cone: contacts and -sum d
    TM=np.zeros((n,N,3*n));
    for q,r in enumerate(R):
        for i,f in r[1].items():TM[i,q]-=f
    idx=[i for i in range(n) if i!=m];tests=[(None,0)]+[(i,sg) for i in (idx if which is None else which) for sg in(1,-1)]
    tests=[(i,g_) for i,g_ in tests if not (i==v and g_!=sv) and not (i==u and i is not None and g_!=su)]   # the sign of t_v and t_u is fixed in a scenario
    nc=N+2                                                             # multipliers in a test: contacts, -sum d, (W tau - w <= 0)
    tot=nm_+len(tests)*nc+1;KP=tot-1;Ae=[];be=[];Au=[];bu=[];ub=[None]*tot;ub[KP]=1.
    # equations for mu
    M=np.vstack([F0,np.zeros((2,4*n))]).T[keep]
    for r,q in zip(M,fx[keep]):x=np.zeros(tot);x[:nm_]=r;Ae.append(x);be.append(q)
    def cof(i):     # coefficient of t_i as (matrix over mu, constant) functionals of the packing; alphas are constants
        co=TM[i];cn=np.zeros(3*n)
        if i==u:cn[3*u+2]+=su/2
        if i==v:cn[3*v+2]+=sv/2
        return co,cn
    for p in V:
        for i in idx:
            co,cn=cof(i);x=np.zeros(tot);x[:N]=co@p
            if i==v:x[N+1]=sv
            if i==u:x[N+2]=su
            Ae.append(x);be.append(-(cn@p))
        co,cn=cof(m);x=np.zeros(tot);x[:N]=-good*lam*(co@p)
        if m==v:x[N+1]=-good*lam*sv
        if m==u:x[N+2]=-good*lam*su
        Au.append(x);bu.append(p[3*m+2]/2+good*lam*(cn@p)+1e-10)          # G<=0
    def tolocal(f):   # functional of (x,y,s) -> (centre x, centre y, d), t
        g=np.zeros(4*n)
        for i in range(n):g[4*i]=f[3*i];g[4*i+1]=f[3*i+1];g[4*i+2]=f[3*i+2]-.5*(f[3*i]+f[3*i+1])
        return g
    # levers: heights of corners of a square j at a contact with U change with t_j ; coefficient 0 for all other tilts is wanted at the grid
    gr=[p for p in V if p[2::3].min()<1e-9];LEV=np.zeros((n,N))
    if gr:
        for q,r in enumerate(R):
            if m not in r[1] or len(r[1])<2:continue
            j=[i for i in r[1] if i!=m][0];ax=0 if any(abs(r[0][4*i])>.5 for i in(m,j)) else 1;o_=1-ax
            cf=r[1][m][3*m+o_]*-1                       # tm = cf*(y-yc), yc has coefficient 1 at 3m+o
            y=r[1][m]/cf;y[3*m+o_]+=1;y[3*m+2]+=.5     # functional of the height
            lo_=np.zeros(3*n);lo_[3*j+o_]=1;hi_=lo_.copy();hi_[3*j+2]=1
            if np.abs(y-lo_).max()<1e-9 or np.abs(y-hi_).max()<1e-9:
                mleft=r[0][4*m+ax]>0                   # U before j along the axis (reversed rows have the other sign, handled by position)
                pc=V.mean(0);mleft=pc[3*m+ax]+pc[3*m+2]/2<pc[3*j+ax]+pc[3*j+2]/2
                lev=(-.5 if mleft else .5) if ax==0 else (.5 if mleft else -.5)
                LEV[j,q]=-cf*lev                       # change of the coefficient c_m per t_j and multiplier
    TL=np.zeros((3*n,4*n))
    for q in range(3*n):e=np.zeros(3*n);e[q]=1;TL[q]=tolocal(e)
    cU,kU=cof(m);G=-good*lam*(cU@TL);gk=-good*lam*(kU@TL);h=np.zeros(3*n);h[3*m+2]=-.5;gk=gk+h@TL    # g_U = mu.G + gk
    te=np.zeros(n);te[m]=-good
    for t,(i,sg) in enumerate(tests):
        o=nm_+t*nc;co,cn=(None,None) if i is None else cof(i)
        for q in keep:
            x=np.zeros(tot);x[:N]=G[:,q];c0=gk[q]
            if i is not None:x[:N]+=sg*EPSL*(co@TL)[:,q];c0+=sg*EPSL*(cn@TL)[q]
            x[o:o+N+1]-=F0[:,q];x[o+N+1]-=-fx[q]
            Ae.append(x);be.append(-c0)
        if gr:             # no lever of the other tilts left (or the right sign, if the sign is known)
            p=gr[0]
            for j in range(n):
                if j==m:continue
                x=np.zeros(tot);x[:N]=-good*lam*LEV[j]
                for q,r in enumerate(R):
                    if j in r[1]:x[o+q]-=r[1][j]@p
                if j in(u,v):sj=su if j==u else sv;x[o+N+1]+=.5*p[3*j+2]*sj;Au.append(sj*x);bu.append(0)
                else:Ae.append(x);be.append(0)
        if i is None:      # tau: 0 + sum nu*T(p) >= kappa  for the test:  g <= sum nu*(row.z) - kappa tau ;  row.z + T tau <= 0
            for p in V:
                x=np.zeros(tot)
                for q,r in enumerate(R):
                    x[o+q]=-sum((f@p)*te[j] for j,f in r[1].items())
                W_=p[3*m+2]/2/lam;ww=su*p[3*u+2]/2*te[u]+sv*p[3*v+2]/2*te[v];x[o+N+1]=-(W_-ww)
                x[KP]=p[3*m+2];Au.append(x);bu.append(0)
    if which==[]:bounds_=[(0,w) for w in ub];bounds_[KP]=(-5,1)
    else:bounds_=[(0,w) for w in ub]
    c=np.full(tot,1e-7);c[KP]=-1
    z=linprog(c,A_ub=np.array(Au),b_ub=np.array(bu),A_eq=np.array(Ae),b_eq=np.array(be),bounds=bounds_,method='highs')
    return z.x[KP] if z.status==0 else None
def check(V,verbose=False):
    s=fam(V);c0=V.mean(0);res=collections.Counter();worst=[9.]
    def scenario(J,lam,sc,ori):
        # strict: value at the centre with all vertices <=0
        g=s.grid;s.V=np.vstack([V,c0]);s.grid=np.array([True]*len(V)+[False]);r=s.cone(J,lam,sc,ori,frozenset());s.V=V;s.grid=g
        if r<-1e-5:return 'strict'
        R0=s.R;s.R=s.R[:s.nrev];g=s.grid;s.V=np.vstack([V,c0]);s.grid=np.array([True]*len(V)+[False]);r=s.cone(J,lam,sc,ori,frozenset());s.V=V;s.grid=g;s.R=R0
        if r<-1e-5:return 'strict'
        k_=tiecheck(s,J,lam,sc,ori)
        if k_ is not None and k_>1e-4:worst[0]=min(worst[0],k_);return 'tie'
        return None
    def rec(ori,depth):
        for lam,J,f in s.covers(ori,frozenset()):
            if J is None:res['lines']+=1;return True
            R=[]
            for sc in s.scen(J):
                q=scenario(J,lam,sc,ori)
                if q is None:break
                R.append(q)
            else:res['tie' if 'tie' in R else 'strict']+=1;return True
        free=[q for q in s.cor if q not in ori]
        if not free:res['FAIL']+=1;return False
        nd=collections.Counter(q for c in s.cov for q,a in c[3] if q in free);q=max(free,key=lambda q:nd[q]);ok=True
        for a in(0,1):
            if not rec({**ori,q:a},depth+1):
                ok=False
                if verbose and res['FAIL']<3:print('   open for',{**ori,q:a})
                if res['FAIL']>5:return False
        return ok
    ok=rec({},0);return ok,dict(res),worst[0],len(s.cor)
if __name__=='__main__':
    L=[]
    for p in(0,1):
        try:L+=list(pickle.load(open('zero_%d.pkl'%p,'rb'))[1].items())
        except FileNotFoundError:pass
    D=dict(L);print('classes',len(D));bad=0
    for q,S in sorted(D.items(),key=lambda e:(len(e[1]),str(e[0]))):
        ok,res,w,nc=check(S,True);bad+=not ok
        print(len(S),'grid' if S[:,2::3].min()<1e-9 else '','sides',np.round(sorted(S.mean(0)[2::3]),3).tolist(),'corners',nc,'OK' if ok else 'OPEN',res,'smallest kappa',round(w,4),flush=True)
    print('open classes',bad)
