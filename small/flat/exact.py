"""For all sufficiently small tilts of P: W <= tau/2 - KAP*tau^2 + M*delta, where delta bounds the errors in all inequalities. Exact.
For every leaf a set of rows (basis) is taken from a floating-point LP at a small tilt. The multipliers are then solved exactly at q=tan(tau/2)=10^-E.
All entries are polynomials in q of degree <= 2 with small coefficients (after multiplication by 1+q^2), so the multipliers are quotients of polynomials with
coefficients below the Hadamard bound; a sign at q=10^-E with 10^E above the root bound holds for all smaller q."""
import sys
from fractions import Fraction as Fr
from flint import fmpq,fmpq_mat
from c1 import *
KAP=.3;MM=60.;E=400
def geo(q):            # q Fraction or float ; everything exact when q is a Fraction
    co=(1-q*q)/(1+q*q);si=2*q/(1+q*q);return co,si
H=Fr(1,2)
def exrow(tag,c,r,q):
    """exact row (dict col->Fraction, rhs) of a row described by its tag"""
    co,si=geo(q);kind=tag[0]
    if kind=='num':return {j:Fr(v) for j,v in tag[1]},Fr(tag[2])
    if kind=='S':return {j:Fr(-1) for j in range(2,36,4)},Fr(1)
    if kind=='Pw':a,sg=tag[1:];return {36+a:Fr(sg)},-(co+si)/2
    if kind=='P':
        (i,j),opt=tag[1:];sx=-1 if i==c-1 else 1;sy=-1 if j==r-1 else 1;ox=-sx*.5;oy=-sy*.5
        X=np.zeros(NV);Y=np.zeros(NV);side(i,j,0,int(-sx),oy,X,1);side(i,j,1,int(-sy),ox,Y,1);X[36]-=1;Y[37]-=1;h=(co+si)/2
        if opt==0:return {t:Fr(-sx*v) for t,v in enumerate(X) if v},-h
        if opt==1:return {t:Fr(-sy*v) for t,v in enumerate(Y) if v},-h
        nn={(-1,1):(-si,co),(-1,-1):(-co,-si),(1,-1):(si,-co),(1,1):(co,si)}[(sx,sy)]
        d={}
        for t in range(NV):
            v=-(nn[0]*Fr(X[t])+nn[1]*Fr(Y[t]))
            if v:d[t]=v
        return d,-H
def flrow(tag,c,r,q):
    if kind_num(tag):x=np.zeros(NV);[x.__setitem__(j,v) for j,v in tag[1]];return x,float(tag[2])
    d,b=exrow(tag,c,r,Fr(q));x=np.zeros(NV);[x.__setitem__(j,float(v)) for j,v in d.items()];return x,float(b)
def kind_num(t):return t[0]=='num'
def tagnum(row,b):return ('num',tuple((int(j),float(row[j])) for j in np.nonzero(row)[0]),float(b))
class Run:
    def __init__(s,c,r,q0):
        s.c,s.r,s.q=c,r,Fr(q0);s.tau=2*np.arctan(float(q0));s.B=[tagnum(row,b) for row,b,_ in base()]+[('S',)]+[('Pw',n_[1],n_[2]) for _,_,n_ in walls(c,r)]
        s.PQ=[(q,((0,('P',q,0)),(1,('P',q,1)),(ty,('P',q,2)))) for q,o in tinytau(c,r,.01) for ty in [o[2][0]]]
        s.DG=[tuple(tagnum(a[b],0) for b in(0,1)) for cc in(1,2) for rr in(1,2) for q,a in diag(cc,rr)]
        s.mem={};s.st=collections.Counter();s.certs=[];s.maxy=0
    def fl(s,t):
        if t not in s.mem:s.mem[t]=flrow(t,s.c,s.r,s.q)
        return s.mem[t]
    def lp(s,T,w):
        """max w.z - MM*s  with rows <= b + s"""
        A=np.array([s.fl(t)[0] for t in T]);b=np.array([s.fl(t)[1] for t in T])
        z=linprog(np.r_[-w,MM],A_ub=np.c_[A,-np.ones(len(T))],b_ub=b,bounds=[(None,None)]*NV+[(0,None)],method='highs')
        if z.status==3:return None,None,None
        if z.status!=0:return None,None,None
        return -z.fun,z.x,-z.ineqlin.marginals
    def small(s,T,w,rhs):
        """multipliers y>=0, y.A=w, y.b<=rhs with the smallest sum (floating point, a vertex)"""
        A=np.array([s.fl(t)[0] for t in T]);b=np.array([s.fl(t)[1] for t in T])
        z=linprog(np.ones(len(T)),A_ub=b[None]/float(s.q),b_ub=[rhs/float(s.q)],A_eq=A.T,b_eq=w,bounds=(0,None),method='highs-ds')
        if z.status!=0 or z.x.sum()>MM:return None
        return z.x,abs(b@z.x-rhs)<1e-7*float(s.q)+1e-10
    def exact(s,T,w,rhsx,y,act):
        """solve exactly at q=10^-E ; rhsx: exact right side"""
        q=Fr(1,10**E)
        for tol in(1e-9,1e-7,1e-12):
            S=[(t,v) for t,v in zip(T,y) if v>tol];rows=[exrow(t,s.c,s.r,q) for t,_ in S];n=len(S)
            for a_ in((act,not act) if tol==1e-9 else (act,)):
                eq=[[r_[0].get(i,Fr(0)) for r_ in rows]+[Fr(float(w[i]))] for i in range(NV)]
                eq=[e for e in eq if any(e)]
                if a_:eq.append([r_[1] for r_ in rows]+[rhsx])
                A=fmpq_mat(len(eq),n+1,[fmpq(v_.numerator,v_.denominator) for e in eq for v_ in e]);R,rk=A.rref();piv=[next(j for j in range(n+1) if R[i,j]!=0) for i in range(rk)]
                if n in piv:s.st['inconsistent']+=1;continue
                val={j:Fr(float(S[j][1])).limit_denominator(64) for j in range(n) if j not in piv};fr=list(val)
                for i,j in enumerate(piv):
                    v_=Fr(int(R[i,n].p),int(R[i,n].q))
                    for jj in fr:v_-=Fr(int(R[i,jj].p),int(R[i,jj].q))*val[jj]
                    val[j]=v_
                if any(v_<0 for v_ in val.values()):s.st['neg']+=1;continue
                if sum(val[j]*rows[j][1] for j in range(n))<=rhsx and sum(val.values())<=2*MM:s.maxy=max(s.maxy,float(sum(val.values())));return True
                s.st['bound']+=1
        return False
    def bb(s,T,rest,w,c0,depth=0):
        goal=s.tau/2-KAP*s.tau**2;f=s.small(T,w,goal-c0)
        if f is not None:
            q=Fr(1,10**E);co,si=geo(q)
            if s.exact(T,w,q-q**3-Fr(int(round(KAP*10)),10)*4*q*q+(co-si)/2,*f):s.st['certificates']+=1;return True
            s.st['inexact']+=1
        if not rest:s.st['OPEN']+=1;return False
        t=0;v,x,y=s.lp(T,w)
        if x is not None:t=int(np.argmax([min(s.fl(o)[0]@x[:NV]-s.fl(o)[1] for o in q) for q in rest]))
        return all(s.bb(T+[o],rest[:t]+rest[t+1:],w,c0,depth+1) for o in rest[t])
    def go(s):
        c0=-(np.cos(s.tau)-np.sin(s.tau))/2;good=True
        def rec(T,rest,name):
            nonlocal good
            if rest:
                q,o=rest[0]
                for ax,t in o:rec(T+[t],rest[1:],name+[('P',q,ax)])
                return
            P=[]
            for a,sq,pos,sg in paths(s.c,s.r,name):
                up=(sg==1) if a==0 else (sg==-1);idx=pos if up else pos-1;P.append((a,sg,sq[idx] if 0<=idx<3 else None))
            if not P:
                # no path: show that the sum is negative: 1+sum u <= -1/10 + M delta
                w=-S*1.;s.st['no path']+=1;ok=s.neg(T,s.DG);good&=ok;s.st['no path open']+=not ok;print('no path',name) if not ok else 0;return
            if any(q is None for _,_,q in P):s.st['wall: no loss']+=1;return
            for a,sg,q in P:                     # one path is enough
                if all(s.bb(T+[tagnum(sgn(q,-t_),0)],s.DG,gaprow(q,a,sg,t_)[0],c0) for t_ in(1,-1)):s.st['leaf ok']+=1;return
            if s.neg(T,s.DG):s.st['leaf negative']+=1;return
            good=False;s.st['LEAF OPEN']+=1;print('open',name)
        def sgn(q,v):x=np.zeros(NV);x[4*ID(*q)+3]=v;return x
        rec(s.B,s.PQ,[]);return good
    def neg(s,T,rest):
        T0=[t for t in T if t[0]!='S'];w=np.zeros(NV);w[2:36:4]=1;
        for g in(-1.3,-1.2,-1.15,-1.1,-1.07,-1.05,-1.03,-1.02,-1.01,-1.005):
            f=s.small(T0,w,g)
            if f is not None and s.exact(T0,w,Fr(int(round(g*1000)),1000),*f):s.st['negative certificates']+=1;return True
        f=s.small(T0,w,-1-float(s.q))          # sum u <= -1 - q : a loss of the order of the tilt
        if f is not None and s.exact(T0,w,-1-Fr(1,10**E),*f):s.st['negative certificates, order tau']+=1;return True
        if not rest:print('   value',s.lp(T0,w)[0]);return False
        v,x,y=s.lp(T0,w);t=0
        if x is not None:t=int(np.argmax([min(s.fl(o)[0]@x[:NV]-s.fl(o)[1] for o in q) for q in rest]))
        return all(s.neg(T+[o],rest[:t]+rest[t+1:]) for o in rest[t])
if __name__=='__main__':
    for c,r in((0,0),(1,0),(2,0),(1,1)):
        t0=time.time();R=Run(c,r,Fr(1,int(sys.argv[1]) if len(sys.argv)>1 else 50));g=R.go();print((c,r),'PROVED for small tilts' if g else 'OPEN',dict(R.st),'largest sum of multipliers',round(R.maxy,2),round(time.time()-t0),flush=True)
