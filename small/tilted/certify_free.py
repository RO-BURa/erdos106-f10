# Exact certificates for the limit problem, k = 3. The tilt is t with q = tan(t/2), c = (1-q^2)/(1+q^2), s = 2q/(1+q^2), 0 < q <= 29/70 (> tan(pi/8)).
# For every combination of alternatives a nonnegative combination of the linear constraints gives 1 + sum(u) <= 0. The multipliers are rational functions of q,
# computed by exact interpolation; their signs on whole intervals of q are proved with Sturm sequences (root counting). SciPy only proposes which constraints to use.
import sys,itertools,time,json
import numpy as np
from flint import fmpq,fmpq_poly,fmpq_mat,fmpz
from scipy.optimize import linprog
k=3;NV=38;QMAX=fmpq(29,70)
U=lambda i,j:3*i+j;X=lambda i,j:9+3*i+j;Y=lambda i,j:18+3*i+j;PX,PY=27,28;T=lambda i,j:29+3*i+j
one=fmpq_poly([1]);Q2=fmpq_poly([1,0,1]);Cq=fmpq_poly([1,0,-1]);Sq=fmpq_poly([0,2]);W2=Cq+Sq   # 1+q^2, (1+q^2)c, (1+q^2)s, (1+q^2)(c+s)
def P0(a):return fmpq_poly([a])
def add(*ds):
    o={}
    for f,d in ds:
        for a,v in d.items():o[a]=o.get(a,P0(0))+f*v
    return o
u=lambda i,j:{U(i,j):one};x=lambda i,j:{X(i,j):one};y=lambda i,j:{Y(i,j):one}
xr=lambda i,j:{X(i,j):one,U(i,j):one};yt=lambda i,j:{Y(i,j):one,U(i,j):one}           # right side, top
# The nine squares may tilt a little: t(i,j) = half of the tilt (to first order). x, y are the left and the lower side at the middle of the side.
# end = +1/-1: upper/lower end of a left or right side, right/left end of a lower or upper side
def L(i,j,e):return {X(i,j):one,T(i,j):P0(-e)}
def R(i,j,e):return {X(i,j):one,U(i,j):one,T(i,j):P0(-e)}
def B(i,j,e):return {Y(i,j):one,T(i,j):P0(e)}
def H(i,j,e):return {Y(i,j):one,U(i,j):one,T(i,j):P0(e)}
def system(r,c):
    base=[];Z=P0(0)
    for i in range(3):
        for e in(1,-1):
            base+=[(add((-one,L(i,0,e))),Z),(R(i,2,e),Z),(add((-one,B(0,i,e))),Z),(H(2,i,e),Z)]
            for j in(0,1):base+=[(add((one,R(i,j,e)),(-one,L(i,j+1,e))),Z),(add((one,H(j,i,e)),(-one,B(j+1,i,e))),Z)]
    px={PX:one};py={PY:one};two=P0(2)
    if c==0:base.append(({PX:-two*Q2},-W2))
    if c==3:base.append(({PX:two*Q2},-W2))
    if r==0:base.append(({PY:-two*Q2},-W2))
    if r==3:base.append(({PY:two*Q2},-W2))
    alts=[]
    for i,j,sx,sy in((r-1,c-1,1,1),(r-1,c,-1,1),(r,c-1,1,-1),(r,c,-1,-1)):
        if not(0<=i<3 and 0<=j<3):continue
        tx=R(i,j,sy) if sx>0 else L(i,j,sy);ty=H(i,j,sx) if sy>0 else B(i,j,sx);sx,sy=P0(sx),P0(sy)
        a,b=(Cq,Sq) if sx==sy else (Sq,Cq)
        alts.append([(add((two*Q2*sx,tx),(-two*Q2*sx,px)),-W2),(add((two*Q2*sy,ty),(-two*Q2*sy,py)),-W2),(add((two*sx*a,tx),(two*sy*b,ty),(-two*sx*a,px),(-two*sy*b,py)),-Q2)])
    np_=len(alts)
    for i in(0,1):
        for j in(0,1):
            alts.append([(add((one,R(i,j,1)),(-one,L(i+1,j+1,-1))),Z),(add((one,H(i,j,1)),(-one,B(i+1,j+1,-1))),Z)])
            alts.append([(add((one,R(i+1,j,-1)),(-one,L(i,j+1,1))),Z),(add((one,H(i,j+1,-1)),(-one,B(i+1,j,1))),Z)])
    return base,alts,np_
def fl(p,q):
    return sum(float(v)*q**e for e,v in enumerate(p.coeffs()))
def lp(rows,q,eps=0,rng=None):
    A=np.zeros((len(rows),NV));b=np.zeros(len(rows))
    for i,(d,h) in enumerate(rows):
        b[i]=fl(h,q)
        for a,v in d.items():A[i,a]=fl(v,q)
    if eps:b=b+eps*rng.random(len(rows))*np.array([1. for _ in rows])
    c=np.zeros(NV);c[:9]=-1
    z=linprog(c,A_ub=A,b_ub=b,bounds=(None,None),method='highs-ds')
    if z.status==3:return 9.,None
    if z.status!=0:return -9.,None
    return 1-z.fun,-z.ineqlin.marginals
def roots(p,a,b):
    """number of distinct roots in the open interval (a,b), if p does not vanish at a and b"""
    if p.degree()<1:return 0
    g=p.gcd(p.derivative());f=p//g if g.degree()>0 else p
    s=[f,f.derivative()]
    while s[-1].degree()>0:
        r_=-(s[-2]%s[-1])
        if r_==P0(0):break
        s.append(r_)
    def var(v):
        z=[t(v) for t in s];z=[t for t in z if t!=0];return sum(1 for i in range(len(z)-1) if (z[i]<0)!=(z[i+1]<0))
    return var(a)-var(b)
def meet(A,B,a,b):
    """A is valid left of a common root and B right of it (or the other way round): together they cover [a,b]"""
    fa,fb=A.bad(a,b),B.bad(a,b)
    if not fa or not fb:return False
    if any(p(a)*p(b)>=0 for p in fa+fb):return False
    if len({p(a)>0 for p in fa})>1 or len({p(a)>0 for p in fb})>1 or (fa[0](a)>0)==(fb[0](a)>0):return False
    if any(roots(p,a,b)!=1 for p in fa+fb):return False
    g=fa[0]
    for p in fa+fb:g=g.gcd(p)
    return g.degree()>0 and g(a)!=0 and g(b)!=0 and roots(g,a,b)==1
def signpos(p,a,b):
    """p >= 0 on [a,b]: exact"""
    if p==P0(0):return True
    # remove the zeros at the left end a = 0
    if a==0:
        while p(fmpq(0))==0:p=fmpq_poly(p.coeffs()[1:])
    m=p((a+b)/2)
    if m<0 or p(a)<0 or p(b)<0:return False
    if m==0:return False
    g=p.gcd(p.derivative()) if p.degree()>0 else one
    f=p//g if g.degree()>0 else p
    # Sturm count of distinct roots in (a,b]; none allowed in the interior
    s=[f,f.derivative()]
    if f.degree()<1:return True
    while s[-1].degree()>0:
        r_=-(s[-2]%s[-1])
        if r_==P0(0):break
        s.append(r_)
    def var(v):
        z=[t(v) for t in s];z=[t for t in z if t!=0];return sum(1 for i in range(len(z)-1) if (z[i]<0)!=(z[i+1]<0))
    n=var(a)-var(b)
    if f(b)==0:n-=1
    return n==0
class Cert:
    def __init__(s,rows,sup):
        """multipliers supported on `sup`: solve A^T y = (1 on sizes, 0 else)"""
        s.sup=sup;n=len(sup);D=2*sum(1 for i in sup if max(v.degree() for v in rows[i][0].values())>0)+2
        M=lambda q:fmpq_mat(NV,n,[rows[i][0][a](q) if a in rows[i][0] else fmpq(0) for a in range(NV) for i in sup])
        q0=fmpq(1,7);R,rk=fmpq_mat(NV,n+NV,sum([[M(q0)[a,i] for i in range(n)]+[fmpq(int(a==b)) for b in range(NV)] for a in range(NV)],[])).rref()
        s.ok=False
        # independent rows (variables) for a square system
        T=M(q0).transpose();E,rk=T.rref()
        if rk<n:return
        piv=[];a=0
        for i in range(n):
            while E[i,a]==0:a+=1
            piv.append(a);a+=1
        pts=[fmpq(j+1,3*D+7) for j in range(D+2)];dets=[];sols=[]
        for q in pts:
            m=M(q);B=fmpq_mat(n,n,[m[a,i] for a in piv for i in range(n)]);d=B.det()
            if d==0:return
            y_=B.solve(fmpq_mat(n,1,[fmpq(int(a<9)) for a in piv]))
            chk=m*y_
            if any(chk[a,0]!=int(a<9) for a in range(NV)):return
            dets.append(d);sols.append([y_[i,0]*d for i in range(n)])
        def interp(v):
            p=P0(0);L=one
            c=[]
            t=list(v)
            for j in range(len(pts)):
                c.append(t[0]);t=[(t[i+1]-t[i])/(pts[i+j+1]-pts[i]) for i in range(len(t)-1)]
            for j in range(len(pts)):p+=c[j]*L;L*=fmpq_poly([-pts[j],1])
            return p
        s.D=interp(dets);s.N=[interp([S[i] for S in sols]) for i in range(n)]
        if max([s.D.degree()]+[p.degree() for p in s.N])>D:raise Exception('degree')
        # exact identity A^T N = D * target
        for a in range(NV):
            t=P0(0)
            for i,r_ in enumerate(sup):
                if a in rows[r_][0]:t+=rows[r_][0][a]*s.N[i]
            assert t==(s.D if a<9 else P0(0))
        v=P0(0)
        for i,r_ in enumerate(sup):v+=rows[r_][1]*s.N[i]
        s.V=v+s.D                                            # 1 + b.y = V/D must be <= 0
        s.ok=True
    def valid(s,a,b):
        if not s.ok:return False
        sg=1 if s.D((a+b)/2)>0 else -1
        return signpos(sg*s.D,a,b) and signpos(-sg*s.V,a,b) and all(signpos(sg*p,a,b) for p in s.N)
def _bad(s,a,b):
    """the polynomials of the certificate that are not >= 0 on [a,b]"""
    if not s.ok:return None
    sg=1 if s.D((a+b)/2)>0 else -1
    if not signpos(sg*s.D,a,b):return None
    o=[p for p in [-sg*s.V]+[sg*p for p in s.N] if not signpos(p,a,b)]
    return o
Cert.bad=_bad
stat=dict(leaf=0,cert=0,lp=0,maxdeg=0)
OUT=[]
def js(C,ids):return dict(rows=[ids[i] for i in C.sup],D=[str(v) for v in C.D.coeffs()],N=[[str(v) for v in p.coeffs()] for p in C.N])
def certify(rows,a,b,depth=0,ids=None,out=None):
    """the maximum of 1+sum(u) is <= 0 for all q in [a,b]"""
    if depth>14:return False
    rng=np.random.default_rng(depth+1)
    seen=set();vm=None;Cs=[]
    for tr,f in enumerate((.5,.02,.98,.15,.85,.5,.5,.3,.7,.5,.5)):
        q=float(a)+(float(b)-float(a))*f;stat['lp']+=1
        eps=0 if tr<5 else min(-vm,1)*(.1,.3,.6,.9,.9,.5)[tr-5]
        if tr==5 and (vm is None or vm>-1e-6):break
        v,y_=lp(rows,q,eps,rng)
        if tr<5 and v>1e-9:return False
        if y_ is None:continue
        if vm is None:vm=v
        for tol in(1e-9,1e-6):
            sup=tuple(i for i in range(len(rows)) if y_[i]>tol)
            if sup in seen:continue
            seen.add(sup)
            C=Cert(rows,list(sup))
            if C.valid(a,b):stat['cert']+=1;stat['maxdeg']=max(stat['maxdeg'],C.D.degree());out.append(dict(a=str(a),b=str(b),c=[js(C,ids)]));return True
            if depth>1 and C.ok:
                for B in Cs:
                    if meet(B,C,a,b):stat['cert']+=2;out.append(dict(a=str(a),b=str(b),c=[js(B,ids),js(C,ids)]));return True
                Cs.append(C)
    m=(a+b)/2
    if depth>5 and a==0:m=b/8
    return certify(rows,a,m,depth+1,ids,out) and certify(rows,m,b,depth+1,ids,out)
def prove(r,c,a,b,log=None):
    base,alts,np_=system(r,c);qa=max(float(a),.004);qm=(float(a)+float(b))/2;cache={}
    def val(ch):
        key=tuple(sorted(ch.items()))
        if key not in cache:
            R=base+[alts[i][j] for i,j in ch.items()];cache[key]=max(lp(R,q)[0] for q in(qa,qm,float(b)))
        return cache[key]
    def go(ch):
        out=[];ids=list(range(len(base)))+[[i,j] for i,j in sorted(ch.items())]
        if val(ch)<=1e-9 and certify(base+[alts[i][j] for i,j in sorted(ch.items())],a,b,0,ids,out):
            OUT.append(dict(ch={str(i):j for i,j in ch.items()},p=out))
            stat['leaf']+=1
            if log is not None:log.append({str(i):j for i,j in ch.items()})
            return True
        best=None
        for i in (range(np_) if any(q not in ch for q in range(np_)) else range(np_,len(alts))):
            if i in ch:continue
            vs=[val({**ch,i:j}) for j in range(len(alts[i]))];sc=sum(max(v,0)+1e-3*(v>1e-9) for v in vs)
            if best is None or sc<best[0]:best=(sc,i)
        if best is None:print('FAILED',r,c,a,b,ch,val(ch),flush=True);return False
        return all(go({**ch,best[1]:j}) for j in range(len(alts[best[1]])))
    return go({})
if __name__=='__main__':
    r,c=int(sys.argv[1]),int(sys.argv[2]);I=[fmpq(*map(int,v.split('/'))) for v in sys.argv[3:]]
    for a,b in zip(I,I[1:]):
        for z in stat:stat[z]=0
        t0=time.time();OUT.clear();ok=prove(r,c,a,b);
        if ok:
            import gzip;gzip.open('cert_%d%d_%s_%s.json.gz'%(r,c,str(a).replace('/','-'),str(b).replace('/','-')),'wt').write(json.dumps(dict(r=r,c=c,a=str(a),b=str(b),leaves=OUT),separators=(',',':')))
        print('crossing',(r,c),'q in',a,b,'PROVED' if ok else 'not proved',stat,'%.0fs'%(time.time()-t0),flush=True)
