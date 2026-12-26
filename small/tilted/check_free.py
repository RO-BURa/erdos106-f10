"""Independent check of the certificates for Theorem 44: the linear problem of Theorem 21 when the nine squares may tilt too. Only the Python standard library.
Polynomials in q = tan(t/2) are lists of Fractions, lowest degree first; all constraints are multiplied by 1 + q^2 or 2(1 + q^2) > 0."""
import sys,json,gzip,glob
from fractions import Fraction as F
def tr(p):
    p=list(p)
    while p and p[-1]==0:p.pop()
    return p
def add(p,r):
    n=max(len(p),len(r));return tr([(p[i] if i<len(p) else 0)+(r[i] if i<len(r) else 0) for i in range(n)])
def mul(p,r):
    if not p or not r:return []
    o=[F(0)]*(len(p)+len(r)-1)
    for i,a in enumerate(p):
        for j,b in enumerate(r):o[i+j]+=a*b
    return tr(o)
def neg(p):return [-a for a in p]
def ev(p,x):
    v=F(0)
    for a in reversed(p):v=v*x+a
    return v
def der(p):return tr([i*a for i,a in enumerate(p)][1:])
def divmod_(p,r):
    p=tr(p);q=[F(0)]*max(len(p)-len(r)+1,0)
    while len(p)>=len(r):
        f=p[-1]/r[-1];k=len(p)-len(r);q[k]=f;p=tr([a-(f*r[i-k] if i>=k else 0) for i,a in enumerate(p[:-1])]) if len(p)>1 else []
    return tr(q),p
def gcd(p,r):
    while r:p,r=r,divmod_(p,r)[1]
    return [a/p[-1] for a in p]
def nroots(p,a,b):
    """distinct roots in (a,b), p(a), p(b) nonzero"""
    p=divmod_(p,gcd(p,der(p)))[0] if len(p)>1 else p
    s=[p,der(p)]
    while s[-1]:s.append(neg(divmod_(s[-2],s[-1])[1]))
    s=s[:-1]
    def V(x):
        z=[v for v in (ev(t,x) for t in s) if v!=0];return sum((z[i]<0)!=(z[i+1]<0) for i in range(len(z)-1))
    return V(a)-V(b)
def strip(p,x):
    """remove the factor (q-x)^m; returns the rest and the parity of m"""
    m=0
    while p and ev(p,x)==0:p=divmod_(p,[-x,F(1)])[0];m+=1
    return p,m%2
def nonneg(p,a,b):
    p=tr(p)
    if not p:return True
    p,_=strip(p,a);p,m=strip(p,b)
    if m:p=neg(p)                                      # (q-b) is negative on (a,b)
    return ev(p,(a+b)/2)>0 and (len(p)==1 or nroots(p,a,b)==0)
STRICT=True
END=F(41,99);MARGIN=[]                             # at q = 41/99 the values -(1 + sum u) of all certificates
ONE=[F(1)];Q2=[F(1),F(0),F(1)];C=[F(1),F(0),F(-1)];S=[F(0),F(2)]
def lin(*t):
    d={}
    for f,v in t:d[v]=add(d.get(v,[]),f if isinstance(f,list) else [F(f)])
    return d
def constraints(r,c):
    """variables: u,x,y,t of square (i,j), position of P. Row i from below, column j from the left. x, y: left and lower side at their middle,
    t: half of the tilt. To first order the upper end of a left or right side is moved by -t, the lower end by +t, the right end of a lower or upper side by +t, the left end by -t."""
    V=lambda n,i,j:(n,i,j);base=[]
    def left(i,j,up):return [(1,V('x',i,j)),(-1 if up else 1,V('t',i,j))]
    def right(i,j,up):return left(i,j,up)+[(1,V('u',i,j))]
    def low(i,j,rt):return [(1,V('y',i,j)),(1 if rt else -1,V('t',i,j))]
    def top(i,j,rt):return low(i,j,rt)+[(1,V('u',i,j))]
    def le(a,b):return (lin(*a,*[(-f,v) for f,v in b]),[])
    for i in range(3):
        for e in(True,False):
            base+=[le([],left(i,0,e)),le(right(i,2,e),[]),le([],low(0,i,e)),le(top(2,i,e),[])]
            for j in range(2):base+=[le(right(i,j,e),left(i,j+1,e)),le(top(j,i,e),low(j+1,i,e))]
    two=mul([F(2)],Q2);w=neg(add(C,S))
    if c==0:base.append((lin((neg(two),'px')),w))
    if c==3:base.append((lin((two,'px')),w))
    if r==0:base.append((lin((neg(two),'py')),w))
    if r==3:base.append((lin((two,'py')),w))
    alts=[]
    # corner of the square next to the crossing; ex,ey = direction from the square to the crossing
    for i,j,ex,ey in((r-1,c-1,1,1),(r-1,c,-1,1),(r,c-1,1,-1),(r,c,-1,-1)):
        if i<0 or j<0 or i>2 or j>2:continue
        tx=(right if ex==1 else left)(i,j,ey==1);ty=(top if ey==1 else low)(i,j,ex==1);n=(C,S) if ex==ey else (S,C)
        A=lin(*[([F(ex*k)*a for a in two],v) for k,v in tx],([F(-ex)*a for a in two],'px'))
        B=lin(*[([F(ey*k)*a for a in two],v) for k,v in ty],([F(-ey)*a for a in two],'py'))
        E=lin(*[([F(2*ex*k)*a for a in n[0]],v) for k,v in tx],*[([F(2*ey*k)*a for a in n[1]],v) for k,v in ty],([F(-2*ex)*a for a in n[0]],'px'),([F(-2*ey)*a for a in n[1]],'py'))
        alts.append([(A,w),(B,w),(E,neg(Q2))])
    for i in range(2):
        for j in range(2):
            alts.append([le(right(i,j,True),left(i+1,j+1,False)),le(top(i,j,True),low(i+1,j+1,False))])
            alts.append([le(right(i+1,j,False),left(i,j+1,True)),le(top(i,j+1,False),low(i+1,j,True))])
    return base,alts
def covers(L,alts):
    """the leaves cover all combinations of alternatives"""
    if any(not l for l in L):return True
    if not L:return False
    com=set(L[0])
    for l in L:com&=set(l)
    for i in com:
        return all(covers([{a:b for a,b in l.items() if a!=i} for l in L if l[i]==j],alts) for j in range(len(alts[i])))
    return False
def certificate(z,base,alts,ch,a,b):
    """checks the identity; returns the polynomials that must be >= 0"""
    D=[F(v) for v in z['D']];tot={};val=list(D);polys=[]
    sg=1 if ev(D,(a+b)/2)>0 else -1
    for r,N in zip(z['rows'],z['N']):
        N=tr([F(v) for v in N])
        if isinstance(r,int):con=base[r]
        else:
            assert ch[r[0]]==r[1];con=alts[r[0]][r[1]]
        for v,f in con[0].items():tot[v]=add(tot.get(v,[]),mul(f,N))
        val=add(val,mul(con[1],N));polys.append([sg*t for t in N])
    for i in range(3):
        for j in range(3):assert tot.pop(('u',i,j),[])==tr(D)
    assert all(not v for v in tot.values())
    polys.append([-sg*t for t in val]);D=[sg*t for t in D]
    assert nonneg(D,a,b)
    # the bound is strict on (a,b] : the value has no zero there
    v=tr([-sg*t for t in val])
    global STRICT
    if not v or ev(v,b)==0 or (len(v)>1 and nroots(strip(v,a)[0],a,b)!=0):STRICT=False
    if b==END:MARGIN.append(ev(v,b)/ev(D,b))
    return polys
def run(f):
    z=json.load(gzip.open(f,'rt'));a0,b0=F(z['a']),F(z['b']);base,alts=constraints(z['r'],z['c']);L=[{int(i):j for i,j in l['ch'].items()} for l in z['leaves']];n=0
    assert covers(L,alts),'coverage'
    for l,ch in zip(z['leaves'],L):
        e=a0
        for p in sorted(l['p'],key=lambda p:F(p['a'])):
            a,b=F(p['a']),F(p['b']);assert a==e and b>a;e=b
            P=[[q for q in certificate(c,base,alts,ch,a,b) if not nonneg(q,a,b)] for c in p['c']];n+=len(P)
            if len(P)==1:assert not P[0]
            else:                                      # two certificates: one is valid up to a common root, the other after it
                assert len(P)==2 and P[0] and P[1];A,B=[[tr(q) for q in X] for X in P];g=[]
                assert all(ev(q,a)*ev(q,b)<0 and nroots(q,a,b)==1 for q in A+B)          # each changes its sign once
                assert len({ev(q,a)>0 for q in A})==len({ev(q,a)>0 for q in B})==1 and (ev(A[0],a)>0)!=(ev(B[0],a)>0)
                for q in A+B:g=gcd(g,q) if g else q                                      # and all at the same point
                assert len(g)>1 and ev(g,a)!=0 and ev(g,b)!=0 and nroots(g,a,b)==1
        assert e==b0
    return z['r'],z['c'],a0,b0,len(L),n
if __name__=='__main__':
    R={}
    for f in sorted(sys.argv[1:] or glob.glob('certificates/cert_*.json.gz')):
        r,c,a,b,l,n=run(f);R.setdefault((r,c),[]).append((a,b));print('crossing',(r,c),'q in [%s, %s]:'%(a,b),l,'cases',n,'certificates OK',flush=True)
    ok=True
    for k in((0,0),(0,1),(0,2),(1,1)):
        I=sorted(R.get(k,[]));end=END if k==(1,1) else F(29,70);full=bool(I) and I[0][0]==0 and all(I[i][1]==I[i+1][0] for i in range(len(I)-1)) and I[-1][1]==end;print(k,'complete, 0 < q <= %s'%end if full else 'INCOMPLETE');ok&=full
    # the last bit up to 45 degrees at (1,1): with tan(t0/2) = 41/99 the angle d = 45 degrees - t0 has tan d = 1/8119. A square of tilt t in [t0,45] contains one of
    # tilt t0 with side at least 1/(cos d + sin d) times its side. This costs at most tan d, which has to be less than the margin at t0.
    x=2*END/(1-END**2);td=(1-x)/(1+x);m=min(MARGIN) if MARGIN else F(0);good=m>td;ok&=good
    print('margin at q = 41/99: %.5f, needed more than %s: %s'%(m,td,good))
    print('tan(pi/8) < 29/70:',(F(29,70)+1)**2>2,'| strict for all tilts > 0:',STRICT,'| RESULT:','COMPLETE' if ok else 'incomplete')
