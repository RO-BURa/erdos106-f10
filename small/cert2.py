# One case tree for all tilts, certificates in a form that is easy to check: after q = (a + b z)/(1 + z) all coefficients are >= 0.
import sys,json,gzip,time,itertools
import numpy as np
from certify import *
from multiprocessing import Pool
def mob(p,a,b):
    n=p.degree();o=P0(0);A=fmpq_poly([a,b]);B=fmpq_poly([1,1])
    for k,v in enumerate(p.coeffs()):o+=v*A**k*B**(n-k)
    return o
def nn(p,a,b):return p==P0(0) or all(v>=0 for v in mob(p,a,b).coeffs())
def ends(p,a,b):return p(b)>0 and (a==0 or p(a)>0)
def norm(C):
    """divide by common factors, integer coefficients"""
    g=C.D
    for p in C.N:
        if p!=P0(0):g=g.gcd(p)
    L=[C.D//g]+[p//g for p in C.N]
    d=1;
    for p in L:
        for v in p.coeffs():d=d*int(v.q)//np.gcd.reduce([1]) if False else (d*int(v.q))//__import__('math').gcd(d,int(v.q))
    L=[p*d for p in L];c=0
    for p in L:
        for v in p.coeffs():c=__import__('math').gcd(c,int(v.p))
    L=[p/c for p in L];return L[0],L[1:]
def test(rows,sup,a,b):
    C=Cert(rows,sup)
    if not C.ok:return None
    D,N=norm(C);sg=1 if D((a+b)/2)>0 else -1;D=sg*D;N=[sg*p for p in N]
    V=D
    for i,p in zip(sup,N):V+=rows[i][1]*p
    return D,N,-V
def pack(sup,ids,D,N):return dict(rows=[ids[i] for i in sup],D=[int(v.p) for v in D.coeffs()],N=[[int(v.p) for v in p.coeffs()] for p in N])
def cover(rows,ids,a,b,depth,out):
    if depth>16:return False
    rng=np.random.default_rng(depth+1);seen=set();vm=None;Cs=[]
    for tr,f in enumerate((.5,.02,.98,.15,.85,.5,.5,.3,.7)):
        q=float(a)+(float(b)-float(a))*f
        if tr==5 and (vm is None or vm>-1e-6):break
        v,y_=lp(rows,q,0 if tr<5 else min(-vm,1)*(.1,.3,.6,.9)[tr-5],rng)
        if tr<5 and v>1e-9:return False
        if y_ is None:continue
        if vm is None:vm=v
        sup=tuple(i for i in range(len(rows)) if y_[i]>1e-9)
        if sup in seen:continue
        seen.add(sup);T=test(rows,list(sup),a,b)
        if T is None:continue
        D,N,V=T
        if not(ends(D,a,b) and nn(D,a,b)):continue
        bad=[p for p in N+[V] if not nn(p,a,b)]
        if not bad:out.append(dict(a=str(a),b=str(b),c=[pack(sup,ids,D,N)]));return True
        if depth>1:
            for (s2,D2,N2,V2,bad2) in Cs:
                g=bad[0]
                for p in bad+bad2:g=g.gcd(p)
                if g.degree()<1:continue
                if g(a)<0:g=-g
                # first certificate where g>=0
                for X,Y in(((sup,D,N,V,bad),(s2,D2,N2,V2,bad2)),((s2,D2,N2,V2,bad2),(sup,D,N,V,bad))):
                    if all(nn(p//g,a,b) for p in X[4]) and all(nn(-(p//g),a,b) for p in Y[4]):
                        d=1
                        for v_ in g.coeffs():d=d*int(v_.q)//__import__('math').gcd(d,int(v_.q))
                        out.append(dict(a=str(a),b=str(b),g=[int((v_*d).p) for v_ in g.coeffs()],c=[pack(X[0],ids,X[1],X[2]),pack(Y[0],ids,Y[1],Y[2])]));return True
            Cs.append((sup,D,N,V,bad))
    m=(a+b)/2
    if a==0 and depth>3:m=b/8
    m=fmpq(round(float(m)*4096),4096) if 0<depth<8 and a<fmpq(round(float(m)*4096),4096)<b else m
    return cover(rows,ids,a,m,depth+1,out) and cover(rows,ids,m,b,depth+1,out)
def job(x):
    r,c,T=x;base,alts,np_=system(r,c);a,b=fmpq(0),QMAX;cache={};L=[]
    def val(ch):
        k=tuple(sorted(ch.items()))
        if k not in cache:
            R=base+[alts[i][j] for i,j in ch.items()];cache[k]=max(lp(R,q)[0] for q in(.01,.12,.25,float(b)))
        return cache[k]
    def go(ch):
        out=[];ids=list(range(len(base)))+[[i,j] for i,j in sorted(ch.items())]
        if val(ch)<=1e-9 and cover(base+[alts[i][j] for i,j in sorted(ch.items())],ids,a,b,0,out):
            L.append(dict(ch=list(ch.items()),p=out));return True
        best=None
        for i in range(np_,len(alts)):
            if i in ch:continue
            vs=[val({**ch,i:j}) for j in range(2)];sc=sum(max(v,0)+1e-3*(v>1e-9) for v in vs)
            if best is None or sc<best[0]:best=(sc,i)
        if best is None:print('FAILED',T,ch,flush=True);return False
        return go({**ch,best[1]:0}) and go({**ch,best[1]:1})
    t0=time.time();ok=go(dict(enumerate(T)));return T,ok,L,time.time()-t0
if __name__=='__main__':
    r,c=int(sys.argv[1]),int(sys.argv[2]);np_=system(r,c)[2];J=[(r,c,T) for T in itertools.product(range(3),repeat=np_)];O=[];n=m=0
    with Pool(2) as q:
        for T,ok,L,t in q.imap(job,J):
            n+=len(L);m+=sum(len(p['c']) for l in L for p in l['p']);print(T,ok,len(L),'total leaves',n,'certs',m,'%.0fs'%t,flush=True);O.append((T,L))
    gzip.open('tree_%d%d.json.gz'%(r,c),'wt').write(json.dumps(O,separators=(',',':')))
