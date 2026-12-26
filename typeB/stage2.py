"""Stage 2: the test of Theorem 45 for whole faces. A state is a face: linear constraints diff<=0. All conditions that are used hold at a
generic point of the face; the parts of the face where one of the used strict inequalities fails are treated as new states."""
import sys,time,random,itertools,collections,numpy as np
from scipy.optimize import linprog,milp,LinearConstraint,Bounds
k=int(sys.argv[1]);n=k*k+1;EPS=1e-6
# diff names: ('E',ax,i,j)=hi_i-lo_j ; ('H',ax,i,j)=hi_i-hi_j ; ('L',ax,i,j)=lo_i-lo_j ; sign s: s*diff<=0
def vec(d):
    t,ax,i,j=d;r=np.zeros(3*n);r[3*i+ax]+=1;r[3*j+ax]-=1
    if t in'EH':r[3*i+2]+=1
    if t=='H':r[3*j+2]-=1
    return r
DI=[('E',a,i,j) for a in(0,1) for i in range(n) for j in range(n) if i!=j]+[(t,a,i,j) for t in'HL' for a in(0,1) for i in range(n) for j in range(i+1,n)]
IX={d:q for q,d in enumerate(DI)};DM=np.array([vec(d) for d in DI])
def nm(t,a,i,j,s):  # normal form
    if t in'HL' and i>j:return (t,a,j,i),-s
    return (t,a,i,j),s
WA=[]
for i in range(n):
    for f in(0,1):
        r=np.zeros(3*n);r[3*i+f]=1;r[3*i+2]=1;WA.append(r)
WA=np.array(WA);EQ=np.zeros((1,3*n));EQ[0,2::3]=1;nlp=0
class Face:
    def __init__(s,cons):
        s.c=cons;s.A=np.vstack([WA]+[sg*DM[IX[d]] for d,sg in cons]);s.b=np.r_[np.full(2*n,float(k)),np.zeros(len(cons))];s.pool=[]
    def lp(s,c,add=True):
        global nlp;nlp+=1
        r=linprog(c,A_ub=s.A,b_ub=s.b,A_eq=EQ,b_eq=[k*k],bounds=(0,None),method='highs')
        if r.status==2:return None
        assert r.status==0,r.status
        if add:s.pool.append(r.x)
        return r
    def generic(s):
        for t in range(12):
            if s.lp(rng.standard_normal(3*n)) is None:return False
        V=np.array(s.pool)@DM.T;mx=V.max(0);mn=V.min(0);s.le=np.zeros(len(DI),bool);s.ge=np.zeros(len(DI),bool)
        for q in range(len(DI)):
            for sg,B in((1,s.le),(-1,s.ge)):
                m=mx[q] if sg>0 else -mn[q]
                if m>EPS*10:continue
                r=s.lp(-sg*DM[q]);v=s.pool[-1]@DM.T;mx=np.maximum(mx,v);mn=np.minimum(mn,v);B[q]=-r.fun<EPS*10
        for i in range(n):
            if max(p[3*i+2] for p in s.pool)<1e-6:
                c=np.zeros(3*n);c[3*i+2]=-1
                if -s.lp(c).fun<1e-6:s.grid=True;return True
        s.grid=False;w=rng.dirichlet(np.ones(len(s.pool)));s.x=.5*np.mean(s.pool,0)+.5*w@np.array(s.pool);v=DM@s.x
        # a value 0 at the generic point must be implied
        s.ok=all((abs(v[q])<1e-7)==(s.le[q] and s.ge[q]) for q in range(len(DI)));s.gap=min([abs(t) for t in v if abs(t)>1e-7]+[1]);return True
    def possible(s,d,sg):  # is sg*diff<=0 possible somewhere on the face?
        q=IX[d];v=sg*(np.array(s.pool)@DM[q])
        if v.min()<EPS:return True
        r=s.lp(sg*DM[q]);return r.fun<EPS
def canon(F):
    M=np.zeros((2,3,n,n),int)  # code of (E|H|L)[i][j]: 1 le, 2 ge
    for q,(t,a,i,j) in enumerate(DI):
        c=int(F.le[q])+2*int(F.ge[q]);u='EHL'.index(t);M[a,u,i,j]=c
        if u:M[a,u,j,i]=(c>>1)|((c&1)<<1)
    best=None
    def flip(A):return np.array([A[0].T,A[2].T,A[1].T])   # x -> k-x
    for g in range(8):
        a,b=(M[1],M[0]) if g&4 else (M[0],M[1])
        if g&1:a=flip(a)
        if g&2:b=flip(b)
        C=np.zeros((n,n),int)
        for A in(a,b):
            for u in range(3):C=C*4+A[u]
        C=C*4096+C.T
        for i in range(n):C[i,i]=0
        def ref(c):
            while 1:
                K=[(c[i],tuple(sorted((c[j],int(C[i,j])) for j in range(n) if j!=i))) for i in range(n)];S=sorted(K);d=[S.index(x) for x in K]
                if d==c:return c
                c=d
        def go(c):
            nonlocal best
            c=ref(c);cn=collections.Counter(c);m=[v for v in sorted(cn) if cn[v]>1]
            if not m:
                o=np.argsort(c);s=C[np.ix_(o,o)].tobytes()
                if best is None or s<best:best=s
                return
            for i in range(n):
                if c[i]==m[0]:go([c[j]+(1 if j!=i and c[j]==m[0] else 0) for j in range(n)])
        go([0]*n)
    return best
TOL=1e-7;BM=30;TH=.01   # a gap w between aligned sides: crosswise sum <= k-w, sum along the line <= k+TH*w (small tilts)
def rows(F):
    """all conditions at the generic point: (coefficients, rhs, facts); a fact (d,sg) says: the condition may fail only where sg*diff<=0"""
    x=F.x;lo=[[x[3*i+a] for i in range(n)] for a in(0,1)];hi=[[x[3*i+a]+x[3*i+2] for i in range(n)] for a in(0,1)];T=TOL;R=[];nv=[2*n];OR={};CV=[]
    def orient(i,j):
        q=(min(i,j),max(i,j))
        if q not in OR:OR[q]=nv[0];nv[0]+=1
        return OR[q]
    for a in(0,1):
        o=1-a;c=sorted({v for i in range(n) for v in(lo[a][i],hi[a][i])});seen=set()
        for p,q in zip(c,c[1:]):
            if q-p>T:
                m=(p+q)/2;S=frozenset(i for i in range(n) if lo[a][i]<m<hi[a][i])
                if S and S not in seen:seen.add(S);R.append(({i:1 for i in S},0,[nm('E',a,i,j,1) for i in S for j in S if i!=j]))
        for x0 in [v for q,v in enumerate(c) if q==0 or v-c[q-1]>T]:
            V=[i for i in range(n) if abs(hi[a][i]-x0)<T];U=[i for i in range(n) if abs(lo[a][i]-x0)<T];In=[i for i in range(n) if lo[a][i]<x0-T and hi[a][i]>x0+T];B={}
            if not V or not U:continue
            def side(i,end,right):
                S=[];f=[]
                for j in range(n):
                    if j==i or not (lo[a][j]>=hi[a][i]-T if right else hi[a][j]<=lo[a][i]+T):continue
                    if end:
                        if lo[o][j]<hi[o][i]-T and hi[o][j]>=hi[o][i]-T:
                            S.append(j);f.append(nm('E',o,i,j,1))
                            if hi[o][j]>hi[o][i]+T:f.append(nm('H',o,j,i,1))
                    else:
                        if hi[o][j]>lo[o][i]+T and lo[o][j]<=lo[o][i]+T:
                            S.append(j);f.append(nm('E',o,j,i,1))
                            if lo[o][j]<lo[o][i]-T:f.append(nm('L',o,i,j,1))
                return S,f
            def gapf(v,u): # strict gap on the other axis: fact that excludes contact in a corner
                return [nm('E',o,v,u,-1)] if hi[o][v]<=lo[o][u]+T else [nm('E',o,u,v,-1)]
            cor={}
            for v in V:
                for u in U:
                    g=max(lo[o][v],lo[o][u])-min(hi[o][v],hi[o][u])
                    if g<-T:continue
                    z=nv[0];nv[0]+=2;B[v,u]=z;CV.append(z+1);R.append(({z+1:1,z:-10},0,[]));cor[v,u]=abs(g)<T;gf=[] if cor[v,u] else gapf(v,u)
                    for ev in(0,1):
                        for eu in(0,1):
                            cv=ev if a==0 else 1-ev;cu=1-eu if a==0 else eu
                            s1,f1=side(v,ev,False);s2,f2=side(u,eu,True);d=dict(collections.Counter([v,u]+s1+s2));r=BM*3
                            d[z]=BM;d[z+1]=1;d[n+v]=BM if cv else -BM;r-=0 if cv else BM;d[n+u]=d.get(n+u,0)+(BM if cu else -BM);r-=0 if cu else BM
                            if cor[v,u]:
                                w=orient(v,u)
                                if a==0:d[w]=-BM
                                else:d[w]=BM;r+=BM
                            R.append((d,r,f1+f2+gf))
            for p in range(1,len(V)+1):
                for VV in itertools.combinations(V,p):
                    for q in range(1,len(U)+1):
                        for UU in itertools.combinations(U,q):
                            if any((v,u) not in B for v in VV for u in UU):continue
                            d={i:1 for i in VV+UU+tuple(In)};r=0;f=[]
                            for j in In:f+=[nm('E',a,j,UU[0],1),nm('E',a,VV[0],j,1)]
                            for v in VV:
                                for u in UU:
                                    d[B[v,u]+1]=-TH
                                    if cor[v,u]:
                                        w=orient(v,u)
                                        if a==0:d[w]=d.get(w,0)-BM
                                        else:d[w]=d.get(w,0)+BM;r+=BM
                                    else:f+=gapf(v,u)
                            R.append((d,r,f))
    # paths that change their height inside squares: S1,S2,.. one after the other along the axis p, height changes inside S need a sign of its tilt
    for p in(0,1):
        c=1-p;pat={}
        def ext(seq,req,L,H,facts,tot):   # current height: any value in (max lo[L], min hi[H])
            if abs(tot-k)<1e-6:
                q=(frozenset(seq),req)
                if req and (q not in pat or len(facts)<len(pat[q])):pat[q]=facts
            if tot>k-1e-7:return
            i=seq[-1]
            for j in range(n):
                if j in seq or lo[p][j]<hi[p][i]-T:continue
                if min(hi[c][i],hi[c][j])-max(lo[c][i],lo[c][j])<T:continue
                f=facts|{nm('E',c,i,j,1),nm('E',c,j,i,1)};t2=tot+x[3*j+2]
                a0=max(lo[c][v] for v in L);b0=min(hi[c][v] for v in H);nf=lambda A,B:{nm('E',c,b,a,1) for a in A for b in B if a!=b}
                if max(a0,lo[c][j])<min(b0,hi[c][j])-T:ext(seq+(j,),req,L|{j},H|{j},f|nf(L|{j},H|{j}),t2)
                if len(seq)>1:
                    I={i,j}
                    if a0<min(hi[c][v] for v in I)-T and (i,0) not in req:ext(seq+(j,),req|{(i,1)},L|I,I,f|nf(L|I,I),t2)      # up inside i
                    if b0>max(lo[c][v] for v in I)+T and (i,1) not in req:ext(seq+(j,),req|{(i,0)},I,H|I,f|nf(I,H|I),t2)      # down inside i
        for i in range(n):ext((i,),frozenset(),frozenset([i]),frozenset([i]),frozenset(),x[3*i+2])
        for (S,req),f in pat.items():
            if any((S,r2) in pat and r2<req and pat[S,r2]<=f for r2 in map(frozenset,itertools.chain.from_iterable(itertools.combinations(req,m) for m in range(len(req))))):continue
            d={i:1 for i in S}
            # sum d <= BM*(number of wrong signs)
            r=sum(BM for i,up in req if (up==1)==(p==1))
            for i,up in req:
                ccw=(up==1)==(p==1);d[n+i]=BM if ccw else -BM
            R.append((d,r,sorted(f,key=str)))
    # only sums that are equal to k on the face give sum(d) <= 0; the others have room
    sl=[k-sum(c*x[3*i+2] for i,c in d.items() if i<n) if any(i<n for i in d) else 0 for d,r,f in R]
    assert min(sl)>-1e-5,min(sl)
    F.near=min([v for v in sl if v>1e-6]+[9])
    return [r for r,v in zip(R,sl) if v<=1e-6],(nv[0],CV)
def solve(R,nv,use):
    nv,CV=nv
    A=np.zeros((len(use),nv));b=np.zeros(len(use))
    for r,q in enumerate(use):
        for c,v in R[q][0].items():A[r,c]+=v
        b[r]=R[q][1]
    c=np.zeros(nv);c[:n]=-1
    ub=np.ones(nv);ub[CV]=10;it=np.r_[np.zeros(n),np.ones(nv-n)];it[CV]=0
    z=milp(c,constraints=LinearConstraint(A,-np.inf,b),bounds=Bounds(np.r_[-np.ones(n),np.zeros(nv-n)],ub),integrality=it,options=dict(time_limit=20))
    if z.x is None or z.status!=0:raise TimeoutError
    return -z.fun,z.x
def close(F):
    """None if open, otherwise the list of new states"""
    R,nv=rows(F);cache={}
    def kids(q):
        out=[]
        for f in R[q][2]:
            if f not in cache:cache[f]=F.possible(*f)
            if cache[f]:out.append(f)
        return out
    K=[set(kids(q)) for q in range(len(R))];use=[q for q in range(len(R)) if not K[q]]   # conditions that hold on the whole face are free
    have=set()
    while 1:
        v,x=solve(R,nv,use) if use else (n,np.r_[np.ones(n),np.zeros(nv[0]-n)])
        if v<1e-6:break
        cand=[]
        for q in range(len(R)):
            if q in use:continue
            e=sum(c*x[i] for i,c in R[q][0].items())-R[q][1]
            if e>1e-6:cand.append((len(K[q]-have),-e,q))
        if not cand:return None,v,x
        q=min(cand)[2];use.append(q);have|=K[q];use+=[t for t in range(len(R)) if t not in use and K[t]<=have]
    # drop facts greedily
    for f in sorted(have,key=str):
        u=[q for q in use if K[q]<=have-{f}]
        if u and solve(R,nv,u)[0]<1e-6:have.discard(f);use=u
    return [F.c+[f] for f in sorted(have,key=str)],0,None
if __name__=='__main__':
    TL=float(sys.argv[3]);part,parts=(int(sys.argv[4]),int(sys.argv[5])) if len(sys.argv)>5 else (0,1);rng=np.random.default_rng(5);t0=time.time();todo=[]
    L=open(sys.argv[2]).read().split()[part::parts]
    for s in L:
        c=[];p=0
        for i in range(n):
            for j in range(i+1,n):
                q=ord(s[p])-97;p+=1
                for bit,(a,u,v) in enumerate([(0,i,j),(0,j,i),(1,i,j),(1,j,i)]):
                    if q>>bit&1:c.append((('E',a,u,v),1))
        todo.append((c,0))
    st=collections.Counter();seen=set();op=[];h=0
    while h<len(todo) and time.time()-t0<TL:
        c,dep=todo[h];h+=1;F=Face(c)
        if not F.generic():st['empty']+=1;continue
        if F.grid:st['grid']+=1;continue
        key=canon(F)
        if key in seen:st['repeated']+=1;continue
        seen.add(key)
        if not F.ok or F.gap<2e-5:st['bad generic']+=1;op.append(('gen',F.gap,c));continue
        try:r,v,x=close(F)
        except TimeoutError:st['OPEN (time)']+=1;op.append(('time',np.round(F.x.reshape(n,3),4).tolist(),dep));continue
        if r is None:st['OPEN']+=1;st['OPEN depth %d'%dep]+=1;op.append((round(v,4),np.round(F.x.reshape(n,3),4).tolist(),np.round(x[:n],2).tolist(),dep));continue
        st['closed']+=1;st['depth %d'%dep]+=1;todo+=[(q,dep+1) for q in r]
        if h%20==0:print(h,len(todo),dict(st),round(time.time()-t0),flush=True)
    print('k',k,'part',part,parts,'done' if h==len(todo) else 'TIME','states',h,len(todo),dict(st),'lps',nlp,'time',round(time.time()-t0))
    for o in op:print(o)
