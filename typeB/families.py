"""Whole families: one certificate for all packings of a family. For fixed multipliers the bound of Theorem 47 is a convex function of the
packing, so it is enough to check the vertices of the family. Parts where a used strict inequality fails become new families."""
import sys;ARG=list(sys.argv);sys.argv=['x',ARG[1]];exec(open('stage2.py').read().split("if __name__=='__main__':")[0]);sys.argv=ARG
import scipy.sparse as sp,clarabel
from vertices import vertices
T=1e-7;EPSG=1e-5
def e3(*q):
    r=np.zeros(3*n)
    for i,v in q:r[i]+=v
    return r
class Fam:
    def __init__(s,F):
        s.F=F;x=F.x;s.lo=[[x[3*i+a] for i in range(n)] for a in(0,1)];s.hi=[[x[3*i+a]+x[3*i+2] for i in range(n)] for a in(0,1)];s.cache={}
        I=[[int(v) for v in r]+[int(b)] for r,b in zip(F.A,F.b)]+[[-1 if t==3*i+f else 0 for t in range(3*n)]+[0] for i in range(n) for f in range(3)]
        V=np.array(F.pool);Eq=[r for r in I if np.abs(V@np.array(r[:-1],float)-r[-1]).max()<1e-6]+[[1 if t%3==2 else 0 for t in range(3*n)]+[k*k]]
        s.dim,v=vertices(I,Eq,3*n);s.V=np.array(v);s.grid=s.V[:,2::3].min(1)<1e-9
        s.more=False;s.y=None;s.cert=[];s.rows();s.cover()
    def poss(s,f):
        if f not in s.cache:
            v=f[1]*(s.V@DM[IX[f[0]]]);s.cache[f]=v.min()<1e-9
        return s.cache[f]
    def facts(s,fs):return frozenset(f for f in fs if s.poss(f))
    def rows(s):
        lo,hi=s.lo,s.hi;s.R=[];s.C={};s.X=[];s.wall=[];s.side=None;s.rc={}
        def side(i,a,sg,y,m,fx,tm):
            o=1-a;fx[4*i+a]+=m;fx[4*i+2]+=m*sg/2;yc=e3((3*i+o,1),(3*i+2,.5));tm[i]=tm.get(i,0)+m*(-1 if a==0 else 1)*(y-yc)
        s.side=side;L=lambda q,o:e3((3*q+o,1));H=lambda q,o:e3((3*q+o,1),(3*q+2,1))
        for a in(0,1):
            o=1-a
            for i in range(n):
                for sg in(1,-1):
                    if abs((hi[a][i]-k) if sg>0 else lo[a][i])<T:
                        s.wall.append((i,a,sg))
                        for y in(L(i,o),H(i,o)):fx=np.zeros(4*n);tm={};side(i,a,sg,y,sg,fx,tm);s.R.append((fx,tm,frozenset(),None))
            for i in range(n):
                for j in range(n):
                    if i==j or abs(hi[a][i]-lo[a][j])>T:continue
                    l=max(lo[o][i],lo[o][j]);h=min(hi[o][i],hi[o][j])
                    if h-l>T:
                        f0=[nm('E',o,i,j,1),nm('E',o,j,i,1)]
                        for w,g in((0,lo),(1,hi)):
                            for p,q in((i,j),(j,i)):   # end of p used as the height
                                d=g[o][p]-g[o][q]
                                if w==1:d=-d
                                if d<-T or (abs(d)<T and p>q):continue
                                f=list(f0)
                                if d>T:f.append(nm('L',o,p,q,1) if w==0 else nm('H',o,q,p,1))
                                fx=np.zeros(4*n);tm={};y=(L if w==0 else H)(p,o);side(i,a,1,y,1,fx,tm);side(j,a,-1,y,-1,fx,tm);s.R.append((fx,tm,s.facts(f),None))
                        s.X.append((i,j,a,s.facts(f0)))
                    elif h-l>-T:
                        y=H(i,o) if abs(hi[o][i]-lo[o][j])<T else L(i,o);fx=np.zeros(4*n);tm={};side(i,a,1,y,1,fx,tm);side(j,a,-1,y,-1,fx,tm);q=(min(i,j),max(i,j))
                        s.R.append((fx,tm,frozenset(),(q,a)));s.C[q]=1
        s.cor=sorted(s.C)
    def extra(s):
        """contacts at other heights: edges and centres of squares, if they are inside the contact at all vertices of the cell"""
        key=s.V.tobytes()
        if key in s.rc:return s.rc[key]
        out=[];V=s.V;names={}
        for o in(0,1):
            f=[]
            for q in range(n):f+=[e3((3*q+o,1)),e3((3*q+o,1),(3*q+2,1)),e3((3*q+o,1),(3*q+2,.5))]
            names[o]=[(y,V@y) for y in f]
        def add(l,h,o,mk):
            done=[l,h]
            for y,v in names[o]:
                if (v>=l-1e-9).all() and (v<=h+1e-9).all() and not any(np.abs(v-d).max()<1e-9 for d in done):done.append(v);mk(y)
        for i,j,a,f in s.X:
            o=1-a;l=np.maximum(V[:,3*i+o],V[:,3*j+o]);h=np.minimum(V[:,3*i+o]+V[:,3*i+2],V[:,3*j+o]+V[:,3*j+2])
            def mk(y):fx=np.zeros(4*n);tm={};s.side(i,a,1,y,1,fx,tm);s.side(j,a,-1,y,-1,fx,tm);out.append((fx,tm,f,None))
            add(l,h,o,mk)
        for i,a,sg in s.wall:
            o=1-a
            def mk(y):fx=np.zeros(4*n);tm={};s.side(i,a,sg,y,sg,fx,tm);out.append((fx,tm,frozenset(),None))
            add(V[:,3*i+o],V[:,3*i+o]+V[:,3*i+2],o,mk)
        s.rc[key]=out
        if len(s.rc)>300:s.rc.clear()
        return out
    def cover(s):
        lo,hi=s.lo,s.hi;S_=s.F.x[2::3];s.cov=[]
        for a in(0,1):
            o=1-a;c=sorted({v for i in range(n) for v in(lo[a][i],hi[a][i])});seen=set()
            for p,q in zip(c,c[1:]):
                if q-p>T:
                    m=(p+q)/2;S=frozenset(i for i in range(n) if lo[a][i]<m<hi[a][i])
                    if S not in seen and abs(sum(S_[i] for i in S)-k)<1e-6:seen.add(S);s.cov.append((S,(),s.facts([nm('E',a,i,j,1) for i in S for j in S if i!=j]),()))
            for x0 in [v for q,v in enumerate(c) if q==0 or v-c[q-1]>T]:
                V=[i for i in range(n) if abs(hi[a][i]-x0)<T];U=[i for i in range(n) if abs(lo[a][i]-x0)<T];In=[i for i in range(n) if lo[a][i]<x0-T and hi[a][i]>x0+T]
                for r in range(2,len(V)+len(U)+1):
                    for S in itertools.combinations(V+U,r):
                        v=[i for i in S if i in V];u=[i for i in S if i in U]
                        if not v or not u or abs(sum(S_[i] for i in S)+sum(S_[i] for i in In)-k)>1e-6:continue
                        seq=sorted(list(S)+In,key=lambda i:lo[o][i])
                        if any(hi[o][i]>lo[o][j]+T for i,j in zip(seq,seq[1:])):continue
                        J=[];last=None;btw=[];f=[nm('E',a,j,u[0],1) for j in In]+[nm('E',a,v[0],j,1) for j in In];need=[]
                        for i in seq:
                            if i in In:btw.append(i);continue
                            if last is not None and (last in v)!=(i in v):
                                vv,uu=(last,i) if last in v else (i,last);J.append((a,vv,uu,last in v,tuple(btw)))
                                if not btw:
                                    if abs(lo[o][i]-hi[o][last])<T:need.append(((min(i,last),max(i,last)),1-a))   # must be separated along the other axis
                                    else:f.append(nm('E',o,last,i,-1))
                            last=i;btw=[]
                        J=[j+(tuple(v),tuple(u)) for j in J]
                        s.cov.append((frozenset(seq),tuple(J),s.facts(f),tuple(need)))
    def covers(s,ori,ban,maxn=10):
        ok=[c for c in s.cov if not c[2]&ban and all(ori.get(q)==a for q,a in c[3])];m=len(ok);out=[];cuts=[]
        if not m:return out
        js=sorted({J for c in ok for J in c[1]},key=str);fs=sorted({f for c in ok for f in c[2]},key=str);q=len(js);g=len(fs)
        for it in range(maxn):
            L=[];lb=[];ub=[]
            def add(d,l,u):
                r=np.zeros(m+q+g)
                for i,v in d:r[i]+=v
                L.append(r);lb.append(l);ub.append(u)
            for i in range(n):add([(x,1) for x,c in enumerate(ok) if i in c[0]],1,1)
            for x,c in enumerate(ok):
                for J in c[1]:add([(x,1),(m+js.index(J),-1)],-9,0)
                for f in c[2]:add([(x,1),(m+q+fs.index(f),-1)],-9,0)
            if q:add([(m+y,1) for y in range(q)],0,1)       # one aligned pair
            for cs in cuts:add([(m+y,1) for y in cs],-9,0) if cs else None
            z=milp(np.r_[np.full(m,1e-4),np.full(q,1.),np.full(g,.05)],constraints=LinearConstraint(np.array(L),lb,ub),bounds=Bounds(0,1),integrality=np.r_[np.zeros(m),np.ones(q+g)])
            if z.x is None:break
            cs=[y for y in range(q) if z.x[m+y]>.5];us=[x for x in range(m) if z.x[x]>1e-7]
            lam=sum(z.x[x]*len(ok[x][1]) for x in us);out.append((lam,js[cs[0]] if cs else None,frozenset().union(*[ok[x][2] for x in us])))
            if not cs:break
            cuts.append(cs)
        return out
    def scen(s,J):
        a,v0,u0,up,b,VV,UU=J;good=(1 if up else -1)*(1 if a==0 else -1)
        for m in(b if b else (v0,u0)):          # the square whose tilt gives the slope at the bend
            for v in VV:                        # the gap of every pair, not only of the two squares next to the bend
                for u in UU:
                    for sv in(1,-1):
                        for su in(1,-1):
                            if (m==v and sv!=-good) or (m==u and su!=-good):continue
                            yield m,sv,su,good,v,u
    def cone(s,J,lam,sc,ori,ban):
        """smallest possible worst value over the vertices"""
        m,sv,su,good,v,u=sc;a,_,_,up,b=J[:5];R=[r for r in s.R+(s.extra() if s.more else []) if not r[2]&ban and (r[3] is None or ori.get(r[3][0])==r[3][1])];N=len(R)
        oth=[q for q in b if q!=m];nv=N+1+2+len(oth)   # mu, nu (sum d), alpha_v, alpha_u, beta
        fx=np.zeros(4*n);fx[4*u+a]+=1;fx[4*u+2]-=.5;fx[4*v+a]-=1;fx[4*v+2]-=.5
        # w = fx.z + s_u/2 su t_u + s_v/2 sv t_v ; fx - sum mu fx_r + nu*sum d = 0
        Aeq=np.array([r[0] for r in R]+[np.where(np.arange(4*n)%4==2,-1.,0)]+[np.zeros(4*n)]*(2+len(oth))).T;keep=[q for q in range(4*n) if q%4!=3];Aeq=Aeq[keep];beq=fx[keep]
        nV=len(s.V);act=set([m,v,u]+oth);
        for r in R:act|=set(r[1])
        act=sorted(act);S=s.V[:,2::3];col={}
        TM=np.zeros((n,nv,3*n))
        for q,r in enumerate(R):
            for i,f in r[1].items():TM[i,q]-=f
        TM_v=np.einsum('iqx,vx->viq',TM,s.V)     # coefficient of t_i at each vertex
        const=np.zeros((nV,n));const[:,u]+=su*S[:,u]/2;const[:,v]+=sv*S[:,v]/2
        TM_v[:,v,N+1]+=sv;TM_v[:,u,N+2]+=su
        for q,o_ in enumerate(oth):TM_v[:,o_,N+3+q]+=-good
        # variables: mu.., tau, r[v,i]
        ri={};tot=nv+1
        for vv in range(nV):
            for i in act:
                if i!=m:ri[vv,i]=tot;tot+=1
        A=[];bb=[];cones=[]
        for r,q in zip(Aeq,beq):A.append({j:r[j] for j in np.nonzero(r)[0]});bb.append(q)
        z0=0
        for vv in range(nV):
            for i in act:
                if i!=m and S[vv,i]<1e-9:
                    d={j:TM_v[vv,i,j] for j in range(nv) if abs(TM_v[vv,i,j])>1e-12}
                    if d:A.append(d);bb.append(-const[vv,i])
        cones.append(clarabel.ZeroConeT(len(A)));p=0
        for j in range(nv):A.append({j:-1});bb.append(0);p+=1
        for vv in range(nV):
            d={j:-good*lam*TM_v[vv,m,j] for j in range(nv) if abs(TM_v[vv,m,j])>1e-12}
            for q in range(len(oth)):d[N+3+q]=d.get(N+3+q,0)-lam
            for i in act:
                if i!=m:d[ri[vv,i]]=1
            if not s.grid[vv]:d[nv]=-1
            A.append(d);bb.append(good*lam*const[vv,m]+S[vv,m]/2);p+=1
        A.append({nv:-1});bb.append(5);p+=1
        cones.append(clarabel.NonnegativeConeT(p))
        for vv in range(nV):
            for i in act:
                if i==m:continue
                if S[vv,i]<1e-9:A.append({ri[vv,i]:-1});bb.append(0);cones.append(clarabel.NonnegativeConeT(1));continue
                # (lam c)^2 <= 2 s r  : |(2 lam c, 2s-r)| <= 2s+r
                g=S[vv,i];A+=[{ri[vv,i]:-1},{j:-2*lam*TM_v[vv,i,j] for j in range(nv) if abs(TM_v[vv,i,j])>1e-12},{ri[vv,i]:1}];bb+=[2*g,2*lam*const[vv,i],2*g];cones.append(clarabel.SecondOrderConeT(3))
        I_=[];K_=[];D_=[]
        for r,d in enumerate(A):
            for j,v_ in d.items():I_.append(r);K_.append(j);D_.append(float(v_))
        M=sp.csc_matrix((D_,(I_,K_)),shape=(len(A),tot));best=9
        AE=np.array(Aeq,float)
        for reg,tol,red in((1e-7,1e-8,True),(1e-6,1e-7,True),(1e-5,1e-7,False),(1e-4,1e-8,True),(0,1e-9,False),(1e-3,1e-8,False)):
            c=np.zeros(tot);c[nv]=1;c[:nv]=reg
            st=clarabel.DefaultSettings();st.verbose=False;st.tol_gap_abs=st.tol_gap_rel=st.tol_feas=tol;st.presolve_enable=red;st.max_iter=100
            z=clarabel.DefaultSolver(sp.csc_matrix((tot,tot)),c,M,np.array(bb,float),cones,st).solve()
            if 'Infeasible' in str(z.status) and 'Almost' not in str(z.status):return 9
            y=np.array(z.x[:nv])
            if not np.isfinite(y).all():continue
            # check of the multipliers by direct evaluation: repair the equations by least squares, no negative multipliers
            y=np.maximum(y,0);act_=y>1e-9
            for _ in range(3):
                d=np.zeros(nv);d[act_]=np.linalg.lstsq(AE[:,act_],beq-AE@y,rcond=None)[0];y=np.maximum(y+d,0)
            if np.abs(AE@y-beq).max()>1e-9:continue
            w=-9.
            for vv in range(nV):
                co=const[vv]+TM_v[vv]@y;g=-good*lam*co[m]-S[vv,m]/2-lam*sum(y[N+3+q] for q in range(len(oth)));bad=False
                for i in act:
                    if i==m:continue
                    if S[vv,i]<1e-9:
                        if abs(co[i])>1e-7:bad=True
                    else:g+=(lam*co[i])**2/(2*S[vv,i])
                if bad:w=9;break
                if s.grid[vv]:
                    if g>2e-7:w=9;break
                else:w=max(w,g)
            best=min(best,w)
            if best<-EPSG:s.y=(y,R,TM,fx);return best
        return best
    def solve(s,ori,ban,depth=0):
        """(value, facts used is implied by ban) : worst value; every corner orientation"""
        best=9
        for lam,J,f in s.covers(ori,ban):
            if J is None:return -5
            v=-5;cs=[]
            for sc in s.scen(J):
                v=max(v,s.cone(J,lam,sc,ori,ban));cs.append((dict(ori),J,lam,sc,s.y))
                if v>=best:break
            best=min(best,v)
            if best<-EPSG:
                s.cert+=cs;return best
        free=[q for q in s.cor if q not in ori]
        if not free or depth>5:return best
        # prefer corners that a cover needs
        nd=collections.Counter(q for c in s.cov for q,a in c[3] if q in free);q=max(free,key=lambda q:nd[q]);w=-9
        for a in(0,1):
            w=max(w,s.solve({**ori,q:a},ban,depth+1))
            if w>-EPSG and w>1e-6:return w
        return w
from scipy.spatial import Delaunay
class Cells:
    """the family is cut into simplices when one certificate is not enough. zero: points where the best value is 0 (ties) or the grid"""
    def __init__(s,fam):s.f=fam;s.z={};s.ties=[];s.used=set();s.ncell=0;s.nmore=0;s.worst=-9;s.allf=frozenset().union(*[r[2] for r in fam.R],*[c[2] for c in fam.cov])
    def alone(s,p):
        key=tuple(np.round(p,9))
        if key not in s.z:
            if p[2::3].min()<1e-9:s.z[key]=0.
            else:
                s.f.V=p[None];s.f.grid=np.array([False]);s.z[key]=s.f.solve({},frozenset())
        return s.z[key]
    def cell(s,V,ban):
        s.f.V=V;s.f.grid=np.array([s.zero[tuple(np.round(p,9))] for p in V]);return s.f.solve({},ban)
    def run(s,V,depth=0,simplex=False):
        f=s.f;s.zero={}
        for p in V:
            v=s.alone(p)
            if v>1e-6:return False
        s.zero={key:v>-1e-5 for key,v in s.z.items()};Z=[s.zero[tuple(np.round(p,9))] for p in V]
        if all(Z):
            if all(p[2::3].min()<1e-9 for p in V) and len(V)==1:return True
            if s.alone(V.mean(0))>-1e-5:s.ties.append(V);return True
        else:
            v=s.cell(V,s.allf)
            if v<-EPSG:s.worst=max(s.worst,v);s.ncell+=1;return True
            for more in(False,True):
                f.more=more;v=s.cell(V,frozenset())
                if v<-EPSG:
                    ban=set(s.allf)-s.used
                    if s.cell(V,frozenset(ban))>=-EPSG:
                        ban=set()
                        for g in sorted(s.allf-s.used,key=str):
                            if s.cell(V,frozenset(ban|{g}))<-EPSG:ban.add(g)
                    s.used|=s.allf-ban;s.worst=max(s.worst,v);s.ncell+=1;s.nmore+=more;f.more=False;return True
            f.more=False
        if depth>9:return False
        if not simplex and len(V)>1:
            C=V-V.mean(0);u,sv,w=np.linalg.svd(C,full_matrices=False);d=int((sv>1e-7).sum())
            if len(V)>d+1:
                Q=C@w[:d].T
                T_=[list(np.argsort(Q[:,0])[q:q+2]) for q in range(len(V)-1)] if d==1 else Delaunay(Q,qhull_options='QJ Pp' if d>1 else '').simplices
                T_=[t for t in T_ if np.linalg.matrix_rank(V[t][1:]-V[t][0],1e-6)==d]
                return all(s.run(V[t],depth+1,True) for t in T_)
        if len(V)==1:return False
        P=[(np.linalg.norm(V[i]-V[j]),i,j) for i in range(len(V)) for j in range(i)];P.sort(reverse=True);_,i,j=P[0]
        for _,a,b in P:
            if Z[a] and Z[b] and s.alone((V[a]+V[b])/2)<-1e-5:i,j=a,b;break
        m=(V[i]+V[j])/2;A=V.copy();A[i]=m;B=V.copy();B[j]=m
        return s.run(A,depth+1,True) and s.run(B,depth+1,True)
def close3(F):
    s=Fam(F);c=Cells(s);V=s.V.copy();ok=c.run(V);s.V=V
    if not ok:return max(c.z.values()),None,s,c
    return c.worst,sorted(c.used,key=str),s,c
def start(name,part,parts):
    out=[]
    for s in open(name).read().split()[part::parts]:
        c=[];p=0
        for i in range(n):
            for j in range(i+1,n):
                q=ord(s[p])-97;p+=1
                for bit,(a,u,v) in enumerate([(0,i,j),(0,j,i),(1,i,j),(1,j,i)]):
                    if q>>bit&1:c.append((('E',a,u,v),1))
        out.append((c,0))
    return out
if __name__=='__main__':
    TL=float(ARG[3]);part,parts=(int(ARG[4]),int(ARG[5])) if len(ARG)>5 else (0,1);rng=np.random.default_rng(5);t0=time.time();todo=start(ARG[2],part,parts);st=collections.Counter();seen=set();op=[];tied=[];h=0;worst=-9
    import pickle,os
    ck='ck3_%d_%d.pkl'%(k,part)
    if os.path.exists(ck):todo,h,st,seen,op,tied,worst,used_=pickle.load(open(ck,'rb'));t0-=used_
    lastsave=time.time()
    while h<len(todo) and time.time()-t0<TL:
        if time.time()-lastsave>60:pickle.dump((todo,h,st,seen,op,tied,worst,time.time()-t0),open(ck+'.new','wb'));os.replace(ck+'.new',ck);lastsave=time.time()
        c,dep=todo[h];h+=1;F=Face(c)
        if not F.generic():st['empty']+=1;continue
        if F.grid:st['grid']+=1;continue
        key=canon(F)
        if key in seen:st['repeated']+=1;continue
        seen.add(key)
        if not F.ok or F.gap<2e-5:st['bad generic']+=1;op.append(('gen',F.gap,c,dep));continue
        v,kids,s,cc=close3(F)
        if kids is None:
            try:r=close(F)[0]
            except TimeoutError:r=None
            if r is not None:st['closed by Theorem 45']+=1;todo+=[(q,dep+1) for q in r];continue
            st['TIE' if v<1e-5 else 'OPEN']+=1;op.append((round(v,6),s.dim,len(s.V),np.round(F.x.reshape(n,3),4).tolist(),dep,c))
        else:
            st['closed']+=1;worst=max(worst,v);st['cells']+=cc.ncell;st['cut']+=cc.ncell>1
            if cc.ties:st['with ties']+=1;tied.append((dep,[np.round(t,6).tolist() for t in cc.ties],c))
            st['no parts' if not kids else 'with parts']+=1;todo+=[(F.c+[f],dep+1) for f in kids]
        if h%20==0:print(h,len(todo),dict(st),'worst',worst,round(time.time()-t0),flush=True)
    print('k',k,'part',part,parts,'done' if h==len(todo) else 'TIME','states',h,len(todo),dict(st),'worst',worst,'time',round(time.time()-t0))
    for o in op:print(o)
    import json;json.dump(tied,open('ties_%d_%d.json'%(k,part),'w'))
