"""Second-order test at a packing X (total k^2). Cover by full lines and paths with a jump at aligned sides; then
max( sum(lambda*w*tau) - 1/2 sum s t^2 ) over all first-order motions with sum d >= 0. Negative: no counterexample near X with |d|,|p|<=C|t|."""
import sys,ast,itertools,collections,time,numpy as np,scipy.sparse as sp,clarabel
from scipy.optimize import milp,LinearConstraint,Bounds
T=3e-4
def setup(P,k):
    n=len(P);lo=[[p[a] for p in P] for a in(0,1)];hi=[[p[a]+p[2] for p in P] for a in(0,1)];s=[p[2] for p in P];C=[]  # cover elements: (set, jumps)
    for a in(0,1):
        o=1-a;c=sorted({v for i in range(n) for v in(lo[a][i],hi[a][i])});seen=set()
        for p,q in zip(c,c[1:]):
            if q-p>T:
                m=(p+q)/2;S=frozenset(i for i in range(n) if lo[a][i]<m<hi[a][i])
                if S not in seen and abs(sum(s[i] for i in S)-k)<10*T:seen.add(S);C.append((S,(),a))
        xs=[];[xs.append(v) for v in c if not xs or v-xs[-1]>T]
        for x0 in xs:
            V=[i for i in range(n) if abs(hi[a][i]-x0)<T];U=[i for i in range(n) if abs(lo[a][i]-x0)<T];In=[i for i in range(n) if lo[a][i]<x0-T and hi[a][i]>x0+T]
            for r in range(2,len(V)+len(U)+1):
                for S in itertools.combinations(V+U,r):
                    v=[i for i in S if i in V];u=[i for i in S if i in U]
                    if not v or not u or abs(sum(s[i] for i in S)+sum(s[i] for i in In)-k)>10*T:continue
                    seq=sorted(list(S)+In,key=lambda i:lo[o][i])
                    if any(hi[o][i]>lo[o][j]+T for i,j in zip(seq,seq[1:])):continue
                    J=[];last=None;btw=[]
                    for i in seq:
                        if i in In:btw.append(i);continue
                        if last is not None and (last in v)!=(i in v):
                            vv,uu=(last,i) if last in v else (i,last)
                            J.append((a,vv,uu,last in v,tuple(btw)))      # jump towards larger coordinate if last in v
                        last=i;btw=[]
                    J=[j+(tuple(v),tuple(u)) for j in J];C.append((frozenset(seq),tuple(J),a))
    return n,lo,hi,s,C
def geom(P,k,ori):
    """first-order constraints A z<=0; z=(dx,dy,d,t) per square"""
    n=len(P);s=[p[2] for p in P];ce=[[p[a]+p[2]/2 for p in P] for a in(0,1)];R=[];cor=[]
    def side(i,a,sg,y,row,m):  # position of the side sg of i along a at cross coordinate y, added m times
        row[4*i+a]+=m;row[4*i+2]+=m*sg/2;row[4*i+3]+=m*(-(y-ce[1][i]) if a==0 else (y-ce[0][i]))
    for a in(0,1):
        o=1-a
        for i in range(n):
            for sg in(1,-1):
                if abs(P[i][a]+(P[i][2] if sg>0 else 0)-(k if sg>0 else 0))<T:
                    for y in(P[i][o],P[i][o]+P[i][2]):r=np.zeros(4*n);side(i,a,sg,y,r,sg);R.append(r)
        for i in range(n):
            for j in range(n):
                if i==j or abs(P[i][a]+P[i][2]-P[j][a])>T:continue
                l=max(P[i][o],P[j][o]);h=min(P[i][o]+P[i][2],P[j][o]+P[j][2])
                if h-l>T:
                    for y in(l,h):r=np.zeros(4*n);side(i,a,1,y,r,1);side(j,a,-1,y,r,-1);R.append(r)
                elif h-l>-T:
                    r=np.zeros(4*n);side(i,a,1,(l+h)/2,r,1);side(j,a,-1,(l+h)/2,r,-1);cor.append(((min(i,j),max(i,j)),a,r))
    return R+[r for q,a,r in cor if ori.get(q)==a],sorted({q for q,a,r in cor})
def qp(P,k,ori,obj,eq,ineq):
    """max obj*z - 1/2 sum s t^2 ; eq: list (row,rhs) ; ineq: list row<=rhs"""
    n=len(P);R,_=geom(P,k,ori);N=4*n
    r=np.zeros(N);r[2::4]=-1;A=[e for e,_ in eq]+R+[r]+[e for e,_ in ineq];b=[v for _,v in eq]+[0]*(len(R)+1)+[v for _,v in ineq]
    H=np.zeros(N);H[3::4]=[p[2] for p in P];
    st=clarabel.DefaultSettings();st.verbose=False
    s=clarabel.DefaultSolver(sp.csc_matrix(np.diag(H)),-obj,sp.csc_matrix(np.array(A)),np.array(b,float),[clarabel.ZeroConeT(len(eq)),clarabel.NonnegativeConeT(len(A)-len(eq))],st).solve()
    q=str(s.status)
    if 'PrimalInf' in q:return -9,None
    if 'DualInf' in q:return 99,None
    return -s.obj_val,np.array(s.x)
def gaprow(P,J,sv,su):
    """w = left side of U - right side of V at the centres, + s/2|t|"""
    a,v,u,up,b=J[:5];r=np.zeros(4*len(P));r[4*u+a]+=1;r[4*u+2]-=.5;r[4*v+a]-=1;r[4*v+2]-=.5;r[4*u+3]+=su*P[u][2]/2;r[4*v+3]+=sv*P[v][2]/2;return r
def value(P,k,ori,lam):
    """lam: list (weight, jumps). returns the worst value over the scenarios (only one jump term), or None"""
    Js=[(l,J) for l,js in lam for J in js]
    if not Js:return -1,None
    if len({J for l,J in Js})>1:return None,None
    l=sum(l for l,J in Js);J=Js[0][1];a,v0,u0,up,b,VV,UU=J;n=len(P);best=(-9,None)
    good=1 if (up if a==1 else not up) else -1
    # moving along the axis a towards larger coordinate while going up (a=0): favourable counterclockwise; exchanged axes: the other way
    good=(1 if up else -1)*(1 if a==0 else -1);cand=b if b else (v0,u0)
    for m,v,u in itertools.product(cand,VV,UU):       # the gap of every pair on the path
        J=(a,v,u,up,b)
        for sv in(1,-1):
            for su in(1,-1):
                e=np.zeros(4*n);e[4*m+3]=1;ine=[];f=np.zeros(4*n);f[4*v+3]=-sv;ine.append((f,0));f=np.zeros(4*n);f[4*u+3]=-su;ine.append((f,0));w=gaprow(P,J,sv,su);ine.append((-w,0))
                if b:
                    for q in b:
                        if q!=m:f=np.zeros(4*n);f[4*q+3]=good;ine.append((f,-1))
                x=qp(P,k,ori,l*w,[(e,-good)],ine)
                if x[0]>best[0]:best=x
    return best
def covers(P,k,n,C,ori,forb,maxn=12):
    ok=[c for c in C if all(ori.get((min(J[1],J[2]),max(J[1],J[2])),None if not J[4] and True else 1)==1-J[0] or not touch(P,J[1],J[2]) for J in c[1])]
    m=len(ok);out=[];cuts=[]
    if not m:return out
    A=np.array([[float(i in c[0]) for c in ok] for i in range(n)]);js=sorted({J for c in ok for J in c[1]},key=str);q=len(js)
    for it in range(maxn):
        L=[np.r_[A[i],np.zeros(q)] for i in range(n)];lb=[1]*n;ub=[1]*n
        for y,J in enumerate(js):
            for x,c in enumerate(ok):
                if J in c[1]:r=np.zeros(m+q);r[x]=1;r[m+y]=-1;L.append(r);lb.append(-9);ub.append(0)
        for cs in cuts:
            r=np.zeros(m+q);r[[m+y for y in cs]]=1;L.append(r);lb.append(-9);ub.append(len(cs)-1)
        z=milp(np.r_[np.zeros(m)+1e-3*np.array([len(c[1]) for c in ok]),np.ones(q)],constraints=LinearConstraint(np.array(L),lb,ub),bounds=Bounds(0,1),integrality=np.r_[np.zeros(m),np.ones(q)])
        if z.x is None:break
        cs=[y for y in range(q) if z.x[m+y]>.5];out.append([(z.x[x],ok[x][1]) for x in range(m) if z.x[x]>1e-7])
        if not cs:break
        cuts.append(cs)
    return out
def touch(P,i,j):
    g=[max(P[i][a],P[j][a])-min(P[i][a]+P[i][2],P[j][a]+P[j][2]) for a in(0,1)];return abs(g[0])<T and abs(g[1])<T
def test(P,k,ori=None,depth=0):
    """worst value over the corner orientations; for each the best cover"""
    ori=ori or {};n,lo,hi,s,C=setup(P,k);_,cor=geom(P,k,ori);best=(98,None,None);multi=0
    for lam in covers(P,k,n,C,ori,None):
        v,x=value(P,k,ori,lam)
        if v is None:multi+=1;continue
        if v<best[0]:best=(v,lam,x)
        if v<-1e-3:return v,'ok',None
    free=[q for q in cor if q not in ori]
    if not free or depth>=7:return best[0],('multi %d'%multi if best[1] is None else best[1]),ori
    # branch on a corner
    r=[]
    for a in(0,1):
        q=test(P,k,{**ori,free[0]:a},depth+1);r.append(q)
        if q[0]>-1e-3:return q
    return max(r,key=lambda q:q[0])
if __name__=='__main__':
    k=3;L=[(0,ast.literal_eval(l)) for l in open('open_points_k3.txt')];R=collections.Counter();vs=[];Z=collections.Counter();other=[]
    for l in L:
        P=l[1];v,why,ori=test(P,k)
        if v<-1e-3:R['closed']+=1;vs.append(v);continue
        if v>97:R[str(why)]+=1;other.append((v,why,P));continue
        # maximiser
        x=value(P,k,ori,why)[1];t=np.round(x[3::4],3);J=[j for _,js in why for j in js]
        R['zero' if v<1e-5 else 'positive']+=1;Z[str([(j[0],len(j[4])) for j in J]),tuple(sorted(np.abs(t[np.abs(t)>1e-3]).tolist()))]+=1
        if v>=1e-5:other.append((round(v,4),why,ori,t.tolist(),P))
    print(len(L),dict(R),'largest closed',max(vs));print(Z.most_common(12))
    for b in other[:7]:print(b)
