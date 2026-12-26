# nine intervals in [0,3], load (sum of lengths at each point) <= 3, intervals 0..3 disjoint in this order. Largest total?
import numpy as np,itertools,sys
from scipy.optimize import milp,LinearConstraint,Bounds
from scipy.sparse import csr_matrix
n=9
def run(tl,lo_len=.5,cuts=True):
    rows=[];b=[];nv=[18];D=lambda i:i;X=lambda i:9+i;le=lambda d,h:(rows.append(d),b.append(h))
    def new():
        nv[0]+=1;return nv[0]-1
    Z={}
    for i in range(n):le({X(i):1,D(i):1},3)
    for i in range(3):le({X(i):1,D(i):1,X(i+1):-1},0)
    for j in range(4,8):le({X(j):1,X(j+1):-1},0)                  # others sorted by left end
    cont=[];W={}
    for i,j in itertools.combinations(range(n),2):
        if j<4:continue
        # one of: i ends before j starts, j ends before i starts, left end of i in j, left end of j in i
        st=[new() for _ in range(4)];le({q:-1 for q in st},-1);le({q:1 for q in st},1)
        le({X(i):1,D(i):1,X(j):-1,st[0]:3},3);le({X(j):1,D(j):1,X(i):-1,st[1]:3},3)
        if i>=4:le({st[1]:1},0);le({st[2]:1},0)               # sorted by left ends, ties included
        else:
            w=new();W[i,j]=w;le({st[0]:1,st[3]:1,w:-1},0);le({st[1]:1,st[2]:1,w:1},1)
            if j>4:le({W[i,j-1]:1,w:-1},0)
            if i>0:le({w:1,W[i-1,j]:-1},0)
        for p,q,o in((i,j,st[2]),(j,i,st[3])):                  # x_q <= x_p < x_q+d_q
            z=new();cont.append(z);Z[p,q]=z;le({X(q):1,X(p):-1,o:3},3);le({D(q):1,z:-1,o:3},3)
    for i in range(n):le({D(i):1,**{Z[i,j]:1 for j in range(n) if (i,j) in Z}},3)
    if cuts:
        G={5:6,6:7,7:7.5,8:8}
        for m in G:
            for S in itertools.combinations(range(n),m):le({D(i):1 for i in S},G[m])
    N=nv[0];ri=[];ci=[];v=[]
    for a,d in enumerate(rows):
        for q,x in d.items():ri.append(a);ci.append(q);v.append(x)
    c=np.zeros(N);c[:9]=-1;lb=np.zeros(N);ub=np.ones(N);ub[:18]=3;integ=np.ones(N);integ[:18]=0;lb[:9]=lo_len
    for z in cont:ub[z]=3;integ[z]=0
    r=milp(c,constraints=LinearConstraint(csr_matrix((v,(ri,ci)),shape=(len(rows),N)),-np.inf,b),bounds=Bounds(lb,ub),integrality=integ,options=dict(time_limit=tl,disp=False,mip_rel_gap=1e-6))
    print('max',-r.fun,'bound',-r.mip_dual_bound,r.message);x=r.x
    P=[x[9+i]+1e-7 for i in range(n)];print('true load',max(sum(x[j] for j in range(n) if x[9+j]<=t<x[9+j]+x[j]-1e-6) for t in P))
    print('len',r.x[:9].round(4),'\npos',r.x[9:18].round(4))
run(float(sys.argv[1]))
