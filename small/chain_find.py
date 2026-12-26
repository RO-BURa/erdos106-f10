"""Finds the certificates for Lemma 22: nine intervals in [0,3] with load <= 3, four of them pairwise disjoint, have total <= 17/2.
For each order of the left ends, a pair (a, e) with a before e is split only when needed: a has ended when e starts, or a still contains the left end of e."""
import numpy as np,json,gzip,itertools,time
from chain_base import BASE,exact,bound,x,d,F
def rows(order,ch):
    """order: the nine intervals by left ends; ch: list of (a,e,k), k=0 ended, k=1 contains"""
    R=list(BASE);pos={i:p for p,i in enumerate(order)}
    for a,b in zip(order,order[1:]):R.append(({x(a):1,x(b):-1},0))
    con={e:{e} for e in order}
    for a,e,k in ch:
        if k==0:R.append(({x(a):1,d(a):1,x(e):-1},0))
        else:
            for f in order[pos[a]:pos[e]+1]:con[f].add(a)
    for e in order:R.append(({d(a):1 for a in sorted(con[e])},3))
    return R,con
from scipy.optimize import linprog
from chain_base import mat,c
def sol(R):
    A,b=mat(R);z=linprog(c,A_ub=A,b_ub=b,bounds=(None,None),method='highs-ds')
    return (None,None,None) if z.status==2 else (-z.fun,-z.ineqlin.marginals,z.x)
OUT=[];tot=0
def go(order,ch,leaves):
    R,con=rows(order,ch);v,y,X=sol(R)
    if v is None:raise Exception('infeasible')
    if v<=8.5+1e-9:
        e=exact(R,y);assert e is not None;leaves.append([ch,e]);return
    pos={i:p for p,i in enumerate(order)};done={(a,e) for a,e,k in ch};best=None
    for e in order:
        A=[a for a in order[:pos[e]] if X[9+a]+X[a]>X[9+e]+1e-9 and a not in con[e] and (a,e) not in done and not(a<4 and e<4)]
        load=sum(X[a] for a in con[e])+sum(X[a] for a in A)
        if load>3+1e-9 and A:
            for a in A:
                w=[]
                for k in(0,1):
                    vv=sol(rows(order,ch+[(a,e,k)])[0])[0];w.append(-9 if vv is None else max(vv-8.5,0))
                s=(sum(q>1e-9 for q in w),sum(w))
                if best is None or s<best[0]:best=(s,a,e)
    assert best,('open',order,ch,v)
    for k in(0,1):go(order,ch+[(best[1],best[2],k)],leaves)
if __name__=='__main__':
    t0=time.time()
    for S in itertools.combinations(range(9),4):
        q=iter(range(4));o=iter(range(4,9));order=[next(q) if i in S else next(o) for i in range(9)];L=[];go(order,[],L);OUT.append([order,L]);tot+=len(L)
        if len(OUT)%20==0:print(len(OUT),tot,'%.0fs'%(time.time()-t0),flush=True)
    print('orders',len(OUT),'leaves',tot,'%.0fs'%(time.time()-t0));gzip.open('chain.json.gz','wt').write(json.dumps(OUT,separators=(',',':')))
