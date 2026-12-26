"""How up to three chains of four squares can overlap among ten squares, and the largest total (units of 1/3)
that the areas and the chain sums allow. "settled" means at most 9. Floating point; not needed for Theorem 35."""
import itertools,numpy as np
from scipy.optimize import minimize
# m sets of size 4 among 10 squares, given by Venn cells; max total with sum<=3 on each set, sum of squares<=9
def val(cells,m):
    C=[(S,n) for S,n in cells.items() if n]
    n=np.array([c for _,c in C],float);A=np.array([[c if i in S else 0 for S,c in C] for i in range(m)],float)
    best=0
    for r in range(3):
        x0=np.random.default_rng(r).uniform(.2,.9,len(C))
        cons=[{'type':'ineq','fun':lambda x:9-n@(x*x),'jac':lambda x:-2*n*x},{'type':'ineq','fun':lambda x:3-A@x,'jac':lambda x:-A}]
        s=minimize(lambda x:-n@x,x0,jac=lambda x:-n,constraints=cons,bounds=[(0,3)]*len(C),method='SLSQP',options=dict(maxiter=300,ftol=1e-12))
        if s.success:best=max(best,-s.fun)
    return best
def fams(m,size=4,N=10):
    subs=[frozenset(c) for r in range(1,m+1) for c in itertools.combinations(range(m),r)]
    seen=set()
    def rec(i,rem,left,cur):
        if i==len(subs):
            if all(v==0 for v in rem):
                key=min(tuple(sorted((tuple(sorted(p[j] for j in S)),n) for S,n in cur.items() if n)) for p in itertools.permutations(range(m)))
                if key not in seen:
                    seen.add(key);yield dict(list(cur.items())+[(frozenset(),left)])
            return
        S=subs[i]
        for n in range(min(min(rem[j] for j in S),left)+1):
            r=list(rem)
            for j in S:r[j]-=n
            cur[S]=n;yield from rec(i+1,r,left-n,cur)
        cur.pop(S,None)
    yield from rec(0,[size]*m,N,{})
print('five-chain',val({frozenset([0]):5,frozenset():5},1))
for m in(1,2,3):
    print('m',m)
    for c in fams(m):
        v=val(c,m);d={''.join(map(str,sorted(S))) or '-':n for S,n in c.items() if n}
        if d.get('012',0)==4 or any(sum(n for S,n in c.items() if {a,b}<=S)==4 for a,b in itertools.combinations(range(m),2)):continue
        print(' %.4f'%v,'settled' if v<9+1e-5 else '',d)
