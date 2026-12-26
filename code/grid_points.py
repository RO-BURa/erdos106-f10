"""Checks for Theorem 36 (grid points). Units of 1/k.
1. Random disjoint upright squares: the numbers of hits satisfy Mx + My <= n + (number of grid points covered).
2. The packing of 17 squares with one tilted square (../small/seventeen.py): offsets with 17 hits in both
   directions exist, and then a grid point lies in the copy Q of the tilted square and in an upright square."""
import random,sys,os
from math import floor
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','small'))
def hits(lo,d,a,k):return sum(lo<a+i<lo+d for i in range(k))
def random_packing(n,k):
    S=[]
    for _ in range(4000):
        if len(S)==n:break
        d=random.choice([random.uniform(.05,.6),random.uniform(.5,1.7)]);x=random.uniform(0,k-d);y=random.uniform(0,k-d)
        if all(x+d<=X or X+D<=x or y+d<=Y or Y+D<=y for X,Y,D in S):S.append((x,y,d))
    return S
def main():
    random.seed(1);worst=9
    for _ in range(3000):
        S=random_packing(10,3)
        for _ in range(20):
            a,b=random.random(),random.random()
            m=[(hits(x,d,a,3),hits(y,d,b,3)) for x,y,d in S]
            inc=sum(p*q for p,q in m);assert inc<=9
            worst=min(worst,len(S)+inc-sum(p+q for p,q in m))
    assert worst>=0;print('upright squares: n + covered points - Mx - My is at least',worst)
    from seventeen import SQ,p,cx,cy
    k=4;K=float(p)*k;S=[(float(x)*k,float(y)*k,float(d)*k) for x,y,d in SQ];Q=(float(cx)*k-K/2,float(cy)*k-K/2,K)
    def offsets(j):
        E=sorted({(z%1) for s in S+[Q] for z in(s[j],s[j]+s[2])}|{0.,1.});o=[]
        for l,r in zip(E,E[1:]):
            if r-l>1e-9:
                M=sum(hits(s[j],s[2],(l+r)/2,k) for s in S+[Q])
                if M>=17:o.append(((l+r)/2,r-l,M))
        return o
    A,B=offsets(0),offsets(1);print('17 squares: offsets with >= 17 hits, total length',sum(o[1] for o in A),sum(o[1] for o in B),'hits',{o[2] for o in A+B})
    for a,_,_ in A:
        for b,_,_ in B:
            m=[(hits(s[0],s[2],a,k),hits(s[1],s[2],b,k)) for s in S]
            q=(hits(Q[0],K,a,k),hits(Q[1],K,b,k))
            assert q==(1,1) and sum(i*j for i,j in m)==16
            assert all((i-1)*(j-1)==0 for i,j in m)
    print('types of the upright squares:',sorted((t,m.count(t)) for t in set(m)))
main()
