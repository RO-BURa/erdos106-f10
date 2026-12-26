"""Independent check of Lemma 22. Python standard library only.
Claim: nine intervals [x_i, x_i + d_i) in [0, 3], at every point the lengths of the intervals that contain it add up to at most 3,
and intervals 0, 1, 2, 3 are pairwise disjoint, from left to right. Then the total length is at most 17/2.
Intervals 4, ..., 8 are numbered by their left ends. The case tree: first the order of all left ends; then questions (a, e), a before e in this order:
answer 0: a ends before e starts; answer 1: a contains the left end of e, hence also the left ends between them."""
import sys,json,gzip,itertools
from fractions import Fraction as F
def add(t,f,k):
    for a,v in f.items():
        t[a]=t.get(a,0)+k*v
        if t[a]==0:del t[a]
def base():
    R=[]
    for i in range(9):R+=[({('x',i):1,('d',i):1},3),({('x',i):-1},0)]
    for i in(0,1,2):R.append(({('x',i):1,('d',i):1,('x',i+1):-1},0))
    for i in(4,5,6,7):R.append(({('x',i):1,('x',i+1):-1},0))
    for i in range(9):R.append(({('d',j):1 for j in range(9) if j!=i},8))   # Theorem 2 for eight intervals
    R.append(({('d',j):1 for j in(4,5,6,7,8)},6))                           # Theorem 1 for five intervals
    return R
def tree(L):
    """the leaves (lists of questions with answers) form a complete binary tree"""
    if len(L)==1:return not L[0]
    if any(not l for l in L):return False
    q=L[0][0][:2]
    if any(l[0][:2]!=q for l in L):return False
    return all(tree([l[1:] for l in L if l[0][2]==k]) for k in(0,1)) if all(any(l[0][2]==k for l in L) for k in(0,1)) else False
def run(f):
    Z=json.load(gzip.open(f,'rt'));orders=set();n=0
    for order,leaves in Z:
        assert sorted(order)==list(range(9)) and [i for i in order if i<4]==[0,1,2,3] and [i for i in order if i>3]==[4,5,6,7,8]
        orders.add(tuple(order));assert tree([l[0] for l in leaves]);pos={i:p for p,i in enumerate(order)}
        for ch,y in leaves:
            R=base()+[({('x',a):1,('x',b):-1},0) for a,b in zip(order,order[1:])];con={e:{e} for e in order}
            for a,e,k in ch:
                assert pos[a]<pos[e] and k in(0,1) and not(a<4 and e<4)
                if k==0:R.append(({('x',a):1,('d',a):1,('x',e):-1},0))
                else:
                    for g in order[pos[a]:pos[e]+1]:con[g].add(a)
            for e in order:R.append(({('d',a):1 for a in con[e]},3))
            t={};v=F(0)
            for i,k in y.items():
                k=F(k);assert k>=0;h=R[int(i)];add(t,h[0],k);v+=k*h[1]
            assert t=={('d',i):1 for i in range(9)} and v<=F(17,2);n+=1
    assert len(orders)==126                                                 # all ways to mix 4 and 5 left ends
    return n
if __name__=='__main__':print('orders 126, cases',run(sys.argv[1] if len(sys.argv)>1 else 'certificates/chain.json.gz'),'OK: total <= 17/2')
