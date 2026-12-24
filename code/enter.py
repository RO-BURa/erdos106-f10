# Theorem 9: (a) all entering squares in one corner, (b) one each in two opposite corners  ==> a stand-in exists.
import numpy as np,pickle
from collections import Counter
def standin(rects,L,p):
    """rects = parts of upright squares inside the box [0,L]^2; is there an interval of length p with room >= p on every line, in x or y?"""
    for ax in(0,1):
        iv=[(r[2*ax],r[2*ax+1],r[3-2*ax]-r[2-2*ax]) for r in rects];b=sorted({0,L}|{v for r in iv for v in r[:2]});best=cur=0
        for a,z in zip(b,b[1:]):
            m=(a+z)/2;room=L-sum(h for lo,hi,h in iv if lo<m<hi);cur=cur+z-a if room>=p-1e-12 else 0;best=max(best,cur)
        if best>=p-1e-9:return True
    return False
if __name__=='__main__':
    g=np.random.default_rng(3);C=Counter()
    def corner(which,t,L,n):
        """n disjoint rectangles in one corner triangle; far vertex below the edge of P"""
        c,s=np.cos(t),np.sin(t);A,B=(s,c) if which in(0,3) else (c,s);out=[]
        for _ in range(60):
            if len(out)>=n:break
            r=A*g.uniform(0,1)**g.choice([.3,1]);q=B*(1-r/A)*(1 if g.random()<.7 else g.uniform(0,1));lo=0 if g.random()<.6 else g.uniform(0,r);bo=0 if g.random()<.6 else g.uniform(0,q)
            if all(r<=o[0] or lo>=o[1] or q<=o[2] or bo>=o[3] for o in out):out.append((lo,r,bo,q))
        fx=which in(1,3);fy=which in(2,3)
        return [((L-r,L-lo) if fx else (lo,r))+((L-q,L-bo) if fy else (bo,q)) for lo,r,bo,q in out]
    for _ in range(300000):
        t=g.uniform(.002,np.pi/2-.002);L=np.cos(t)+np.sin(t);w=int(g.integers(4))
        C['one corner',standin(corner(w,t,L,int(g.integers(1,5))),L,1.)]+=1
        C['two opposite',standin(corner(w,t,L,1)+corner(3-w,t,L,1),L,1.)]+=1
        a=w;b=(w+1)%4 if w in(0,2) else w-1
        C['two adjacent',standin(corner(a,t,L,1)+corner(w^1,t,L,1),L,1.)]+=1
        C['three corners',standin(sum((corner(q,t,L,1) for q in range(4) if q!=w),[]),L,1.)]+=1
    for k in sorted(C):print(k,C[k])
    # how many of the collected near-extremal packings fall under it
    R=pickle.load(open('shape10.pkl','rb'));print('collected blocked packings',len(R))
