"""lattice of spacing g<1: total > 9g gives >=10 hits in both directions. value of the LP for patterns with that spacing; ok if value <= 9g"""
from lp import *
def lpg(S,t,g):
    # scale: container side 3/g, spacing 1; returns total in original units
    global K
    u,v=cont(t);S=sorted(S);n=len(S);N=3*n+2;A=[];b=[];W=3/g
    def add(c,r):
        z=np.zeros(N)
        for k,q in c:z[k]+=q
        A.append(z);b.append(r)
    pos={p:i for i,p in enumerate(S)};a,bb=3*n,3*n+1
    for (p,q),i in pos.items():
        X,Y,D=3*i,3*i+1,3*i+2
        add([(X,1),(a,-1)],p);add([(a,1),(X,-1),(D,-1)],-p);add([(Y,1),(bb,-1)],q);add([(bb,1),(Y,-1),(D,-1)],-q)
        for w in(u,v):
            lo=min(0,w[0])+min(0,w[1]);hi=max(0,w[0])+max(0,w[1])
            add([(X,-w[0]),(Y,-w[1]),(D,-lo)],0);add([(X,w[0]),(Y,w[1]),(D,hi)],W)
        if (p+1,q) in pos:add([(X,1),(D,1),(3*pos[p+1,q],-1)],0)
        if (p,q+1) in pos:add([(Y,1),(D,1),(3*pos[p,q+1]+1,-1)],0)
    c=np.zeros(N);c[2:3*n:3]=-1
    r=linprog(c,A_ub=np.array(A),b_ub=b,bounds=[(None,None),(None,None),(0,2)]*n+[(None,None)]*2)
    return -r.fun*g if r.status==0 else 0
def pats(t,g,m=80):
    u,v=cont(t);W=3/g;P=set();r=np.arange(-4,8);G=np.array([(p,q) for p in r for q in r]);mx=0
    for a in (np.arange(m)+.5)/m:
        for b in (np.arange(m)+.5)/m:
            Q=G+[a,b];ok=(Q@u>=0)&(Q@u<=W)&(Q@v>=0)&(Q@v<=W);k=ok.sum();mx=max(mx,k)
            if k>=10:P.add(tuple(map(tuple,G[ok])))
    out=set()
    for p in P:
        for s in itertools.combinations(p,10):
            x0=min(x for x,_ in s);y0=min(y for _,y in s);out.add(tuple(sorted((int(x-x0),int(y-y0)) for x,y in s)))
    return out,mx
if __name__=="__main__":
    for t in(.02,.05,.1,.2):
        for e in(.0,.05,.1,.15,.2,.3):
            g=1-e*t;P,mx=pats(t,g);v=max(lpg(s,t,g) for s in P);print(t,'eps/t',e,'points',mx,'patterns',len(P),'LP %.4f'%v,'9g %.4f'%(9*g),'OK' if v<=9*g else 'no',flush=True)
