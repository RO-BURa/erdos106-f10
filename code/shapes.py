import itertools,numpy as np,sys,time
from collections import Counter
# ten squares <-> ten distinct cells (hx,hy) of 4x4. squares with equal hx form a path in y (sum<=3), equal hy a path in x.
# upright limit u=1. maximise total with line sums<=3, area<=9: dual  T<= min_mu  over lam: max sum x = by projected method
def pats():
    seen=set()
    for S in itertools.combinations(range(16),10):
        M=np.zeros(16,int);M[list(S)]=1;M=M.reshape(4,4)
        r,c=M.sum(1),M.sum(0)
        # heights are used without gaps: a used height a>1 needs a-1
        if any(r[i]>0 and r[i-1]==0 for i in range(1,4)) or any(c[i]>0 and c[i-1]==0 for i in range(1,4)):continue
        k=min(M.tobytes(),M.T.tobytes())
        if k in seen:continue
        seen.add(k);yield M
from scipy.optimize import minimize
def maxT(A,n=10):
    # max sum x : A x<=3, |x|^2<=9, x>=0. dual: min over y>=0 of 3*sum(y)+3*|(1-A^T y)^+|
    A=np.array(A,float)
    f=lambda y:(3*y.sum()+3*np.sqrt((np.maximum(0,1-A.T@y)**2).sum()+1e-18))
    def g(y):
        v=np.maximum(0,1-A.T@y);return 3-3*A@v/np.sqrt((v*v).sum()+1e-18)
    r=minimize(f,np.full(len(A),.3),jac=g,bounds=[(0,2)]*len(A),method='L-BFGS-B',options=dict(maxiter=500,ftol=1e-13));return r.fun
if __name__=='__main__':
    t=time.time();C=Counter();out=[]
    for M in pats():
        cells=[(i,j) for i in range(4) for j in range(4) if M[i,j]]
        L=[[1 if c[a]==i else 0 for c in cells] for a in(0,1) for i in range(4)]
        L=[l for l in L if sum(l)>1];base=maxT(L)
        # every square of height h has a path of h squares of heights 1..h ending in it: some transversal must work
        best=base
        if base>9+1e-6:
            best=0
            X4=[k for k,c in enumerate(cells) if c[0]==3];Y4=[k for k,c in enumerate(cells) if c[1]==3]
            def paths(a,top):
                lev=[[k for k,c in enumerate(cells) if c[a]==h] for h in range(3)]
                return [set(p)|{top} for p in itertools.product(*lev)]
            ox=paths(0,X4[0]) if X4 else [None];oy=paths(1,Y4[0]) if Y4 else [None]
            for p in ox:
                for q in oy:
                    E=[[1 if k in s else 0 for k in range(10)] for s in(p,q) if s];best=max(best,maxT(L+E))
                    if best>9.6:break
        C[('<9' if best<9-1e-4 else '=9' if best<9+1e-4 else '>9')]+=1;out.append((best,M))
    print(C,'%.0fs'%(time.time()-t));out.sort(key=lambda z:-z[0])
    print(Counter(round(b,2) for b,_ in out))
    for b,M in out[:3]+out[-3:]:print(round(b,4));print(M)
