"""e-scale problem at the grid, tiny square P of side 1 (unit e) with tilt 0: unknowns dx,dy,d,t of the nine squares, px,py.
leaves: axes for the diagonal pairs at the inner crossings and for P against the squares at its crossing."""
import numpy as np,itertools,collections,sys
from scipy.optimize import linprog
import os
k=int(os.environ.get('K','3'));ID=lambda i,j:k*i+j            # column i, row j
NV=4*k*k+2;PX=4*k*k                           # dx,dy,d,t ; px,py
def side(i,j,a,sg,o,row,m):        # side sg along axis a at the end o=+-1/2 (cross coordinate relative to the centre)
    q=4*ID(i,j);row[q+a]+=m;row[q+2]+=m*sg/2;row[q+3]+=m*(-o if a==0 else o)
def base():
    R=[]
    for i in range(k):
        for j in range(k):
            for a in(0,1):
                p=(i,j)[a]
                for o in(-.5,.5):
                    if p==0:r=np.zeros(NV);side(i,j,a,-1,o,r,-1);R.append((r,0,('wall',a,i,j,-1,o)))
                    if p==k-1:r=np.zeros(NV);side(i,j,a,1,o,r,1);R.append((r,0,('wall',a,i,j,1,o)))
                    else:r=np.zeros(NV);side(i,j,a,1,o,r,1);side(*((i+1,j) if a==0 else (i,j+1)),a,-1,o,r,-1);R.append((r,0,('nb',a,i,j,o)))
    return R
def diag(c,r):   # crossing between columns c-1,c and rows r-1,r : two pairs, two axes
    out=[]
    # SW-NE
    x=np.zeros(NV);side(c-1,r-1,0,1,.5,x,1);side(c,r,0,-1,-.5,x,-1);y=np.zeros(NV);side(c-1,r-1,1,1,.5,y,1);side(c,r,1,-1,-.5,y,-1);out.append((((c-1,r-1),(c,r)),(x,y)))
    # NW-SE : NW left of SE, or SE below NW
    x=np.zeros(NV);side(c-1,r,0,1,-.5,x,1);side(c,r-1,0,-1,.5,x,-1);y=np.zeros(NV);side(c,r-1,1,1,-.5,y,1);side(c-1,r,1,-1,.5,y,-1);out.append((((c-1,r),(c,r-1)),(x,y)))
    return out
def tiny(c,r):   # P against the squares at crossing (c,r)
    out=[]
    for i,sx in((c-1,-1),(c,1)):
        for j,sy in((r-1,-1),(r,1)):
            if not(0<=i<k and 0<=j<k):continue
            # P on the right of a left square (sx=-1): right side of square at end sy.. corner nearest to the crossing
            ox=-sx*.5;oy=-sy*.5        # corner of the square at the crossing: x end = -sx/2.., relative to its centre
            x=np.zeros(NV);y=np.zeros(NV)
            side(i,j,0,int(-sx),oy,x,-sx);x[PX]+=sx;side(i,j,1,int(-sy),ox,y,-sy);y[PX+1]+=sy
            out.append(((i,j),((x,-.5),(y,-.5))))
    return out
def walls(c,r):
    R=[]
    for a,p in((0,c),(1,r)):
        for v,sg in((0,-1),(k,1)):
            if p==v:q=np.zeros(NV);q[PX+a]=sg;R.append((q,-.5,('Pwall',a,sg)))
    return R
def solve(R,obj=None,extra=()):
    c=np.zeros(NV);c[2:PX:4]=-1
    if obj is not None:c=-obj
    A=np.array([r[0] for r in R]);b=np.array([r[1] for r in R],float)
    return linprog(c,A_ub=A,b_ub=b,bounds=(None,None),method='highs')
def leaves(c,r,cut=-1e-7):
    B=base()+walls(c,r);ch=[('P',q,a) for q,a in tiny(c,r)]+[('D',q,((a[0],0),(a[1],0))) for cc in(1,2) for rr in(1,2) for q,a in diag(cc,rr)];out=[];cnt=collections.Counter()
    def rec(R,rest,name):
        z=solve(R)
        if z.status==3:v=9
        elif z.status==2:cnt['infeasible']+=1;return
        else:
            v=1-z.fun
            if v<cut:cnt['negative']+=1;return
        if not rest:out.append((name,R,v));cnt['zero' if v<1e-7 else 'positive']+=1;return
        # branch on a violated choice if possible
        x=z.x if z.status==0 else None;t=0
        if x is not None:
            viol=[min(row@x-b for row,b in rr[2]) for rr in rest];t=int(np.argmax(viol))
        kind,q,opts=rest[t]
        for a in(0,1):rec(R+[(opts[a][0],opts[a][1],(kind,q,a))],rest[:t]+rest[t+1:],name+[(kind,q,a)])
    rec(B,ch,[]);return out,cnt
if __name__=='__main__':
    for c,r in((0,0),(1,0),(1,1)):
        o,cnt=leaves(c,r);print((c,r),dict(cnt),len(o),collections.Counter(tuple(sorted((q,a) for kind,q,a in n if kind=='P')) for n,_,_ in o).most_common(20))
