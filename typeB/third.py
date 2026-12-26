"""The 18 ties: one tilted square U, side contact exactly at its centre. smallest first-order offset e of the centre from the neighbour's edge."""
from second import *
from scipy.optimize import linprog
k=3
def third(P,ori,why):
    n=len(P);x=value(P,k,ori,why)[1];J=[j for _,js in why for j in js][0];t=np.round(x[3::4]);m=int(np.argmax(abs(t)))
    out=[]
    # all corner orientations consistent with ori
    _,cor=geom(P,k,ori);free=[q for q in cor if q not in ori]
    for bits in itertools.product((0,1),repeat=len(free)):
        o2={**ori,**dict(zip(free,bits))};R,_=geom(P,k,o2);r=np.zeros(4*n);r[2::4]=-1;R=R+[r]
        sv=t[J[1]] or 1;su=t[J[2]] or 1;w=gaprow(P,J,sv,su);E=[]
        for i in range(n):e=np.zeros(4*n);e[4*i+3]=1;E.append(e)
        z=linprog(-w,A_ub=np.array(R),b_ub=np.zeros(len(R)),A_eq=np.array(E),b_eq=t,bounds=(None,None))
        if z.status==2:out.append((o2,'infeasible'));continue
        W=-z.fun;half=P[m][2]/2
        if W<half-1e-3:out.append((o2,'w smaller',round(W/half,3)));continue
        best=None
        for a in(0,1):
            o=1-a
            for j in range(n):
                if j==m:continue
                for sg in(1,-1):
                    if abs((P[m][a]+P[m][2]-P[j][a]) if sg>0 else (P[j][a]+P[j][2]-P[m][a]))>T:continue
                    if min(P[m][o]+P[m][2],P[j][o]+P[j][2])-max(P[m][o],P[j][o])<T:continue
                    for eg in(0,1):
                        y=P[j][o]+eg*P[j][2]
                        if abs(y-P[m][o]-half)>T:continue
                        # offset (edge of j)-(centre of U) along o; the contact is on the side of the edge where j is
                        f=np.zeros(4*n);f[4*j+o]=1;f[4*j+2]=.5 if eg else -.5;f[4*m+o]-=1
                        c=(-sg if a==0 else sg)*t[m]*f        # >0: the side of U is further out at the contact: tighter
                        q=linprog(c,A_ub=np.array(R+[-w]),b_ub=np.r_[np.zeros(len(R)),-W+1e-9],A_eq=np.array(E),b_eq=t,bounds=(None,None))
                        v=q.fun if q.status==0 else -99
                        best=v if best is None else max(best,v)
        out.append((o2,'tie',None if best is None else round(best/half,4)))
    return m,out
if __name__=='__main__':
    src=[(0,ast.literal_eval(l)) for l in open('open_points_k3.txt')];R=collections.Counter()
    for l in src:
        P=l[1];v,why,ori=test(P,k)
        if v<-1e-3:continue
        m,out=third(P,ori,why);print('s',P[m][2],[q[1:] for q in out])
