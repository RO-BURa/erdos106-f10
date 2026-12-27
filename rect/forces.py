"""Theorem 59: contact forces in given packings. Looks for f >= 0 with force balance and size equation for every square, and one torque
equation for every group of touching squares with the same tilt. usage: python3 forces.py W H file ...   Needs numpy and scipy."""
import numpy as np,sys
from scipy.optimize import linprog
P2=np.pi/2
hw=lambda t,n:(lambda f:(abs(np.cos(f))+abs(np.sin(f)))/2)(np.arctan2(n[1],n[0])-t)
turn=lambda n,d:np.array([n[0]*np.cos(d)-n[1]*np.sin(d),n[0]*np.sin(d)+n[1]*np.cos(d)])
def contacts(Q,W,H,eps):
    out=[]                                              # (i, j or None, normal from i to j, owner of the normal or None for an axis or a wall)
    for i,(x,y,K,t) in enumerate(Q):
        h=K*hw(t,(1.,0.))
        for e,g in(((1.,0.),W-x-h),((-1.,0.),x-h),((0.,1.),H-y-h),((0.,-1.),y-h)):
            if g<eps:out.append((i,None,np.array(e),None))
        for j in range(i):
            a,b,d,r=Q[j];z=np.array([a-x,b-y]);best=(-9,)
            for own,ang in((i,t),(j,r)):
                for q in range(4):
                    n=np.array([np.cos(ang+q*P2),np.sin(ang+q*P2)]);g=n@z-K*hw(t,n)-d*hw(r,n)
                    if g>best[0]+1e-9:best=(g,n,own)
            if best[0]<eps:out.append((i,j,best[1],best[2]))
    return out
def solve(Q,W,H,eps=1e-6,tilt=1e-3,same=3e-3):
    Q=[tuple(q) for q in Q];n=len(Q);T=[]               # tilts reduced to (-45,45], equal ones made equal
    for i,(x,y,K,t) in enumerate(Q):
        t=(t+np.pi/4-1e-9)%P2-np.pi/4+1e-9;t=0. if abs(t)<tilt else t
        for v in T:
            if abs(v-t)<same or abs(abs(v-t)-P2)<same:t=v;break
        T.append(t)
    Q=[(q[0],q[1],q[2],t) for q,t in zip(Q,T)];C=contacts(Q,W,H,eps);grp=list(range(n))
    def find(i):
        while grp[i]!=i:i=grp[i]
        return i
    for i,j,nn,own in C:
        if j is not None and T[i]!=0 and T[i]==T[j]:grp[find(i)]=find(j)
    G=sorted({find(i) for i in range(n) if T[i]!=0});rows=3*n+len(G);A=np.zeros((rows,len(C)));b=np.zeros(rows);b[2:3*n:3]=1
    for k,(i,j,nn,own) in enumerate(C):
        for s,sg in((i,1),(j,-1)):
            if s is not None:A[3*s:3*s+2,k]+=sg*nn;A[3*s+2,k]+=hw(Q[s][3],nn)
        def g(d,r):                                     # the constraint after a turn of group r by d
            dt=[d if T[s]!=0 and find(s)==r else 0. for s in range(n)];m=turn(nn,dt[own]) if own is not None else nn
            v=Q[i][2]*hw(T[i]+dt[i],m)
            if j is not None:v+=Q[j][2]*hw(T[j]+dt[j],m)-m@(np.array(Q[j][:2])-np.array(Q[i][:2]))
            return v
        for a,r in enumerate(G):A[3*n+a,k]=(g(1e-6,r)-g(-1e-6,r))/2e-6
    m=len(C);r=linprog(np.r_[np.zeros(m),np.ones(2*rows)],A_eq=np.c_[A,np.eye(rows),-np.eye(rows)],b_eq=b,bounds=[(0,None)]*(m+2*rows));f=r.x[:m]
    Fx=sum(v for v,c in zip(f,C) if c[1] is None and c[2][0]>.5);Fy=sum(v for v,c in zip(f,C) if c[1] is None and c[2][1]>.5)
    return C,f,r.fun,Fx,Fy
if __name__=="__main__":
    W,H=map(float,sys.argv[1:3])
    for fl in sys.argv[3:]:
        for l in open(fl):
            if l[0]!='L':continue
            Q=[q for q in (tuple(map(float,p.split(','))) for p in l.split('|')[1].split()) if q[2]>1e-3];C,f,err,Fx,Fy=solve(Q,W,H,1e-4)
            print('total %.5f  misfit of the balance %.4f  W Fx + H Fy = %.5f  tilted (side, degrees):'%(sum(q[2] for q in Q),err,W*Fx+H*Fy),[(round(float(q[2]),3),round(float(np.degrees(q[3])),1)) for q in Q if abs(q[3])>1e-3])
