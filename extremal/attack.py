import sys,random,time,numpy as np,collections
from tight import graph,lp
from lines import stab
from scipy.optimize import linprog
def local(P,th,k,it=12,mode=1):
    """fixed tilts th; start from upright packing P; alternate: choose for every pair the separating side with the largest gap, solve the LP"""
    n=len(P);u=np.abs(np.cos(th))+np.abs(np.sin(th));c=np.array([(x+s/2,y+s/2,s) for s,x,y in P]);best=-9
    N=[[(np.cos(t+q*np.pi/2),np.sin(t+q*np.pi/2)) for q in range(4)] for t in th]
    tr=.35
    for r in range(it):
        A=[];b=[]
        for i in range(n):
            for ax in(0,1):
                v=np.zeros(3*n);v[3*i+ax]=1;v[3*i+2]=u[i]/2;A.append(v);b.append(k);w=v.copy();w[3*i+ax]=-1;A.append(w);b.append(0)
            for j in range(i):
                d=abs(np.cos(th[i]-th[j]))+abs(np.sin(th[i]-th[j]));bg=None
                for a,o in((i,j),(j,i)):
                    for nx,ny in N[a]:
                        g=nx*(c[o,0]-c[a,0])+ny*(c[o,1]-c[a,1])-c[a,2]/2-c[o,2]*d/2
                        if bg is None or g>bg[0]:bg=(g,a,o,nx,ny)
                _,a,o,nx,ny=bg;v=np.zeros(3*n);v[3*a]=nx;v[3*a+1]=ny;v[3*o]=-nx;v[3*o+1]=-ny;v[3*a+2]=.5;v[3*o+2]=d/2;A.append(v);b.append(0)
        bd=[]
        for i in range(n):
            for q in range(3):bd.append((max(0,c[i,q]-tr),c[i,q]+tr))
        z=linprog(-np.tile([0,0,1.],n),A_ub=np.array(A),b_ub=b,bounds=bd,method='highs')
        if z.status!=0:return best
        c=z.x.reshape(n,3)
        if -z.fun<=best+1e-9:break
        best=-z.fun
    return best
if __name__=='__main__':
    seed,TL,k=int(sys.argv[1]),float(sys.argv[2]),int(sys.argv[3]);n=k*k+1;rng=random.Random(seed);t0=time.time();R=collections.defaultdict(lambda:-9);cnt=0;arg={}
    while time.time()-t0<TL:
        E=graph(n,k,rng);z=lp(n,k,E,-np.ones(n))
        if -z.fun<k*k-1e-6:continue
        x=lp(n,k,E,np.array([rng.gauss(0,1) for _ in range(n)]),k*k).x;P=[(x[i],x[n+i],x[2*n+i]) for i in range(n)]
        if x[:n].min()>1e-4:v=stab(P,k);typ='cover' if v<k+1e-6 else 'special'
        else:typ='zero size'
        if typ!='special' and rng.random()<.85:continue
        cnt+=1
        for h in(.02,.06,.15,.35):
            for _ in range(3):
                m=rng.choice([1,2,3,n]);S=rng.sample(range(n),m);th=np.zeros(n)
                for i in S:th[i]=rng.choice([1,-1])*h*rng.choice([1,1,rng.random()])
                b=local(P,th,k)-k*k
                if b>R[typ,h]:R[typ,h]=b;arg[typ,h]=(P,th)
    print(cnt);[print(a,'%.6f'%v) for a,v in sorted(R.items())]
