"""Control with real packings: fixed small tilts, exact non-overlap (a separating line along a side of one of the two squares), sides and positions free.
The best total must be below k^2, and below the prediction k^2 + v*eps^2 for the tilts of the worst case."""
import sys,random
from second import *
from scipy.optimize import linprog
k=3
def real(P,t,rng,tries,win=.1):
    n=len(P);best=-9;c0=[(p[0]+p[2]/2,p[1]+p[2]/2) for p in P];pairs=[]
    # vars cx,cy,s ; corner of i: c + s/2*(+-u +-v), u=(cos,sin), v=(-sin,cos)
    U=[(np.cos(a),np.sin(a)) for a in t]
    def corner(i,p,q):r=np.zeros((2,3*n));u=U[i];r[0,3*i]=1;r[1,3*i+1]=1;r[0,3*i+2]=(p*u[0]-q*u[1])/2;r[1,3*i+2]=(p*u[1]+q*u[0])/2;return r
    W=[];b=[]
    for i in range(n):
        for p in(1,-1):
            for q in(1,-1):
                r=corner(i,p,q)
                for a in(0,1):W+= [r[a],-r[a]];b+=[k,0]
    opt=[]
    for i in range(n):
        for j in range(i+1,n):
            L=[]
            for a in(0,1):
                for f,g in((i,j),(j,i)):
                    gap=P[g][a]-P[f][a]-P[f][2]
                    if gap<-1e-3:continue
                    for m in(i,j):   # normal of the square m close to the axis a: f before g
                        nn=np.array([U[m][0],U[m][1]]) if a==0 else np.array([-U[m][1],U[m][0]])
                        rows=[nn@corner(f,p,q)-nn@corner(g,p2,q2) for p in(1,-1) for q in(1,-1) for p2 in(1,-1) for q2 in(1,-1)]
                        L.append((gap,rows))
            opt.append(L)
    opt=[[e for e in L if e[0]>=min(.12,max(q[0] for q in L))-1e-3] for L in opt];cur=[rng.randrange(len(L)) for L in opt]
    
    def sol(cur):
        A=W+[r for L,c in zip(opt,cur) for r in L[c][1]]
        z=linprog(np.tile([0,0,-1.],n),A_ub=np.array(A),b_ub=np.r_[b,np.zeros(len(A)-len(b))],bounds=[(v-win*c,v+win*c) for i in range(n) for v,c in((c0[i][0],1),(c0[i][1],1),(P[i][2],min(1,5*P[i][2])))]);return -z.fun if z.status==0 else -9
    v=sol(cur)
    for _ in range(tries):
        q=rng.randrange(len(opt))
        if len(opt[q])<2:continue
        c2=list(cur);c2[q]=rng.randrange(len(opt[q]));w=sol(c2)
        if w>=v-1e-12:v,cur=w,c2
    return v

if __name__=='__main__':
    import time
    src=[(0,ast.literal_eval(l)) for l in open('open_points_k3.txt')];rng=random.Random(int(sys.argv[1]));rng.shuffle(src);nt=no=0;t0=time.time();worst=-9;R=collections.Counter()
    for l in src:
        if time.time()-t0>540:break
        P=l[1];n=len(P);v,why,ori=test(P,k)
        if v>-1e-3:
            if nt>=2:continue
            nt+=1;t=np.round(value(P,k,ori,why)[1][3::4]);s_=P[int(np.argmax(abs(t)))][2]
            print('tie s=%.3f'%s_,[(e,w,round(max(real(P,e*t,random.Random(q),200,w) for q in range(2))-9,10)/(s_*e**3)) for e,w in((.02,.01),(.01,.005),(.006,.004))],flush=True);continue
        # tilts from the worst case of a cover: compare with max(QP value, -1/2 sum s t^2)
        n_,lo,hi,s,C=setup(P,k);todo=[]
        for lam in covers(P,k,n,C,{},None):
            if not any(js for _,js in lam):continue
            q=value(P,k,{},lam)
            if q[1] is not None:todo.append(q[1][3::4])
        for t in todo[:1]:
            t=t/abs(t).max();bound=98
            for lam in covers(P,k,n,C,{},None):
                Js=[J for _,js in lam for J in js]
                if len(set(Js))>1:continue
                b0=-.5*sum(p[2]*a*a for p,a in zip(P,t));b1=b0
                if Js:
                    J=Js[0];lw=sum(l for l,js in lam for _ in js);good=(1 if J[3] else -1)*(1 if J[0]==0 else -1);cand=J[4] or (J[1],J[2]);un=[max(0,-good*t[m]) for m in cand];tau=min(un) if J[4] else max(un)
                    sv=1 if t[J[1]]>=0 else -1;su=1 if t[J[2]]>=0 else -1;R_,_=geom(P,k,{});r=np.zeros(4*n);r[2::4]=-1;E=[]
                    for i in range(n):e=np.zeros(4*n);e[4*i+3]=1;E.append(e)
                    w=gaprow(P,J,sv,su);z=linprog(-w,A_ub=np.array(R_+[r]),b_ub=np.zeros(len(R_)+1),A_eq=np.array(E),b_eq=t,bounds=(None,None))
                    if z.status==2:b1=-99
                    elif z.status==3:b1=98
                    else:b1=b0+max(0,-z.fun)*tau*lw
                bound=min(bound,b1)
            e=.03;g=(max(real(P,e*t,random.Random(q),250,.05) for q in range(2))-9)/e**2;no+=1;worst=max(worst,g-bound);R['ok' if g<=bound+.02 else 'VIOLATION']+=1
            if g>bound+.02:print('  smaller window:',[(e2,w2,round((max(real(P,e2*t,random.Random(q),250,w2) for q in range(2))-9)/e2**2,4)) for e2,w2 in((.02,.02),(.01,.01),(.005,.005))]);print('jump: bound %.4f real %.4f'%(bound,g),flush=True)
    print(dict(R),'largest real - bound',worst)
