"""fixed small tilt tau>0 (counterclockwise) of P: largest W of the neighbour where the path needs the unfavourable direction, tilts of the nine squares free, sum>=0"""
from leaf import *
from gap import paths,gaprow
import time
def tinytau(c,r,tau):
    co,si=np.cos(tau),np.sin(tau);out=[]
    # vertices relative to the centre
    TL=(-.5*co-.5*si,.5*co-.5*si);BL=(-.5*co+.5*si,-.5*co-.5*si);BR=(.5*co+.5*si,-.5*co+.5*si);TR=(.5*co-.5*si,.5*co+.5*si)
    for i,sx in((c-1,-1),(c,1)):
        for j,sy in((r-1,-1),(r,1)):
            if not(0<=i<k and 0<=j<k):continue
            ox=-sx*.5;oy=-sy*.5;X=np.zeros(NV);Y=np.zeros(NV);side(i,j,0,int(-sx),oy,X,1);side(i,j,1,int(-sy),ox,Y,1)     # corner position (X,Y)
            px=np.zeros(NV);px[PX]=1;py=np.zeros(NV);py[PX+1]=1;h=(co+si)/2
            bx=((X-px)*(-sx),-h);by=((Y-py)*(-sy),-h)       # beside the box, above/below the box
            # beyond the slanted side between the two extreme vertices towards this corner: outward normal n, n.(corner-centre)>=1/2
            nn={(-1,1):(-si,co),(-1,-1):(-co,-si),(1,-1):(si,-co),(1,1):(co,si)}[(sx,sy)]
            sl=(-(nn[0]*(X-px)+nn[1]*(Y-py)),-.5);ty=1 if abs(nn[1])>abs(nn[0]) else 0
            out.append(((i,j),((0,bx),(1,by),(ty,sl))))
    return out
def pwalls(c,r,tau):
    h=(np.cos(tau)+np.sin(tau))/2;return [(q,-h,n_) for q,_,n_ in walls(c,r)]
S=np.zeros(NV);S[2:PX:4]=-1
def run(c,r,tau,sig=0,verbose=False):
    B=base()+pwalls(c,r,tau)+[(S,1.+sig,'sum')];ch=[('P',q,o) for q,o in tinytau(c,r,tau)]+[('D',q,tuple((b,(a[b],0)) for b in(0,1))) for cc in(1,2) for rr in(1,2) for q,a in diag(cc,rr)]
    best=collections.defaultdict(lambda:-9.);cnt=collections.Counter()
    cst=-(np.cos(tau)-np.sin(tau))/2
    def target(name):
        """all pairs path -> relevant square"""
        out=[]
        for a,sq,pos,sg in paths(c,r,[(k_,q,a_) for k_,q,a_ in name if k_=='P']):
            up=(sg==1) if a==0 else (sg==-1)     # relevant square after P on the path (True) or before it
            idx=pos if up else pos-1
            out.append((a,sg,sq[idx] if 0<=idx<k else None))
        return out
    def rec(R,rest,name,T,incumbent):
        # first fix the choices of P, then for every path maximise W with branch and bound over diagonals
        t=next((x for x,q in enumerate(rest) if q[0]=='P'),None)
        if t is not None:
            k_,q,o=rest[t]
            for ax,(row,b) in o:
                R2=R+[(row,b,0)];z=solve(R2)
                if z.status==2:cnt['infeasible']+=1;continue
                rec(R2,rest[:t]+rest[t+1:],name+[(k_,q,ax)],None,None)
            return
        T=target(name)
        if not T:cnt['no path']+=1;best['no path']=max(best['no path'],bb(R,rest,S*-1,1.,-9));return
        vals=[]
        for a,sg,q in T:
            if q is None:vals.append(-9);continue
            m=-9
            for s in(1,-1):
                w,_=gaprow(q,a,sg,s);x=np.zeros(NV);x[4*ID(*q)+3]=-s;m=max(m,bb(R+[(x,0,'s')],rest,w,cst,m))
            vals.append(m)
        cnt['ok']+=1;v=min(vals);nm=tuple(a_ for _,_,a_ in name);best['W']=max(best['W'],v)
        if verbose:print(name,[round(x/tau,5) for x in vals])
    def bb(R,rest,obj,c0,inc):
        z=solve(R,obj)
        if z.status==2:return max(inc,-9)
        if z.status!=0 and z.status!=3:z=linprog(-obj,A_ub=np.array([q[0] for q in R]),b_ub=np.array([q[1] for q in R])+1e-12,bounds=(-1e4,1e4),method='highs')
        if z.status==2:return max(inc,-9)
        if z.status==3 or z.fun is None:v=99;x=None
        else:v=-z.fun+c0;x=z.x
        if v<=inc+1e-12:return inc
        if x is None:t=0
        else:
            viol=[min(row@x-b for ax,(row,b) in q[2]) for q in rest]
            if not viol or max(viol)<1e-10:return v
            t=int(np.argmax(viol))
        if not rest:return v
        for ax,(row,b) in rest[t][2]:inc=max(inc,bb(R+[(row,b,0)],rest[:t]+rest[t+1:],obj,c0,inc))
        return inc
    rec(B,ch,[],None,None);return dict(best),dict(cnt)
if __name__=='__main__':
    for c,r in((0,0),(1,0),(2,0),(1,1)):
        for tau in(.1,.05,.025):
            for K in(2,8):
                t0=time.time();b,cnt=run(c,r,tau,K*tau**3);w=b.get('W',-9);print((c,r),tau,'K',K,'W/tau %.6f'%(w/tau),'(1/2-W/tau)/tau %.4f'%((.5-w/tau)/tau),'no path',b.get('no path'),cnt,round(time.time()-t0,1),flush=True)
