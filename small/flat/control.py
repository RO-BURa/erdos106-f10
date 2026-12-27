"""Control: largest first-order change of the total and W/tau there. K=3: negative, W/tau<1/2. K=4: positive, W/tau>1/2."""
from c1 import *
from scipy.optimize import milp,LinearConstraint,Bounds
from leaf import k
def go(c,r,tau):
    B=base()+pwalls(c,r,tau);ch=[('P',q,o) for q,o in tinytau(c,r,tau)]+[('D',q,tuple((b,(a[b],0)) for b in(0,1))) for cc in range(1,k) for rr in range(1,k) for q,a in diag(cc,rr)]
    nb=sum(len(q[2]) for q in ch);N=NV+nb;A=[np.r_[row,np.zeros(nb)] for row,b,_ in B];ub=[b for _,b,_ in B];lb=[-np.inf]*len(B);M=60;j=NV
    for _,q,o in ch:
        x=np.zeros(N);x[j:j+len(o)]=1;A.append(x);lb.append(1);ub.append(np.inf)
        for ax,(row,b) in o:x=np.r_[row,np.zeros(nb)];x[j]=M;A.append(x);lb.append(-np.inf);ub.append(b+M);j+=1
    c_=np.zeros(N);c_[2:NV-2:4]=-1;z=milp(c_,constraints=LinearConstraint(np.array(A),lb,ub),bounds=Bounds(np.r_[np.full(NV,-15),np.zeros(nb)],np.r_[np.full(NV,15),np.ones(nb)]),integrality=np.r_[np.zeros(NV),np.ones(nb)],options=dict(time_limit=120))
    return 1-z.fun,z.x,ch,z.message
for tau in(.05,.15):
    v,x,ch,msg=go(1,1,tau);name=[];j=NV
    for kd,q,o in ch:
        for ax,_ in o:
            if x[j]>.5 and kd=='P':name.append((kd,q,ax))
            j+=1
    cst=-(np.cos(tau)-np.sin(tau))/2;W=[]
    for a,sq,pos,sg in paths(1,1,name):
        up=(sg==1) if a==0 else (sg==-1);q=sq[pos if up else pos-1];s=1 if x[4*ID(*q)+3]>=0 else -1;W.append(round((gaprow(q,a,sg,s)[0]@x[:NV]+cst)/tau,4))
    print('k',k,'tau',tau,'1+sum u = %.5f'%v,msg[:40],'W/tau on the paths',W,flush=True)
