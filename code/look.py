from deep import *
from scipy.optimize import milp,LinearConstraint,Bounds
def sched(d,G=60):
    """can jobs of length d_i and load d_i be put on [0,1] with load <= 1? start times on a grid built from sums (left-shifted)"""
    # candidate starts: subset sums, both from left and right
    S={0.}
    for x in d:S|={round(a+x,9) for a in S if a+x<1}
    S=sorted(S);C=[(i,a) for i,x in enumerate(d) for a in S if a+x<=1+1e-9]
    if len(C)>9000:return None
    pts=sorted({a for _,a in C});import scipy.sparse as sp
    A=sp.lil_matrix((len(d)+len(pts),len(C)));ps=np.array(pts)
    for j,(i,a) in enumerate(C):
        A[i,j]=1
        for q in np.nonzero((ps>=a-1e-9)&(ps<a+d[i]-1e-7))[0]:A[len(d)+q,j]=d[i]
    z=milp(np.zeros(len(C)),constraints=LinearConstraint(A.tocsr(),np.r_[np.ones(len(d)),np.zeros(len(pts))],np.r_[np.ones(len(d)),np.ones(len(pts))+1e-6]),integrality=np.ones(len(C)),bounds=Bounds(0,1),options=dict(time_limit=60))
    return z.status
if __name__=='__main__':
    for t,e in((.1,.3),(.3,.3),(.3,.6)):
        _,_,(f,X)=deep(t,e,60,3);th=np.zeros(10);th[0]=t
        a,b=interval(X,t,0),interval(X,t,1);p=X[0,0];h=p*(np.cos(t)+np.sin(t)-1)
        print('tilt',t,'depth',e,'total %.5f'%f,'p %.4f h %.4f'%(p,h),'free x %.4f y %.4f'%(a,b),'blocked' if max(a,b)<p-1e-6 else 'stand-in exists')
        for i in np.argsort(-X[0]):
            z=[X[q,i]+sg*X[0,i]*ext(th[i],0) for q in(1,2) for sg in(-1,1)]
            print('   side %.4f  x %.4f..%.4f  y %.4f..%.4f'%(X[0,i],*z),'<- tilted' if i==0 else '')
        print('   any upright schedule (status 0 = yes):',sched(np.round(X[0],7)),flush=True)
