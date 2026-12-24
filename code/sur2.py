from sur import *
import sur
def interval(X,t,ax):
    s=X[0];q=X[1:] if ax==0 else X[[2,1]];p=s[0];W=p*(np.cos(t)+np.sin(t));lo,hi=q[0,0]-W/2,q[0,0]+W/2
    e=np.unique(np.clip(np.r_[lo,hi,q[0,1:]-s[1:]/2,q[0,1:]+s[1:]/2],lo,hi));m=(e[1:]+e[:-1])/2;b=c=0
    for d,z in zip(np.diff(e),m):
        c=c+d if d<1e-7 or ((np.abs(z-q[0,1:])<s[1:]/2)*s[1:]).sum()<=1-p+1e-7 else 0;b=max(b,c)
    return b
sur.free=interval
if __name__=='__main__':
    from multiprocessing import Pool
    with Pool(2) as p:O=sum(p.starmap(sur.surv,[(11,200),(12,200)]),[])
    A=[f for f,o in O if o];B=[f for f,o in O if not o]
    print('packings',len(O),'stand-in',len(A),'max %.5f'%max(A),'over 3:',sum(f>3+1e-6 for f in A),'| none',len(B),'max',max(B) if B else None)
    for lo in(2.5,2.8,2.9,2.95,2.99):print('total >=',lo,'none/all',sum(f>=lo for f in B),sum(f>=lo for f,_ in O))
