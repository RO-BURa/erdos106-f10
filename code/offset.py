# Offset rule. Others = the k^2-1 uprights without e. For an offset a let R(a) = length left empty by the others on the k lines a+j/k,
# M(a) = number of their hits. Then  T <= k - R(a) - (M(a)-(k^2-1))/k,  so total <= k as soon as  p+e <= R(a) + (M(a)-k^2+1)/k  for one a.
import pickle
from shape10 import *
def val(X,ax,e,k):
    I=[i for i in range(1,X.shape[1]) if i!=e];d=X[0,I];lo=X[ax+1,I]-d/2;hi=lo+d
    b=np.unique(np.r_[0,(np.r_[lo,hi]*k%1)/k,1/k]);w=np.diff(b);a=((b[1:]+b[:-1])/2)[w>2e-7]
    best=-9
    for z in a:
        L=z+np.arange(k)/k;h=(lo[None]<L[:,None])&(L[:,None]<hi[None]);best=max(best,k-(h*d).sum()+(h.sum()-k*k+1)/k)
    return best
if __name__=='__main__':
    R=pickle.load(open('shape10.pkl','rb'));k=3;C=Counter();left=[]
    for still,r,f,l,t,q,Y in R:
        ok=False;p=Y[0,0]
        for e in np.argsort(Y[0,1:])+1:
            if max(val(Y,0,e,k),val(Y,1,e,k))>=p+Y[0,e]-4e-6:ok=True;break
        big=np.sort(Y[0,1:])[1]>.25;C[('eight above 1/4' if big else 'smaller ones',ok)]+=1
        if not ok:left.append((f,big,t,Y))
    print('blocked packings',len(R));[print(a,b) for a,b in sorted(C.items())]
    for lo in(2.8,2.9,2.95,2.98,2.99):print('total >=',lo,'not settled',sum(z[0]>=lo for z in left),'of',sum(r[2]>=lo for r in R))
    left.sort(key=lambda z:-z[0])
    for f,big,t,Y in left[:2]:
        print('not settled: total %.5f tilt %.3f'%(f,t),big)
        for i in np.argsort(-Y[0]):
            h=Y[0,i]*(ext(t,0) if i==0 else .5);print('   %.4f x %.4f..%.4f y %.4f..%.4f'%(Y[0,i],Y[1,i]-h,Y[1,i]+h,Y[2,i]-h,Y[2,i]+h),'tilted' if i==0 else '')
