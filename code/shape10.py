# structure of near-extremal packings, one tilted P (index 0), e = smallest upright, the other 8 uprights with side > 1/4
import pickle
from big import *
from collections import Counter
def comp(X,ax,e,k):
    """component (lo,hi) of {x: at most k-1 of the other uprights on the line} around P's centre, and the total measure of that set"""
    I=[i for i in range(1,X.shape[1]) if i!=e];lo=X[ax+1,I]-X[0,I]/2;hi=X[ax+1,I]+X[0,I]/2
    b=np.unique(np.r_[0,1,lo,hi].clip(0,1).round(7));m=(b[1:]+b[:-1])/2;w=np.diff(b)
    N=((lo[None]<m[:,None])&(m[:,None]<hi[None])).sum(1);ok=(N<=k-1)|(w<3e-7)
    c=X[ax+1,0];q=int(np.clip(np.searchsorted(b,c)-1,0,len(m)-1));
    if not ok[q]:return None,w[N<=k-1].sum(),N.max()
    a=z=q
    while a>0 and ok[a-1]:a-=1
    while z<len(m)-1 and ok[z+1]:z+=1
    return (b[a],b[z+1]),w[N<=k-1].sum(),N.max()
if __name__=='__main__':
    from multiprocessing import Pool
    with Pool(2) as p:R=sum(p.starmap(go,[(51,130,1),(52,130,1),(53,130,0),(54,130,0)],chunksize=1),[])
    pickle.dump(R,open('shape10.pkl','wb'));k=3;C=Counter();worst=[]
    for still,r,f,l,t,q,Y in R:
        e=1+int(np.argmin(Y[0,1:]));oth=[i for i in range(1,10) if i!=e]
        if Y[0,oth].min()<=.25 or f<2.9:continue
        U=np.cos(t)+np.sin(t);p=Y[0,0];gx,Dx,_=comp(Y,0,e,k);gy,Dy,_=comp(Y,1,e,k)
        if gx is None or gy is None:C['centre not free']+=1;worst.append((f,'c',Y,t));continue
        W=gx[1]-gx[0];H=gy[1]-gy[0];room=max(W,H)>=p+Y[0,e]-3e-6
        ein=all(g[0]-3e-6<=Y[q+1,e]-Y[0,e]/2 and Y[q+1,e]+Y[0,e]/2<=g[1]+3e-6 for q,g in((0,gx),(1,gy)))
        intr=[max(0,g[0]-(Y[q+1,0]-p*U/2)) for q,g in((0,gx),(1,gy))]+[max(0,(Y[q+1,0]+p*U/2)-g[1]) for q,g in((0,gx),(1,gy))]
        big=max(intr)>p*(U-1)**2/2+3e-6;C[('room' if room else 'NO room','e in gap' if ein else 'e elsewhere','large intrusion' if big else 'small/no intrusion','measure ok' if max(Dx,Dy)>=p+Y[0,e]-3e-6 else 'measure fails')]+=1
        if not room:worst.append((f,ein,Y,t))
    for a,b in C.most_common():print(b,a)
    worst.sort(key=lambda z:-z[0])
    for f,ei,Y,t in worst[:3]:
        print('no room: total %.5f tilt %.3f'%(f,t),ei)
        for i in np.argsort(-Y[0]):
            h=Y[0,i]*(ext(t,0) if i==0 else .5);print('   %.4f x %.4f..%.4f y %.4f..%.4f'%(Y[0,i],Y[1,i]-h,Y[1,i]+h,Y[2,i]-h,Y[2,i]+h),'tilted' if i==0 else '')
