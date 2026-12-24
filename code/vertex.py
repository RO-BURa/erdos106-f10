# Vertex theorem. e beyond the lower right edge of P. V = vertical line through P's top vertex, H = horizontal line through its left vertex.
# B1 = highest other upright below P on V, R1 = first other upright right of P on H.
# If e.bottom >= B1.top and e.right <= R1.left, then p+e <= free length on V or on H (proved by hand).
# Then total <= k if on the k lines of that offset:  (empty length on the other k-1 lines) >= (k^2-1-M)/k.
import pickle
from shape10 import *
def flips(X,t):
    for fx in(0,1):
        for fy in(0,1):
            Y=X.copy();
            if fx:Y[1]=1-Y[1]
            if fy:Y[2]=1-Y[2]
            yield Y,(t if fx==fy else np.pi/2-t)
def test(X,t,k,tol=3e-6):
    """returns (geometry applies, room as proved, total settled)"""
    n=X.shape[1];geo=False;roomok=True
    for Y,tt in flips(X,t):
        c,s=np.cos(tt),np.sin(tt);p=Y[0,0];U=c+s;x0,y0=Y[1,0]-p*U/2,Y[2,0]-p*U/2;lo=Y[1:]-Y[0]/2;hi=Y[1:]+Y[0]/2
        for e in range(1,n):
            # upper left vertex of e below the lower right edge:  s X - c Y >= p s^2 (box coordinates)
            if s*(lo[0,e]-x0)-c*(hi[1,e]-y0)<p*s*s-tol:continue
            I=[i for i in range(1,n) if i!=e];vx,vy=x0+p*c,y0+p*c
            for sv in(-1e-5,1e-5):
                for sh in(-1e-5,1e-5):
                    on=[i for i in I if lo[0,i]<vx+sv<hi[0,i]];B=max([hi[1,i] for i in on if Y[2,i]<Y[2,0]]+[0.]);T=min([lo[1,i] for i in on if Y[2,i]>Y[2,0]]+[1.])
                    oh=[i for i in I if lo[1,i]<vy+sh<hi[1,i]];Rr=min([lo[0,i] for i in oh if Y[1,i]>Y[1,0]]+[1.]);Ll=max([hi[0,i] for i in oh if Y[1,i]<Y[1,0]]+[0.])
                    if lo[1,e]<B-tol or hi[0,e]>Rr+tol:continue
                    geo=True;rv,rh=T-B,Rr-Ll;need=p+Y[0,e]
                    if max(rv,rh)<need-3e-5:roomok=False
                    for ax,r,v in((0,rv,vx+sv),(1,rh,vy+sh)):
                        if r<need-3e-5:continue
                        a=v%(1/k);L=a+np.arange(k)/k;d=Y[0,I];l=lo[ax,I];h=hi[ax,I];hit=(l[None]<L[:,None])&(L[:,None]<h[None]);M=hit.sum()
                        rest=k-(hit*d).sum()-r
                        if rest>=(k*k-1-M)/k-3e-5:return True,roomok,True
    return geo,roomok,False
if __name__=='__main__':
    R=pickle.load(open('shape10.pkl','rb'));C=Counter();left=[]
    for still,r,f,l,t,q,Y in R:
        g,ro,s=test(Y,t,3);C[g,ro,s]+=1
        if not s:left.append((f,g,t,Y))
    for a,b in sorted(C.items()):print('e in a corner gap',a[0],'| room as proved',a[1],'| settled',a[2],':',b)
    for lo in(2.8,2.9,2.95,2.98,2.99,2.998):print('total >=',lo,'not settled',sum(z[0]>=lo for z in left),'of',sum(r[2]>=lo for r in R))
    left.sort(key=lambda z:-z[0])
    for f,g,t,Y in left[:2]:
        print('not settled: total %.5f tilt %.3f'%(f,t),'geometry',g)
        for i in np.argsort(-Y[0]):
            h=Y[0,i]*(ext(t,0) if i==0 else .5);print('   %.4f x %.4f..%.4f y %.4f..%.4f'%(Y[0,i],Y[1,i]-h,Y[1,i]+h,Y[2,i]-h,Y[2,i]+h),'tilted' if i==0 else '')
