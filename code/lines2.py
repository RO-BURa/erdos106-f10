# Corner lemma for freely chosen lines V (vertical) and H (horizontal) through P's box, combined with the offset inequality.
from vertex import *
def test2(X,t,k,tol=3e-6):
    n=X.shape[1];geo=False;bad=False
    for Y,tt in flips(X,t):
        c,s=np.cos(tt),np.sin(tt);p=Y[0,0];U=c+s;b0=Y[1:,0]-p*U/2;b1=b0+p*U;lo=Y[1:]-Y[0]/2;hi=Y[1:]+Y[0]/2
        for e in range(1,n):
            if s*(lo[0,e]-b0[0])-c*(hi[1,e]-b0[1])<p*s*s-tol:continue
            I=np.array([i for i in range(1,n) if i!=e]);d=Y[0,I];need=p+Y[0,e];cand=[[],[]]
            for ax in(0,1):
                o=1-ax;q=np.unique(np.r_[b0[ax],b1[ax],np.clip(np.r_[lo[ax,I],hi[ax,I]],b0[ax],b1[ax]),
                    np.clip((np.r_[lo[ax,I],hi[ax,I]][:,None]+np.arange(-k,k+1)/k).ravel(),b0[ax],b1[ax])])
                for z in((q[1:]+q[:-1])/2)[np.diff(q)>1e-6]:
                    on=(lo[ax,I]<z)&(z<hi[ax,I]);J=I[on];A=max([hi[o,i] for i in J if Y[1+o,i]<Y[1+o,0]]+[0.]);D=min([lo[o,i] for i in J if Y[1+o,i]>Y[1+o,0]]+[1.])
                    if (ax==0 and lo[1,e]<A-tol) or (ax==1 and hi[0,e]>D+tol):continue
                    g=(D-b1[1]) if ax==0 else (b0[0]-A)           # g_T or g_L
                    L=z%(1/k)+np.arange(k)/k;hit=(lo[ax,I][None]<L[:,None])&(L[:,None]<hi[ax,I][None]);M=hit.sum();rest=k-(hit*d).sum()-(D-A)
                    cand[ax].append((g,D-A,rest>=(k*k-1-M)/k-3e-5))
            if not cand[0] or not cand[1]:continue
            lim=-p*(U-1)**2/2-tol
            for gT,rv,ov in cand[0]:
                for gL,rh,oh in cand[1]:
                    if c*gT+s*gL>=lim:
                        geo=True
                        if max(rv,rh)<need-1e-4:bad=True
                        if (rv>=need-3e-5 and ov) or (rh>=need-3e-5 and oh):return True,bad,True
    return geo,bad,False
if __name__=='__main__':
    R=pickle.load(open('shape10.pkl','rb'));g=np.random.default_rng(0);R.sort(key=lambda r:-r[2]);S=R[:1500]+[R[i] for i in g.choice(np.arange(1500,len(R)),2500,replace=False)];C=Counter();left=[]
    from multiprocessing import Pool
    with Pool(2) as P:O=P.starmap(test2,[(r[6],r[4],3) for r in S],chunksize=50)
    for r,(a,b,c_) in zip(S,O):
        C[a,b,c_]+=1
        if not c_:left.append((r[2],a,r[4],r[6]))
    for a,b in sorted(C.items()):print('lemma applies',a[0],'| contradiction to lemma',a[1],'| settled',a[2],':',b)
    for lo in(2.8,2.9,2.95,2.98,2.985,2.99,2.998):print('total >=',lo,'not settled',sum(z[0]>=lo for z in left),'of',sum(r[2]>=lo for r in S))
    left.sort(key=lambda z:-z[0])
    for f,ge,t,Y in left[:2]:
        print('not settled: total %.5f tilt %.3f'%(f,t),'lemma',ge)
        for i in np.argsort(-Y[0]):
            h=Y[0,i]*(ext(t,0) if i==0 else .5);print('   %.4f x %.4f..%.4f y %.4f..%.4f'%(Y[0,i],Y[1,i]-h,Y[1,i]+h,Y[2,i]-h,Y[2,i]+h),'tilted' if i==0 else '')
