# how often does the window theorem apply?  (one tilted square, index 0)
import pickle
from big import *
from collections import Counter
def groups(iv,rest,k,win,tol=2e-7):
    """split rest into k families of pairwise disjoint intervals, family 0 also avoiding win"""
    rest=sorted(rest,key=lambda i:-(iv[i][1]-iv[i][0]))
    dis=lambda a,b:a[1]<=b[0]+tol or b[1]<=a[0]+tol
    def rec(q,G):
        if q==len(rest):return True
        i=rest[q];emp=False
        for g in range(k):
            if g and not G[g]:
                if emp:continue
                emp=True
            if (g or dis(iv[i],win)) and all(dis(iv[i],iv[j]) for j in G[g]):
                G[g].append(i)
                if rec(q+1,G):return True
                G[g].pop()
        return False
    return rec(0,[[] for _ in range(k)])
def window(X,t,k):
    n=X.shape[1];U=np.cos(t)+np.sin(t);p=X[0,0]
    IV=[[(X[q,i]-X[0,i]*(U if i==0 else 1)/2,X[q,i]+X[0,i]*(U if i==0 else 1)/2) for i in range(n)] for q in(1,2)]
    for es in [(e,) for e in range(1,n)]:
        W=[(min(iv[i][0] for i in (0,)+es),max(iv[i][1] for i in (0,)+es)) for iv in IV]
        need=p+X[0,es[0]];rest=[i for i in range(1,n) if i not in es]
        # maximal windows: extend the window in each axis to free room; the longer side must hold p+e
        for ax in(0,1):
            iv=IV[ax];lo,hi=W[ax];ends_l=sorted({0.}|{iv[i][1] for i in rest if iv[i][1]<=lo+2e-7});ends_r=sorted({1.}|{iv[i][0] for i in rest if iv[i][0]>=hi-2e-7})
            for a in ends_l[::-1]:
                for b in ends_r:
                    if b-a>=need-2e-6:
                        if groups(iv,rest,k,(a,b)):return es[0]
                        break
    return None
if __name__=='__main__':
    D=pickle.load(open('rule.pkl','rb'));C=Counter();mx={}
    for o,r in D:
        w=window(r[6],r[4],3) is not None;C[w]+=1;mx[w]=max(mx.get(w,0),r[2])
    print('blocked packings: window theorem applies',C[True],'max %.5f'%mx.get(True,0),'| does not',C[False],'max %.5f'%mx.get(False,0))
    Z=sorted([r for o,r in D if window(r[6],r[4],3) is None],key=lambda r:-r[2])
    for lo in(2.9,2.95,2.99,2.995,2.999):print('total >=',lo,'not covered',sum(r[2]>=lo for r in Z),'of',sum(r[2]>=lo for _,r in D))
    for r in Z[:3]:
        Y=r[6];t=r[4];print('not covered: total %.5f tilt %.3f'%(r[2],t))
        for i in np.argsort(-Y[0]):
            e=Y[0,i]*(ext(t,0) if i==0 else .5);print('   %.4f x %.4f..%.4f y %.4f..%.4f'%(Y[0,i],Y[1,i]-e,Y[1,i]+e,Y[2,i]-e,Y[2,i]+e),'tilted' if i==0 else '')
