from window import *
def rows_axis(X,t,k,ax,tol=2e-7):
    """k families of upright squares with pairwise disjoint projections on axis ax, one of them with room for p+e; returns e"""
    n=X.shape[1];p=X[0,0];d=X[0];iv=[(X[ax+1,i]-d[i]/2,X[ax+1,i]+d[i]/2) for i in range(n)]
    dis=lambda a,b:a[1]<=b[0]+tol or b[1]<=a[0]+tol
    for e in range(1,n):
        cap=1-p-d[e]+2e-6;rest=sorted((i for i in range(1,n) if i!=e),key=lambda i:-d[i])
        def rec(q,G):
            if q==len(rest):return True
            i=rest[q];emp=False
            for g in range(k):
                if g and not G[g]:
                    if emp:continue
                    emp=True
                if g==0 and sum(d[j] for j in G[0])+d[i]>cap:continue
                if all(dis(iv[i],iv[j]) for j in G[g]):
                    G[g].append(i)
                    if rec(q+1,G):return True
                    G[g].pop()
            return False
        if rec(0,[[] for _ in range(k)]):return e
    return None
if __name__=='__main__':
    # check of the corner lemma: random P, gaps, e as large as the lower right edge allows
    g=np.random.default_rng(1);bad=0;eq=9
    for _ in range(400000):
        t=g.uniform(.001,np.pi/2-.001);c,s=np.cos(t),np.sin(t);u=c+s;p=1;y0,gx,gT,gL=g.normal(0,g.choice([.01,.1,.3]),4)
        e=(p*s*c+s*gx+c*y0)/u
        if e<=0:continue
        if p+e>p*u+y0+gT+1e-12 and p+e>p*u+gx+gL+1e-12:
            m=-(c*gT+s*gL)-p*(u-1)**2/2;eq=min(eq,m);bad+=m<-1e-12
    print('corner lemma: violations',bad,'smallest margin %.2e'%eq)
    D=pickle.load(open('rule.pkl','rb'));Z=[];C=Counter()
    for o,r in D:
        a=rows_axis(r[6],r[4],3,0) is not None or rows_axis(r[6],r[4],3,1) is not None;C[a]+=1
        if not a:Z.append((r[2],o,r))
    print('blocked packings: row rule applies',C[True],'does not',C[False])
    for lo in(2.9,2.95,2.99,2.995,2.999):print('total >=',lo,'not covered',sum(z[0]>=lo for z in Z),'of',sum(r[2]>=lo for _,r in D))
    print('not covered by the row rule, but by moving <=3 squares:',sum(z[1]<99 for z in Z),'| by neither:',sum(z[1]==99 for z in Z),'max total',max([z[0] for z in Z if z[1]==99] or [0]))
    Z.sort(key=lambda z:-z[0])
    for f,o,r in Z[:2]:
        Y=r[6];t=r[4];print('not covered: total %.5f tilt %.3f moves %d'%(f,t,o))
        for i in np.argsort(-Y[0]):
            e=Y[0,i]*(ext(t,0) if i==0 else .5);print('   %.4f x %.4f..%.4f y %.4f..%.4f'%(Y[0,i],Y[1,i]-e,Y[1,i]+e,Y[2,i]-e,Y[2,i]+e),'tilted' if i==0 else '')
