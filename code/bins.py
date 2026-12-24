import pickle,itertools,subprocess,sys
from big import *
def bins(d,k,tol=2e-6):
    """can the sides be split into k groups, each with sum <= 1 ?  returns groups or None; also smallest possible max sum"""
    d=np.asarray(d);o=np.argsort(-d);best=[9,None]
    def rec(i,L,G):
        if max(L)>=best[0]-1e-12:return
        if i==len(o):best[0]=max(L);best[1]=[g[:] for g in G];return
        seen=set()
        for q in np.argsort(L):
            if round(L[q],12) in seen:continue
            seen.add(round(L[q],12));L[q]+=d[o[i]];G[q].append(int(o[i]));rec(i+1,L,G);L[q]-=d[o[i]];G[q].pop()
    rec(0,[0.]*k,[[] for _ in range(k)]);return best
if __name__=='__main__':
    D=pickle.load(open('rule.pkl','rb'));res={}
    for o,r in D:
        b,G=bins(r[6][0],3);key=('schedule<=3 moves' if o<99 else 'no',b<=1+2e-6);res.setdefault(key,[]).append((r[2],r[3],b,r))
    for a,v in sorted(res.items()):print(a[0],'| three rows:',a[1],'| count',len(v),'max total %.5f'%max(x[0] for x in v),'min loss/h %.3f'%min(x[1] for x in v))
    z=sorted(res.get(('no',False),[]),key=lambda x:-x[0])[:6]
    for f,l,b,r in z:
        Y=r[6];t=r[4];print('neither: total %.5f tilt %.3f best max row %.5f'%(f,t,b))
        for i in np.argsort(-Y[0]):
            e=Y[0,i]*(ext(t,0) if i==0 else .5);print('   %.4f x %.4f..%.4f y %.4f..%.4f'%(Y[0,i],Y[1,i]-e,Y[1,i]+e,Y[2,i]-e,Y[2,i]+e),'tilted' if i==0 else '')
