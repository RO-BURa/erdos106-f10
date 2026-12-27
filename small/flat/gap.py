from leaf import *
import time
def paths(c,r,name):
    """columns or rows in which P is separated from its neighbours along the direction of the path. returns (a, square list in order, index of P, side): a = axis of the gap"""
    o={q:a for kind,q,a in name if kind=='P'};out=[]
    for i,sg in((c-1,1),(c,-1)):              # sg=+1: the column is on the left of the crossing, its right ends matter
        if 0<=i<k and all(o.get((i,j),1)==1 for j in(r-1,r) if 0<=j<k):out.append((0,[(i,j) for j in range(k)],r,sg))
    for j,sg in((r-1,1),(r,-1)):
        if 0<=j<k and all(o.get((i,j),0)==0 for i in(c-1,c) if 0<=i<k):out.append((1,[(i,j) for i in range(k)],c,sg))
    return out
def gaprow(q,a,sg,s):   # W = distance of the nearest crossing line of P from the last crossing line of q ; s = sign of t_q ; + (|tau|/2 of P not included)
    w=np.zeros(NV);w[PX+a]=sg;cst=-.5;m=4*ID(*q);w[m+a]-=sg;w[m+2]-=.5;w[m+3]+=.5*s;return w,cst
if __name__=='__main__':
    for c,r in((0,0),(1,0),(1,1)):
        o,_=leaves(c,r);R0=collections.Counter();t0=time.time()
        for name,R,v in o:
            S=np.zeros(NV);S[2:PX:4]=-1;R2=R+[(S,1.,'sum')];ps=paths(c,r,name);res=[]
            for a,sq,pos,sg in ps:
                L=[]
                for q in sq:
                    best=-9
                    for s in(1,-1):
                        w,cst=gaprow(q,a,sg,s);x=np.zeros(NV);x[4*ID(*q)+3]=-s;z=solve(R2+[(x,0,'sign')],w);best=max(best,99 if z.status==3 else -9 if z.status==2 else -z.fun+cst)
                    L.append(round(best,4)+0.)
                res.append((a,sg,pos,tuple(L)))
            R0[tuple(res)]+=1
        print((c,r),len(o),round(time.time()-t0));[print('   ',m,q) for q,m in R0.most_common(12)]
