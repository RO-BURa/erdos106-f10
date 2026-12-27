from lp import *
"""variables: extents l,r,p(up),m(down) >=0 of each square around its point; l+r=p+m=d. offset (a,b)"""
T1=((0,0),(0,1),(0,2),(0,3),(1,1),(1,2),(1,3),(2,1),(2,2),(2,3))
T2=((0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(1,3),(2,1),(2,2),(2,3))
T3=((0,1),(0,2),(1,0),(1,1),(1,2),(1,3),(2,1),(2,2),(2,3),(3,1))
def solve(S,t,show=True):
    c,s=np.cos(t),np.sin(t);n=len(S);N=4*n+2;A=[];b=[];name=[];pos={p:i for i,p in enumerate(S)}
    def add(co,r,nm):
        z=np.zeros(N)
        for k,q in co:z[k]+=q
        A.append(z);b.append(r);name.append(nm)
    L,R,P,M=[lambda i,k=k:4*i+k for k in range(4)];a,B=4*n,4*n+1
    for (p,q),i in pos.items():
        # left wall x c + y s>=0: worst corner lower-left; right wall <=3: upper-right ; bottom -x s+y c>=0: lower right; top <=3: upper left
        add([(L(i),c),(M(i),s),(a,-c),(B,-s)],p*c+q*s,('LEFT',(p,q)))
        add([(R(i),c),(P(i),s),(a,c),(B,s)],3-p*c-q*s,('RIGHT',(p,q)))
        add([(R(i),s),(M(i),c),(a,s),(B,-c)],-p*s+q*c,('BOT',(p,q)))
        add([(L(i),s),(P(i),c),(a,-s),(B,c)],3+p*s-q*c,('TOP',(p,q)))
        if (p+1,q) in pos:add([(R(i),1),(L(pos[p+1,q]),1)],1,('row',(p,q)))
        if (p,q+1) in pos:add([(P(i),1),(M(pos[p,q+1]),1)],1,('col',(p,q)))
    Ae=[];
    for i in range(n):
        z=np.zeros(N);z[[L(i),R(i)]]=1;z[[P(i),M(i)]]=-1;Ae.append(z)
    co=np.zeros(N)
    for i in range(n):co[[L(i),R(i),P(i),M(i)]]=-.5
    r=linprog(co,A_ub=np.array(A),b_ub=b,A_eq=np.array(Ae),b_eq=np.zeros(n),bounds=[(0,None)]*(4*n)+[(None,None)]*2)
    if show:
        print('t',t,'value %.5f'%-r.fun,'slope %.3f'%((9+r.fun)/t))
        for w in('LEFT','RIGHT','BOT','TOP','row','col'):print('  ',w,[(nm[1],round(-y,3)) for nm,y in zip(name,r.ineqlin.marginals) if nm[0]==w and y<-1e-7])
    return -r.fun
if __name__=="__main__":
  for S in(T1,T2,T3):
    print(S)
    for t in(.001,.1,.2):solve(S,t)
