# how much does tilting a big square cost? max of 1+sum u + delta*s*theta_i in the first-order problem
import time
src=open('tiltgrid.py').read()
src=src.replace("tilts=True,tl=200,lim=3.):","tilts=True,tl=200,lim=3.,extra=None):").replace("cst[:N]=-1;","cst[:N]=-1\n    if extra:cst[3*N+extra[0]]-=extra[1]\n    ")
ns={'__name__':'x'};exec(src,ns);solve=ns['solve']
def f(a):
    t,r,c,i,d=a;t0=time.time();z=solve(3,r,c,t,extra=(i,d),tl=150);return a,z[0],z[1],z[2].status,round(time.time()-t0)
def star(a):
    t,r,c=a;out=[]
    lo,hi=0,.6
    def bad(d):
        for i in range(9):
            for s in(1,-1):
                if f((t,r,c,i,s*d))[1]>1e-9:return True
        return False
    for _ in range(6):
        m=(lo+hi)/2
        if bad(m):hi=m
        else:lo=m
    return a,solve(3,r,c,t)[0],lo
if __name__=='__main__':
    from multiprocessing import Pool
    J=[(t,r,c) for t in(.03,.1,.3,.7853) for r,c in((1,1),(0,1),(0,0))]
    with Pool(2) as q:
        for z in q.imap(star,J):print(z,flush=True)
