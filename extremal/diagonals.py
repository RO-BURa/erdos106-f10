from nz3 import solve
for k,vs in((2,((1,1),)),(3,((0,0),(1,0),(1,1))),(4,((1,1),(1,0)))):
    for v in vs:
        for tau in(.05,.15,.4,.7854):
            print(k,v,tau,[(d,round(float(solve(k,*v,tau,False,diag=d,tl=60)[0]),5)) for d in('all','here','none')],flush=True)
