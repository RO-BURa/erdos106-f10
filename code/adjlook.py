from adj import *
from multiprocessing import Pool
if __name__=='__main__':
    J=[(5,.3,.03),(5,.3,.2),(5,.7,.3),(10,.3,.03),(10,.3,.2),(10,.3,.3)]
    with Pool(2) as q:
        for n,t,pm,(f,X),st in q.starmap(go,[(n,t,pm,150,3) for n,t,pm in J],chunksize=1):
            k=int((n-1)**.5);p=X[0,0];h=p*(np.cos(t)+np.sin(t)-1)
            print('n',n,'t',t,'pm',pm,'best %.5f p %.4f h %.4f pu %.4f loss/h %.3f'%(f,p,h,p+h,(k-f)/h),flush=True)
            for i in range(n):
                e=X[0,i]*(ext(t,0) if i==0 else .5);print('   %.4f x %.4f..%.4f y %.4f..%.4f'%(X[0,i],X[1,i]-e,X[1,i]+e,X[2,i]-e,X[2,i]+e),'PAC'[i] if i<3 else '')
