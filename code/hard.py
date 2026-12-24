import pickle
from look import *
D=pickle.load(open('rule.pkl','rb'));H=[r for o,r in D if o==99];H.sort(key=lambda r:-r[2]);seen=0;last=None
def smax(d):
    """largest total of a schedule-type bound: scale all sides by q, find largest q with a schedule"""
    lo,hi=.97,1.
    if sched(np.floor(d*1e6)/1e6)==0:return 1.
    for _ in range(8):
        q=(lo+hi)/2
        if sched(np.floor(q*d*1e6)/1e6)==0:lo=q
        else:hi=q
    return lo
for r in H:
    if last is not None and abs(r[2]-last)<4e-4:continue
    last=r[2];Y=r[6];t=r[4];d=np.sort(Y[0])[::-1]
    st=sched(np.floor(d*1e6)/1e6);print('total %.5f tilt %.3f loss/h %.3f'%(r[2],t,r[3]),'full schedule:',{0:'yes',2:'no'}.get(st,st),flush=True)
    if seen<4:
        for i in np.argsort(-Y[0]):
            e=Y[0,i]*(ext(t,0) if i==0 else .5);print('   %.4f x %.4f..%.4f y %.4f..%.4f'%(Y[0,i],Y[1,i]-e,Y[1,i]+e,Y[2,i]-e,Y[2,i]+e),'tilted' if i==0 else '')
    seen+=1
    if seen>=14:break
