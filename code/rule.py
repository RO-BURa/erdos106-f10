from big import *
import subprocess,pickle,sys
from collections import Counter
if __name__=='__main__':
    from multiprocessing import Pool
    with Pool(2) as p:R=sum(p.starmap(go,[(31,150,1),(32,150,1),(33,150,0),(34,150,0)],chunksize=1),[])
    R.sort(key=lambda r:-r[2]);g=np.random.default_rng(0)
    pick=R[:700]+[R[i] for i in g.choice(len(R),1300,replace=False)]
    inp='3\n'+'\n'.join('10 '+' '.join('%.10f'%v for v in r[6].ravel()) for r in pick)
    try:out=subprocess.run(['./move'],input=inp,capture_output=True,text=True,timeout=230).stdout.split()
    except subprocess.TimeoutExpired as e:out=e.stdout.decode().split()
    out=[int(v) for v in out];print('blocked packings',len(R),'tested',len(out))
    top=out[:700];print('700 with the largest totals (%.4f .. %.4f):'%(pick[0][2],pick[699][2]),sorted(Counter(top).items()))
    print('random blocked:',sorted(Counter(out[700:]).items()))
    for r in(0,1,2,3,99):
        z=[(pick[i][2],pick[i][3],i) for i,v in enumerate(out) if v==r]
        if z:print('needs',r,'moved: count',len(z),'max total %.5f'%max(z)[0],'min loss/h %.3f'%min(q[1] for q in z))
    pickle.dump([(o,pick[i]) for i,o in enumerate(out)],open('rule.pkl','wb'))
