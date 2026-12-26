"""zero vertices of all states of the finished run (parts too)"""
import sys;part=int(sys.argv[1]);exec(open('families.py').read().split("if __name__=='__main__':\n    TL")[0].replace("ARG=list(sys.argv)","ARG=['x','3']"))
import pickle
def key(p):
    P=p.reshape(n,3);best=None
    for g in range(8):
        Q=[]
        for x,y,s in P:
            if g&1:x=k-x-s
            if g&2:y=k-y-s
            if g&4:x,y=y,x
            Q.append((round(x+1e-9,5)+0.,round(y+1e-9,5)+0.,round(s,5)))
        Q=tuple(sorted(Q));best=Q if best is None or Q<best else best
    return best
rng=np.random.default_rng(3);D={};t0=time.time();todo,h,*_=pickle.load(open('ck3_3_%d.pkl'%part,'rb'));seen=set();ns=0;EX={}
for u,(c,dep) in enumerate(todo):
    F=Face(c)
    if not F.generic() or F.grid:continue
    q=canon(F)
    if q in seen:continue
    seen.add(q);s=Fam(F);C=Cells(s);ns+=1;V=s.V.copy();z=[p for p in V if p[2::3].min()>1e-9 and C.alone(p)>-1e-5];g=[p for p in V if p[2::3].min()<=1e-9]
    for p in z:D.setdefault(key(p),p)
    for S in itertools.chain([(p,) for p in z],itertools.combinations(z,2),[(p,r) for p in z for r in g],[(p,q_,r) for p,q_ in itertools.combinations(z,2) for r in g]):
        S=np.array(S);kk=key(S.mean(0))
        if len(S)>1 and kk in EX:continue
        if len(S)==1 or C.alone(S.mean(0))>-1e-5:EX.setdefault(kk,S)
    if ns%100==0:print(ns,u,len(todo),len(D),len(EX),round(time.time()-t0),flush=True);pickle.dump((D,EX),open('zero_%d.pkl'%part,'wb'))
pickle.dump((D,EX),open('zero_%d.pkl'%part,'wb'));print('done states',ns,'zero vertices',len(D),'zero faces found',len(EX),collections.Counter(len(v) for v in EX.values()))
