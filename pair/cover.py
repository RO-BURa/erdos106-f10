"""checks that the finished jobs cover all tilts and all parts"""
import sys
D=[]
for f in sys.argv[1:]:
    for l in open(f):
        j,r=l[4:].split(' => ',1);p=j.split();o=[i for i,z in enumerate(p) if z.startswith('./')][0];p=p[o+1:]
        if ': done ' in r and 'BAD' not in r:D.append((tuple(map(float,p[:4])),int(p[9]),float(r.split(' time ')[-1])))
edges=[.2,.35,.5,.786];cells=0;bad=0
import itertools
G=sorted({round(x,6) for d,_,_ in D for x in d[:2]});H=sorted({round(x,6) for d,_,_ in D for x in d[2:]})
for part in range(40):
    Q=[d for d,p,_ in D if p==part]
    for a,b in zip(G,G[1:]):
        for c,e in zip(H,H[1:]):
            x,y=(a+b)/2,(c+e)/2
            if not(.2<x<.786 and .2<abs(y)<.786) or abs(y)>x:continue
            cells+=1;bad+=not any(q[0]<=x<=q[1] and q[2]<=y<=q[3] for q in Q)
print('finished jobs',len(D),'cells checked',cells,'not covered',bad,'CPU hours %.1f'%(sum(t for *_,t in D)/3600))
