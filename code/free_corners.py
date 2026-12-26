"""Random test of Lemma 38b: corner triangles of the boxes of two disjoint tilted squares. Needs shapely."""
import random
from math import cos,sin,pi
from shapely.geometry import Polygon
random.seed(1)
def sq(cx,cy,K,t):
    c,s=cos(t),sin(t);h=K*(c+s)/2;V=[(cx-K/2*x*c+K/2*y*s,cy-K/2*x*s-K/2*y*c) for x,y in((1,1),(-1,1),(-1,-1),(1,-1))]
    P=Polygon(V);T=[]
    for sx,sy in((-1,-1),(1,-1),(1,1),(-1,1)):
        w=(cx+sx*h,cy+sy*h);q=[v for v in V if abs(v[0]-w[0])<1e-9 or abs(v[1]-w[1])<1e-9];T.append(Polygon([w]+q))
    return P,T
n=ov=0;eps=1e-15
while n<60000:
    K=random.uniform(.2,1);P,T=sq(0,0,1,random.uniform(.02,pi/2-.02));a=random.uniform(0,2*pi);r=random.uniform(.5,1.7)*(1+K)/2
    Q,S=sq(r*cos(a),r*sin(a),K,random.uniform(.02,pi/2-.02))
    if P.intersection(Q).area>eps:continue
    n+=1;fT=[i for i in range(4) if T[i].intersection(Q).area<eps];fS=[i for i in range(4) if S[i].intersection(P).area<eps]
    assert len(fT)>=3 and len(fS)>=3
    o=[(i,j) for i in fT for j in fS if T[i].intersection(S[j]).area>1e-7]
    if o:
        ov+=1;assert len(o)==1 and (o[0][0]-o[0][1])%4==2 and len(fT)==len(fS)==4,(o,fT,fS)
print(n,'pairs of disjoint squares,',ov,'with overlapping free triangles: always one opposite pair, and then all corners are free')
