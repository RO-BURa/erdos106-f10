"""Independent test that the lists of cases are complete: change listed cases at random, test the conditions of Theorem 37 directly, look the result up."""
import random,sys,itertools
from cases import rot
C=[1,2,4,3,6,8,9,10,11];n=lambda q:0 if q>=8 else bin(q).count('1')
def valid(S,mp,mq):
    pts=[(i,j) for a,b in S for i in range(3) for j in range(3) if a<8 and b<8 and a>>i&1 and b>>j&1]
    if len(set(pts))<len(pts):return False
    if any((n(a)==0 and n(b)==2) or (n(a)==2 and n(b)==0) for a,b in S):return False     # side < 1 and side >= 1
    if sum(n(a) for a,b in S)<10-mp or sum(n(b) for a,b in S)<10-mq:return False
    z=sum((n(a)-1)*(n(b)-1) for a,b in S)
    if len(pts)<11-mp-mq+z:return False
    if all(n(a)==1==n(b) for a,b in S):return False
    L=[{k for k,s in enumerate(S) if s[x]<8 and s[x]>>i&1} for x in(0,1) for i in range(3)]
    if any(len(l)>4 for l in L):return False
    F=[l for l in L if len(l)==4]
    if any(not a&b for a,b in itertools.combinations(F,2)):return False
    for x in(0,1):
        for s in S:
            if s[x] in(9,10) and s[1-x]<8:
                l=s[x]-8
                for t in S:
                    if t[1-x]<8 and t[1-x]&s[1-x] and t[x]==(1<<(l-1)|1<<l):return False
    return True
def canon(S,step):
    o=[tuple(sorted(S))];s=S
    for k in range(3):
        s=[rot(v) for v in s]
        if (k+1)%step==0:o.append(tuple(sorted(s)))
    return min(o)
def main(name,mp,mq,trials):
    step=1 if mp==mq else 2;P=set();H=set();smp=[];per=(3 if mp==1 else 2)*(3 if mq==1 else 2)
    for i,l in enumerate(open(name)):
        v=l.split()
        if i%per==0:
            S=[(int(v[2*k]),int(v[2*k+1])) for k in range(9)];H.add(hash(canon(S,step)))
            if random.random()<.02:smp.append(S)
    ok=new=0;random.seed(3)
    for S in random.sample(smp,min(2000,len(smp))):assert valid(S,mp,mq)
    while ok<trials:
        S=list(random.choice(smp))
        for _ in range(random.choice([1,2,2,3,3,4])):S[random.randrange(9)]=(random.choice(C),random.choice(C))
        if valid(S,mp,mq):
            ok+=1
            if hash(canon(S,step)) not in H:print('MISSING',S);return
            if S not in smp[:0]:new+=1
    print(name,len(H),'cases up to rotation,',ok,'random valid cases, all listed')
main(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]))
