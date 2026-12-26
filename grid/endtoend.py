# end to end: random packings with nine upright squares and one tilted one. With the claim "total <= (true total) - 0.001" the program must not succeed.
import random,subprocess,math,sys
random.seed(int(sys.argv[1]));N=int(sys.argv[2]);ok=0
def pack():
    while True:
        tau=random.choice([random.uniform(.005,.06),random.uniform(.06,1)]);c=1/math.sqrt(1+tau*tau);s=tau*c;u=c+s
        K=random.uniform(.5,1.6);px=random.uniform(0,3-K*u) if K*u<3 else 0;py=random.uniform(0,3-K*u);cx=px+K*u/2;cy=py+K*u/2;S=[]
        for _ in range(6000):
            d=random.uniform(.05,1.4)*random.choice([.4,1]);a=random.uniform(0,3-d);b=random.uniform(0,3-d)
            if any(not(a+d<=X or X+D<=a or b+d<=Y or Y+D<=b) for X,Y,D in S):continue
            q=[(a-cx,b-cy),(a+d-cx,b-cy),(a-cx,b+d-cy),(a+d-cx,b+d-cy)]
            if a+d<=px or a>=px+K*u or b+d<=py or b>=py+K*u or any(min(x*n[0]+y*n[1] for x,y in q)>=K/2 for n in((c,s),(-c,-s),(-s,c),(s,-c))):S.append((a,b,d))
            if len(S)==9:return tau,K,cx,cy,S
def code(l,h,o):
    m=[i for i in range(3) if l<o+i<h]
    return sum(1<<i for i in m) if m else 8+sum(o+i<=l for i in range(3))
n=0
while n<N:
    tau,K,cx,cy,S=pack();A,B=random.random(),random.random();T=K+sum(d for *_,d in S)
    t=[(code(a,a+d,A),code(b,b+d,B)) for a,b,d in S]
    qx=[i for i in range(3) if cx-K/2<A+i<cx+K/2];qy=[i for i in range(3) if cy-K/2<B+i<cy+K/2]
    if not qx or not qy or any(x==7 or y==7 for x,y in t):continue
    line=' '.join('%d %d'%x for x in t)+' %d %d %d %d\n'%(qx[0],qx[-1],qy[0],qy[-1])
    iv=(tau*.999,tau*1.001)
    r=subprocess.run(['work/grid',*map(repr,iv),repr(K*.999),repr(K*1.001),'5',repr(T-.001)],input=line,capture_output=True,text=True).stdout
    assert ' 1 not done' in r,(line,r);n+=1
print(n,'random packings: the false claim was never "proved"')
