"""All ways nine upright squares can sit on the 3x3 grid points when the copy Q of P meets mp vertical and mq horizontal lines (1 or 2).
Conditions: sum m >= 10-mp, sum m' >= 10-mq. Codes: 1,2,4,3,6 = set of lines met, 8+l = no line met, between line l-1 and line l."""
import itertools,sys
from collections import Counter
R=[1,2,4,3,6];S1=[1,2,4]
def cnt(q):return 0 if q>=8 else bin(q).count('1')
def rotc(q):return 8+3-(q-8) if q>=8 else sum(1<<(2-b) for b in range(3) if q>>b&1)
def rot(s):return (rotc(s[1]),s[0])
RECT=[(c,r) for c in R for r in R]
def pts(s):return frozenset((i,j) for i in range(3) for j in range(3) if s[0]>>i&1 and s[1]>>j&1)
def covers(cmin):
    P=[(i,j) for i in range(3) for j in range(3)]
    def rec(k,used,cur,miss):
        if k==9:yield list(cur);return
        p=P[k]
        if p in used:yield from rec(k+1,used,cur,miss);return
        if miss<9-cmin:yield from rec(k+1,used,cur,miss+1)
        for s in RECT:
            q=pts(s)
            if min(q)==p and not(q&used):
                # points of q earlier than p cannot occur as min(q)==p; skipped points must stay uncovered
                yield from rec(k+1,used|q,cur+[s],miss)
    yield from rec(0,frozenset(),[],0)
def chains_ok(S):
    # squares met by a common line are pairwise disjoint in the other direction
    L=[frozenset(n for n,s in enumerate(S) if s[a]<8 and s[a]>>i&1) for a in range(2) for i in range(3)]
    if max(map(len,L))>4:return False
    F=[l for l in L if len(l)==4]
    return all(a&b for a,b in itertools.combinations(F,2))
def gaps_ok(S):
    # a square in gap l of a line cannot sit inside a square that meets this line and both neighbouring lines
    for s in S:
        for a in range(2):
            if s[a]>=8 and s[1-a]<8:
                l=s[a]-8
                if 0<l<3 and any(t[1-a]<8 and t[1-a]&s[1-a] and t[a]<8 and t[a]>>(l-1)&1 and t[a]>>l&1 for t in S):return False
    return True
def types(mp,mq):
    zp=(mp-1)*(mq-1);out={}
    Z0=[(c,8+l) for c in S1 for l in range(4)]+[(8+l,r) for r in S1 for l in range(4)]
    Z00=[(8+a,8+b) for a in range(4) for b in range(4)]
    for T in covers(10-mp*mq+zp):
        c=sum(cnt(a)*cnt(b) for a,b in T);z=sum((cnt(a)-1)*(cnt(b)-1) for a,b in T);sl=c+mp*mq-zp-z-10
        if sl<0 or len(T)>9:continue
        sm=sum(cnt(a) for a,b in T);sn=sum(cnt(b) for a,b in T);k=9-len(T)
        for n0 in range(0,min(k,sl)+1):           # squares without any line cost 1 each
            for n1 in range(0,k-n0+1):            # type (1,0)
                n2=k-n0-n1
                if sm+n1<10-mp or sn+n2<10-mq:continue
                for A in itertools.combinations_with_replacement(Z0[:12],n1):
                    if n1 and not chains_ok(T+list(A)):continue
                    if not gaps_ok(T+list(A)):continue
                    for C in itertools.combinations_with_replacement(Z0[12:],n2):
                        S=T+list(A)+list(C)
                        if not chains_ok(S) or not gaps_ok(S):continue
                        for O in itertools.combinations_with_replacement(Z00,n0):
                            yield S+list(O)
def write(mp,mq,name):
    """One line per case; cases that differ by a rotation of 90 degrees (180 if mp != mq) are listed once."""
    PC={1:[1,2,4],2:[3,6]};n=0;f=open(name,'w');step=1 if mp==mq else 2
    ends=lambda q:'%d %d'%(min(b for b in range(3) if q>>b&1),max(b for b in range(3) if q>>b&1))
    for S in types(mp,mq):
        if all(cnt(a)==1==cnt(b) for a,b in S):continue      # the 3x3 table, Theorem 21
        o=[tuple(sorted(S))];s=S
        for k in range(3):
            s=[rot(x) for x in s]
            if (k+1)%step==0:o.append(tuple(sorted(s)))
        m=min(o)
        if o[0]!=m:continue                                  # a rotated copy is listed
        t=' '.join('%d %d'%x for x in S)
        for a in PC[mp]:
            for b in PC[mq]:f.write('%s %s %s\n'%(t,ends(a),ends(b)));n+=1
    print(mp,mq,n,flush=True)
if __name__=='__main__':write(int(sys.argv[1]),int(sys.argv[2]),sys.argv[3])
