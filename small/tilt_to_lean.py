# Writes Data, S*, M* for F10/Tilt from the certificates of the linear problem. Needs python-flint. Usage: python3 tilt_to_lean.py OUTPUT_FOLDER
import json,gzip,os,sys
from math import gcd,lcm
from certify import system,fmpq,fmpq_poly,P0
from cert2 import nn
out=sys.argv[1]+'/';os.makedirs(out,exist_ok=True)
ints=lambda p:[int(v.p) for v in p.coeffs()]
def lp(p):return '['+', '.join(map(str,p))+']'
def row(r):
    d,h=r
    for p in list(d.values())+[h]:assert all(v.q==1 for v in p.coeffs())
    return '⟨[%s], %s⟩'%(', '.join('(%s, %d)'%(lp(ints(v)),a) for a,v in sorted(d.items()) if v!=P0(0)),lp(ints(h)))
fr=lambda s:tuple(map(int,(s.split('/')+['1'])[:2]))
Q=lambda s:fmpq(*fr(s))
def cert(c,rows,idx,a,b,g):
    D=fmpq_poly(c['D']);N=[fmpq_poly(p) for p in c['N']];V=-D
    for r,p in zip(c['rows'],N):V-=rows(r)[1]*p
    o=[];
    for p in N+[V]:
        if nn(p,a,b):o.append((False,p))
        else:
            h=p//g;assert h*g==p and nn(h,a,b);o.append((True,h))
    L=1
    for _,p in o:
        for v in p.coeffs():L=lcm(L,int(v.q))
    D=D*L;o=[(f,p*L) for f,p in o];G=0
    for p in [D]+[p for _,p in o]:
        for v in p.coeffs():G=gcd(G,int(v.p))
    D=D/G;o=[(f,p/G) for f,p in o]
    ps=[];ms=[]
    for r,(f,p) in zip(c['rows'],o[:-1]):
        k=(f,tuple(ints(p)))
        if k not in ps:ps.append(k)
        ms.append((idx(r),ps.index(k)))
    st.append(max(len(str(abs(v))) for v in ints(D)+[v for _,p in ps for v in p]))
    t=lambda f,p:'(%s, %s)'%('true' if f else 'false',lp(p))
    return '.cert %s [%s] [%s] %s'%(lp(ints(D)),', '.join(t(*k) for k in ps),', '.join('(%d, %d)'%m for m in ms),t(o[-1][0],ints(o[-1][1])))
def pieces(P,rows,idx):
    if len(P)==1:
        p=P[0];a,b=Q(p['a']),Q(p['b'])
        if 'g' not in p:return cert(p['c'][0],rows,idx,a,b,None)
        g=fmpq_poly(p['g']);return '.sgn %s (%s) (%s)'%(lp(p['g']),cert(p['c'][0],rows,idx,a,b,g),cert(p['c'][1],rows,idx,a,b,-g))
    m=len(P)//2;x=fr(P[m]['a']);return '.cut %d %d (%s) (%s)'%(x[0],x[1],pieces(P[:m],rows,idx),pieces(P[m:],rows,idx))
st=[]
def tree(L,dep,base,alts,k):
    """L: leaves with ch as ordered lists; k: number of alternatives already fixed in front"""
    if len(L)==1 and len(L[0]['ch'])==dep:
        ch=[tuple(x) for x in L[0]['ch']];pos={i:n for n,(i,_) in enumerate(ch)};cd=dict(ch)
        rows=lambda r:base[r] if isinstance(r,int) else alts[r[0]][r[1]]
        def idx(r):
            if isinstance(r,int):return r
            assert cd[r[0]]==r[1];return len(base)+pos[r[0]]
        return '.leaf (%s)'%pieces(sorted(L[0]['p'],key=lambda p:float(fr(p['a'])[0])/fr(p['a'])[1]),rows,idx)
    i=L[0]['ch'][dep][0];n=len(alts[i]);assert all(l['ch'][dep][0]==i for l in L)
    r='.node%d %d %s'%(n,i,' '.join('(%s)'%tree([l for l in L if l['ch'][dep][1]==j],dep+1,base,alts,k) for j in range(n)))
    return r
items=[];names=[]
def emit(L,dep,base,alts,rows,name):
    s=tree(L,dep,base,alts,dep)
    if len(s)<9000 or len(L)==1:items.append('theorem %s : OK (%s) := ⟨%s, by decide +kernel⟩\n'%(name,rows,s));return
    i=L[0]['ch'][dep][0];n=len(alts[i]);ns=[]
    for j in range(n):
        names.append(1);ns.append('c%d'%len(names));emit([l for l in L if l['ch'][dep][1]==j],dep+1,base,alts,rows+' ++ pick %d %d'%(i,j),ns[-1])
    items.append('theorem %s : OK (%s) := ok%d %d (by decide) %s\n'%(name,rows,n,i,' '.join(ns)))
H='import F10.TiltCheck\nset_option maxRecDepth 100000\nnamespace F10.Tilt\n'
dat='/- The linear problem at the crossings (0,0), (0,1), (0,2), (1,1): conditions that always hold, and alternatives. Generated. -/\n'+H+'def QM : ℕ × ℕ := (29, 70)\n'
nl=0
for r,c in((0,0),(0,1),(0,2),(1,1)):
    base,alts,np_=system(r,c);dat+='def base%d%d : List Row := [\n%s]\ndef alts%d%d : List (List Row) := [\n%s]\n'%(r,c,',\n'.join(map(row,base)),r,c,',\n'.join('['+',\n'.join(map(row,a))+']' for a in alts))
    O=json.load(gzip.open('certificates/tree_%d%d.json.gz'%(r,c),'rt'))
    if np_<4:
        L=[l for _,l_ in O for l in l_]
        open(out+'S%d%d.lean'%(r,c),'w').write('import F10.Tilt.Data\n'+H+'theorem s%d%d : ∃ t, checkT alts%d%d QM t base%d%d = true := ⟨%s, by decide +kernel⟩\nend F10.Tilt\n'%(r,c,r,c,r,c,tree(L,0,base,alts,0)))
    else:
        for T,L in O:emit(L,4,base,alts,'start %d %d %d %d'%tuple(T),'m%d%d%d%d'%tuple(T))
        dat+='def pick (i j : ℕ) : List Row := match (alts11.getD i [])[j]? with | some r => [r] | none => []\ndef start (a b c d : ℕ) : List Row := base11 ++ pick 0 a ++ pick 1 b ++ pick 2 c ++ pick 3 d\n'
        files=[[]];w=0
        for t in items:
            if files[-1] and w+len(t)>60000:files.append([]);w=0
            files[-1].append(t);w+=len(t)
        for n,F_ in enumerate(files):
            open(out+'M%d.lean'%n,'w').write('import F10.Tilt.%s\n'%('M%d'%(n-1) if n else 'Split')+H+''.join(F_)+'end F10.Tilt\n')
        nl=len(files)
open(out+'Data.lean','w').write(dat+'end F10.Tilt\n')
print('files',nl,'max digits',max(st),'certs',len(st),'median digits',sorted(st)[len(st)//2])
