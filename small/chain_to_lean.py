# Writes F10/Chain/C*.lean from the certificates of Lemma 22. Usage: python3 chain_to_lean.py OUTPUT_FOLDER
import json,gzip,sys
from fractions import Fraction as F
from math import lcm
Z=json.load(gzip.open('certificates/chain.json.gz','rt'));out=sys.argv[1]+'/'
def row(i,order,ended,con,pos):
    if i<18:return '.%s %d'%(('hi','lo')[i%2],i//2)
    if i<21:return '.ch %d'%(i-18)
    if i<25:return '.srt %d'%(i-21+4)
    if i<34:return '.all8 %d'%(i-25)
    if i==34:return '.five'
    i-=35
    if i<8:return '.ord %d %d'%(order[i],order[i+1])
    i-=8
    if i<len(ended):return '.en %d'%i
    f=order[i-len(ended)];ws={}
    for k,(a,e) in enumerate(con):
        if pos[a]<pos[f]<=pos[e] and a not in ws:ws[a]=k
    return '.ld %d [%s]'%(f,', '.join('(%d, %d)'%w for w in ws.items()))
def tree(L,order,pos,dep=0):
    if len(L)==1 and len(L[0][0])==dep:
        ch,y=L[0];en=[(a,e) for a,e,k in ch if k==0];con=[(a,e) for a,e,k in ch if k==1];y={int(i):F(v) for i,v in y.items()};D=lcm(*[v.denominator for v in y.values()])
        return '.leaf %d [%s]'%(D,', '.join('(%d, %s)'%(v*D,row(i,order,en,con,pos)) for i,v in y.items()))
    a,e=L[0][0][dep][:2];p=[[l for l in L if l[0][dep][2]==k] for k in(0,1)]
    return '.node %d %d\n (%s)\n (%s)'%(a,e,tree(p[0],order,pos,dep+1),tree(p[1],order,pos,dep+1))
items=[]
for order,L in Z:
    pos={i:p for p,i in enumerate(order)};r=[sum(1 for j in range(4,9) if pos[j]<pos[i]) for i in range(4)];items.append((r,tree(L,order,pos),len(L)))
files=[];cur=[];n=0
for it in items:
    cur.append(it);n+=it[2]
    if n>700:files.append(cur);cur=[];n=0
if cur:files.append(cur)
for k,c in enumerate(files):
    with open(out+'C%d.lean'%k,'w') as f:
        f.write('/- Generated from small/certificates/chain.json.gz. Checked by the kernel. -/\nimport F10.ChainCheck\nnamespace F10.Chain\n')
        for r,t,_ in c:
            m=''.join(map(str,r));f.write('\ntheorem c%s : ∃ t, check %s t [] [] = true := ⟨\n%s, by decide +kernel⟩\n'%(m,r,t))
        f.write('end F10.Chain\n')
print(len(files),[sum(i[2] for i in c) for c in files])
