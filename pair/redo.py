"""after the main queue: jobs with BAD are cut into 4 boxes, again and again, until all are done"""
import re,os,sys
def boxes(): 
    D={}
    for f in ('log_main.txt','log_rest.txt'):
        if os.path.exists(f):
            for l in open(f):
                j,r=l[4:].split(' => ',1);D[j]=('done' in r.split('Qcodes')[0]) and 'BAD' not in r
    return D
D=boxes();out=[]
for j,ok in D.items():
    if ok:continue
    p=j.split();o=[i for i,z in enumerate(p) if z.startswith('./box')][0];p=p[o:];a,b,c,d=map(float,p[1:5]);x=(a+b)/2;y=(c+d)/2;kids=[]
    for u in((a,x),(x,b)):
        for v in((c,y),(y,d)):kids.append(' '.join(['env','SOFT=.02','./boxS']+['%.6g'%z for z in u+v]+p[5:]))
    for q in kids:
        if q not in D:out.append(q)
open('jobs_rest.txt','w').write('\n'.join(out));print(len(D),'jobs, not done',sum(not v for v in D.values()),'new',len(out))
