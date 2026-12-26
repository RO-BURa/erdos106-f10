"""Theorem 37: write the lists of cases, run grid.cpp on all of them, write log.txt. Usage: python3 run.py [processes]. About three hours on one core.
The run is finished if the last line of log.txt says PROVED."""
import subprocess,os,sys
from concurrent.futures import ThreadPoolExecutor
import cases
W='work';N=int(sys.argv[1]) if len(sys.argv)>1 else os.cpu_count();CH=300000
IV=[('0','0.0625'),('0.0625','0.4'),('0.4','1')];LISTS=[(1,1,('0.5','1.8')),(2,1,('0.9','1.8')),(2,2,('0.9','1.8'))]
os.makedirs(W,exist_ok=True);subprocess.run(['g++','-O3','-march=native','-o',W+'/grid','grid.cpp'],check=True)
jobs=[];want=0
for a,b,K in LISTS:
    f=f'{W}/{a}{b}.txt';cases.write(a,b,f);n=0;o=None;names=[]
    for l in open(f):
        if n%CH==0:
            names.append(f'{f}.{n//CH:03d}');o=open(names[-1],'w')
        o.write(l);n+=1
    o.close();want+=n*len(IV);jobs+=[(g,iv,K) for g in names for iv in IV]
def job(j):
    g,iv,K=j
    return os.path.basename(g)+' '+subprocess.run([W+'/grid',*iv,*K,'20'],stdin=open(g),capture_output=True,text=True).stdout.strip().split('\n')[-1]
with ThreadPoolExecutor(N) as e,open('log.txt','w') as log:
    got=0;bad=0
    for r in e.map(job,jobs):
        log.write(r+'\n');log.flush();t=r.split();got+=int(t[t.index('types,')-1]);bad+=int(t[t.index('not')-1])
    log.write(f'cases times intervals: {got} of {want}, not done: {bad}: {"PROVED" if got==want and bad==0 else "NOT PROVED"}\n')
