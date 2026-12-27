"""job queue with resume: python3 drive.py jobs.txt log.txt worker workers"""
import sys,subprocess,os,time,fcntl
jobs=[l.strip() for l in open(sys.argv[1]) if l.strip()];log=sys.argv[2];lk=log+'.lock'
def done():
    d=set()
    if os.path.exists(log):
        for l in open(log):
            if l.startswith('JOB '):d.add(l[4:].split(' => ')[0])
    return d
run=log+'.run';os.makedirs(run,exist_ok=True)
while 1:
    with open(lk,'w') as f:
        fcntl.flock(f,fcntl.LOCK_EX);d=done();j=None
        for q in jobs:
            m=run+'/'+q.replace(' ','_').replace('/','')
            if q in d:continue
            if os.path.exists(m):
                try:os.kill(int(open(m).read()),0);continue
                except Exception:pass
            j=q;open(m,'w').write(str(os.getpid()));break
    if j is None:break
    r=subprocess.run(j.split(),capture_output=True,text=True).stdout.strip().split('\n');bad=[x for x in r if 'PACKING' in x or 'too small' in x]
    with open(lk,'w') as f:
        fcntl.flock(f,fcntl.LOCK_EX);open(log,'a').write('JOB '+j+' => '+r[-1]+(' BAD '+bad[0][:300] if bad else '')+'\n')
