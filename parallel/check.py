"""Cross-check of Theorem 52 (not part of the proof): linear programs for ten parallel squares against the bound by hand; k = 3, units 1/3."""
import sys
from lp import *
from dual import solve,T1,T2,T3
import numpy as np
def hand(t):
    c,s=np.cos(t),np.sin(t);h=np.tan(t/2);return (15/c+6/(1+c+s)-3*np.tan(t)*h)/2,(12/c+12/(1+c+s))/2
bad=0
for t in np.radians(np.linspace(.05,11.5,40)):
    A,B=hand(t);v=[solve(S,t,False) for S in(T1,T2,T3)]
    if max(v[:2])>A+1e-9 or v[2]>B+1e-9 or max(A,B)>9:bad+=1
print('violations',bad,' at 11.5 deg: bounds %.5f %.5f'%hand(np.radians(11.5)),' linear programs',np.round(v,4))
R=np.random.default_rng(3);mx=[0,0,0]                          # chords and lattice points in the turned container
for _ in range(20000):
    t=np.radians(R.uniform(.01,11.5));c,s=np.cos(t),np.sin(t);a,b=R.random(2);tot=[];
    def chord(x):                                             # vertical chord of the container at x in [-3s,3c]
        lo=max(x*np.tan(t),-x/np.tan(t));hi=min(3/c+x*np.tan(t),(3-x*c)/s);return max(0,hi-lo)
    def hor(y):lo=max(-y*np.tan(t),(y*c-3)/s);hi=min(y/np.tan(t),(3-y*s)/c);return max(0,hi-lo)
    X=[a+i for i in range(-2,5) if -3*s<a+i<3*c];Y=[b+j for j in range(-1,6) if 0<b+j<3*(c+s)]
    n=sum(0<=x*c+y*s<=3 and 0<=-x*s+y*c<=3 for x in X for y in Y)
    L=sum(map(chord,X))+sum(map(hor,Y))
    if n>=10:
        q=(len(X)==4)+(len(Y)==4);f=15/c+6/(1+c+s) if q==1 else 12/c+12/(1+c+s)
        mx[0]+=1;mx[1]=max(mx[1],L-f);mx[2]=max(mx[2],n if q==1 else 0)
print('offsets with ten points',mx[0],' chord sum - formula at most %.1e'%mx[1],' most points with 3 and 4 lines',mx[2])
