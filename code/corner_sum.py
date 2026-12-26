"""Theorem 38: the inequalities in two variables (size r = K/e, tilt t) for all corners of all boxes together.
Every rectangle of the grid is bounded with monotone terms, so the check covers all points, not only the grid points.
Rounding errors are far below the printed margins."""
import numpy as np
from math import pi,sqrt
def check(N,C,e,mu,rmax,n=1500):
    th=1/N;nu=(N-1)/N;A=9-18*e+10*e*e;g=(C*(2*e+mu)-A)/N;om=5-N
    R=np.linspace(0,rmax,n+1);T=np.linspace(0,pi/4,n+1);r0,r1=R[:-1,None],R[1:,None]
    s0,s1,c1,c0=np.sin(T[:-1]),np.sin(T[1:]),np.cos(T[:-1]),np.cos(T[1:])      # s in [s0,s1], c in [c0,c1]
    u1=np.sin(T[1:])+np.cos(T[1:]);m0=s0*np.cos(T[:-1])                         # u and s*c increase up to 45 degrees
    dist=np.where((r0<=1)&(r1>=1),0,np.minimum(abs(r0-1),abs(r1-1)))
    base=mu*nu*r1*e*(1-1/u1)-(dist*e)**2-g
    L=0;D=0;ex=0;ind=9
    for x0,x1,y0,y1 in((s0,s1,c0,c1),(c0,c1,s0,s1)):
        a0,a1,b0,b1=r0*x0,r1*x1,r0*y0,r1*y1
        L=L+2/(b1+np.sqrt(b1*b1+a1*b1/th))                                       # both parts positive only if L < 1
        q=np.divide(b1,a0,out=np.full(a0.shape,1e9),where=a0>0) if a0.shape==b1.shape else b1/np.maximum(a0,1e-9)
        D=D+th*np.maximum(0,2-b1)**2/(4*(th*q+1))
        num=np.maximum(0,8*th*b1+a1*b1-12*th);ex=np.maximum(ex,num/(4*(4*th*b0/np.maximum(a1,1e-12)+3)))
        ind=np.minimum(ind,(8*th*th*b0*np.maximum(0,2-b1)+np.minimum(0,a1*np.minimum(0,12*th-2*th*b1**2-a1*b1-4*th*b1))).min())
    c2=np.where(ex>0,base-om*e*e*(r0*r0*m0/4-ex),-9).max();c4=(base-om*e*e*D).max()
    return dict(N=N,total=round(3+C/3,5),min_L=round(float(L.min()),4),several=float(ind),case2=round(float(c2),4),case4=round(float(c4),4))
def inner(N,rmax,n=1500):
    """largest gain above a square of side at least 1/2 (units of e) that lies inside the corner triangle"""
    th=1/N;R=np.linspace(1.4,rmax,n+1);T=np.linspace(0,pi/2,n+1);r0,r1=R[:-1,None],R[1:,None];s0,s1,c1,c0=np.sin(T[:-1]),np.sin(T[1:]),np.cos(T[:-1]),np.cos(T[1:]);c0=np.maximum(c0,1e-9)
    a1,b1=r1*s1,r1*c1;k0=s0/c1;al=np.maximum(0,a1*(1-.5/b1));f=(al+2*th)**2/(4*(th+k0))-th
    return float(np.where(a1*b1/(a1+b1)>=.5,f,-9).max())
def quarter(N,r,n=1500):
    """smallest value of D/(ab/4) for sizes up to r*e: at least 1 means that one corner keeps a quarter of ab"""
    th=1/N;T=np.linspace(0,pi/4,n+1);best=9
    R=np.linspace(.6,r,n+1);r0,r1=R[:-1,None],R[1:,None];s0,s1,c1,c0=np.sin(T[:-1]),np.sin(T[1:]),np.cos(T[:-1]),np.cos(T[1:]);D=0
    for x0,x1,y0,y1 in((s0,s1,c0,c1),(c0,c1,s0,s1)):D=D+th*np.maximum(0,2-r1*y1)**2/(4*(th*r1*y1/np.maximum(r0*x0,1e-9)+1))
    return float((D/(r1*r1*s1*np.cos(T[1:])/4)).min())
if __name__=='__main__':
    for a in((2,.2310,.94,3.25,sqrt(2)),(3,.3265,.94,1.25,1.5855),(4,.4035,.945,.5,1.4205)):
        v=check(*a);print(v);assert v['min_L']>1 and v['several']>=0 and v['case2']<0 and v['case4']<0
    v=inner(3,1.5855);print('N = 3, gain above an inner square at most',round(v,4));assert v<.05
    v=inner(4,1.4205);print('N = 4, the same',round(v,4));assert v<0
    v=quarter(2,1.26);print('N = 2, quarter rule up to 1.26:',round(v,4));assert v>1
    z=np.linspace(0,1.3,400001)[1:];w=.231;f=(z+w-.94)**2+.375*w*(2*z+5*w+4*w*w/z+w**3/z**2);print('N = 2, smallest h',round(float(f.min()),4))
    print('all inequalities hold')
