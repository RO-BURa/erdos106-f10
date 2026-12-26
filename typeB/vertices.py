"""Vertices of a face: implied equalities are eliminated first (exact), then double description in the reduced space."""
import numpy as np,time,sys,collections
from fractions import Fraction as Fr
from ppl import Variable,C_Polyhedron,Constraint_System,Linear_Expression
import sympy
def reduce_eq(E,n3):
    """E: integer rows (a|b), a x = b. returns free variables and x = M y + q (Fractions)"""
    M=[[Fr(int(v)) for v in r] for r in E];piv=[];r=0
    for c in range(n3-1,-1,-1):
        p=next((i for i in range(r,len(M)) if M[i][c]!=0),None)
        if p is None:continue
        M[r],M[p]=M[p],M[r];f=M[r][c];M[r]=[v/f for v in M[r]]
        for i in range(len(M)):
            if i!=r and M[i][c]!=0:g=M[i][c];M[i]=[a-g*b for a,b in zip(M[i],M[r])]
        piv.append(c);r+=1
    free=[c for c in range(n3) if c not in piv];S=[[Fr(0)]*len(free) for _ in range(n3)];q=[Fr(0)]*n3
    for t,c in enumerate(free):S[c][t]=Fr(1)
    for i,c in enumerate(piv):
        q[c]=M[i][n3]
        for t,f in enumerate(free):S[c][t]=-M[i][f]
    return S,q
def vertices(I,E,n3):
    """I: rows (a|b) a x<=b integers, E equalities (all implied ones)"""
    S,q=reduce_eq(E,n3);m=len(S[0]);rows=set()
    for r in I:
        co=[sum((r[c]*S[c][t] for c in range(n3) if r[c]),Fr(0)) for t in range(m)];b=Fr(int(r[n3]))-sum((r[c]*q[c] for c in range(n3) if r[c]),Fr(0))
        if all(v==0 for v in co):
            assert b>=0;continue
        L=1
        for v in co+[b]:L=L*v.denominator//np.gcd(L,v.denominator)
        w=[int(v*L) for v in co+[b]];g=0
        for v in w:g=int(np.gcd(g,v))
        rows.add(tuple(v//g for v in w))
    if m==0:return m,[[float(v) for v in q]]
    X=[Variable(t) for t in range(m)];cs=Constraint_System()
    for w in sorted(rows):cs.insert(Linear_Expression([-v for v in w[:-1]],w[-1])>=0)
    P=C_Polyhedron(cs);out=[]
    for g in P.minimized_generators():
        assert g.is_point();d=int(g.divisor());y=[Fr(int(v),d) for v in g.coefficients()];y+=[Fr(0)]*(m-len(y))
        out.append([float(sum((S[c][t]*y[t] for t in range(m) if S[c][t]),q[c])) for c in range(n3)])
    return m,out
