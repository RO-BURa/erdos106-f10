"""Theorem 34 on the packing of 17 squares in ../small/seventeen.py (total above 4, k = 4).
Prints the vertical and horizontal lines that count at least 5 squares. Exact fractions."""
import sys,os
from fractions import Fraction as F
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','small'))
from seventeen import SQ,p,cx,cy,c,s
u=c+s; q=p/(u+1); w=p*u/2-c*s*q      # half the length of the interval of counted lines
assert 2*w==p                        # formula (17)
def lines(A,centre):
    I=[(a,a+d,d) for a,d in A]+[(centre-w,centre+w,q)]
    assert sum(b-a for a,b,_ in I)>4
    E=sorted({z for a,b,_ in I for z in(a,b)})
    out=[]
    for l,r in zip(E,E[1:]):
        H=[(d,i==len(A)) for i,(a,b,d) in enumerate(I) if a<=l and r<=b]
        if len(H)>4:
            S=sum(d for d,_ in H); assert S<=1
            out.append((float(l),float(r),len(H),any(t for _,t in H),float(S)))
    assert out
    return out
if __name__=='__main__':
    for name,o in(('vertical',lines([(x,d) for x,y,d in SQ],cx)),('horizontal',lines([(y,d) for x,y,d in SQ],cy))):
        for l,r,n,t,S in o:print(name,'lines from %.6f to %.6f count %d squares, tilted one included: %s, reduced sides add up to %.6f'%(l,r,n,t,S))
