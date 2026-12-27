"""Upright layouts with total G_n(x) for n <= 5 in a rectangle of length x and width 1 (Theorem 57). Exact fractions."""
from fractions import Fraction as F
def G(n,x):
    if n==1:return F(1)
    if n==2:return min(x,F(2))
    if n==3:return x+F(1,2) if x<=F(3,2) else max(F(2),min(x,F(3)))
    if n==4:
        if x<=F(4,3):return F(2)
        if x<=F(5,3):return x+F(2,3)
        if x<=2:return (x+3)/2
        if x<=F(5,2):return x+F(1,2)
        return max(F(3),min(x,F(4)))
    if x<=F(6,5):return 2*x
    if x<=F(3,2):return 2+x/3
    if x<=2:return x+1
    return 1+G(4,x-1)
def col(x,y,s,m):return [(x,y+i*s,s) for i in range(m)]      # m squares of side s above each other
def layout(n,x):                                             # squares (left, bottom, side), sides may be 0
    h=F(1,2);t=F(1,3)
    if n==1:return [(0,0,F(1))]
    if n==2:return [(0,0,F(1)),(1,0,min(x,F(2))-1)]
    if n==3:
        if x<=F(3,2):return col(0,0,h,2)+[(h,0,x-h)]
        return [(0,0,F(1))]+[(1+i,0,d) for i,d in ((0,min(x-1,F(1))),(1,min(max(x-2,F(0)),F(1))))] if x>=2 else [(0,0,F(1))]+[(1,0,h),(1,h,h)]
    if n==4:
        if x<=F(4,3):return col(0,0,h,2)+col(h,0,h,2)
        if x<=F(5,3):return [(0,0,2*t),(0,2*t,t),(t,2*t,t),(2*t,0,x-2*t)]
    if n==5:
        if x<=F(6,5):return [(i*x/2,0,x/2) for i in(0,1)]+[(i*x/3,x/2,x/3) for i in(0,1,2)]
        if x<=F(3,2):return [(i*(1-x/3),0,1-x/3) for i in(0,1)]+[(i*x/3,1-x/3,x/3) for i in(0,1,2)]
        if x<=2:return col(0,0,h,2)+col(h,0,h,2)+[(1,0,x-1)]
    y=x-1                                                    # one unit square and n-1 squares in what is left
    if y>=1:return [(0,0,F(1))]+[(a+1,b,s) for a,b,s in layout(n-1,y)]
    return [(0,0,F(1))]+[(1+b*y,a*y,s*y) for a,b,s in layout(n-1,1/y)]
if __name__=="__main__":
    cnt=0
    for n in range(1,6):
        for i in range(840,840*6+1,7):
            x=F(i,840);L=layout(n,x);assert len(L)==n and sum(s for _,_,s in L)==G(n,x),(n,x,sum(s for _,_,s in L),G(n,x))
            for j,(a,b,s) in enumerate(L):
                assert s>=0 and a>=0 and b>=0 and a+s<=x and b+s<=1,(n,x)
                for c,d,e in L[:j]:assert a+s<=c or c+e<=a or b+s<=d or d+e<=b,(n,x)
            cnt+=1
    print('layouts checked:',cnt,'all with total G_n(x)')
