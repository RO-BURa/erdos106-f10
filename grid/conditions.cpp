// Take random disjoint packings with one tilted square, random grid offsets, and test that every condition of grid.cpp holds at the true point.
#define main main_unused
#include "grid.cpp"
#undef main
#include <map>
int main(){mt19937 g(5);auto U=[&](D a,D b){return a+(b-a)*(g()/4294967296.0);};long n=0,rows=0;D worst=-9;KA=0;KB=1.8;map<int,long> cnt;
 for(int it=0;it<400000;it++){D tau=U(0,1)<.3?U(0,.06):U(0,1);D K=U(.05,1.79);D c=1/sqrt(1+tau*tau),s=tau*c,u=c+s;if(K*u>3)continue;D px=U(0,3-K*u),py=U(0,3-K*u);D x[NV];memset(x,0,sizeof x);x[PX]=px;x[PY]=py;x[PK]=K*c;x[KK]=K;
  D cx=px+K*u/2,cy=py+K*u/2;auto sep=[&](D a,D b,D d,int k)->D{ // gap in the 8 directions, >=0: separated
   if(k==0)return px-a-d;if(k==1)return a-px-K*u;if(k==2)return py-b-d;if(k==3)return b-py-K*u;
   // sides of P: inner normals; corners LL,LR,UL,UR
   D nx=k==4?-s:k==5?s:k==6?-s:s,ny=0;(void)ny;static int q;q=k-4;D vx[4]={-c,s,-s,c},vy[4]={-s,-c,c,s}; // outward normals of the four sides near LL, LR, UL, UR for tilt t
   D mx=1e9;for(int p=0;p<4;p++){D X_=a+(p&1)*d-cx,Y_=b+(p>>1)*d-cy;mx=min(mx,X_*vx[q]+Y_*vy[q]);}return mx-K/2;};
  int m=0;for(int tr=0;tr<3000&&m<9;tr++){D d=U(0,1)<.5?U(.05,1):U(.4,1.6),a=U(0,3-d),b=U(0,3-d);bool ok=false;for(int k=0;k<8;k++)if(sep(a,b,d,k)>=0)ok=true;for(int j=0;j<m&&ok;j++)if(!(a+d<=x[X(j)]||x[X(j)]+x[W(j)]<=a||b+d<=x[Y(j)]||x[Y(j)]+x[W(j)]<=b))ok=false;if(ok){x[X(m)]=a;x[Y(m)]=b;x[W(m)]=d;m++;}}
  for(int j=m;j<9;j++){x[X(j)]=0;x[Y(j)]=0;x[W(j)]=0;} // fewer squares: empty ones, separation not tested
  D A=U(0,1),B=U(0,1);x[AA]=A;x[BB]=B;Iv I;if(tau<.0625)I={0,.0625};else if(tau<.4)I={.0625,.4};else I={.4,1};if(U(0,1)<.5){D w=(I.b-I.a)*U(.01,.3);D l=max(I.a,tau-w*U(0,1));I={tau<.0625?0:l,min(I.b,max(tau,l+w))};}
  auto chk=[&](const Con&c_,const char*nm){D v=ev(eval(c_,I,tau),x);rows++;cnt[c_.ty]++;worst=max(worst,v);if(v>1e-9){printf("VIOLATED %s ty %d k %d by %g tau %g K %g\n",nm,c_.ty,c_.k,v,tau,K);exit(1);}};
  // Q
  int g4[4]={9,-1,9,-1};for(int ax=0;ax<2;ax++){D l=(ax?cy:cx)-K/2,o=ax?B:A;for(int i=0;i<3;i++)if(l<o+i&&o+i<l+K){g4[2*ax]=min(g4[2*ax],i);g4[2*ax+1]=max(g4[2*ax+1],i);}}
  chk(mk(43),"w");chk(mk(44),"w");chk(mk(7),"wall");chk(mk(8),"wall");
  for(int ax=0;ax<2;ax++)if(g4[2*ax+1]>=0){Con q=mk(41,g4[2*ax],g4[2*ax+1],0,ax);chk(q,"Q");q.k=1;chk(q,"Q");q.k=2;if(g4[2*ax]>0)chk(q,"Q");q.k=3;if(g4[2*ax+1]<2)chk(q,"Q");}
  for(int l=0;l<3;l++)for(int ax=0;ax<2;ax++){int M=0;for(int i=0;i<m;i++){D p=x[ax?Y(i):X(i)],o=(ax?B:A)+l;if(p<o&&o<p+x[W(i)])M|=1<<i;}if(l>=g4[2*ax]&&l<=g4[2*ax+1])M|=512;chk(mk(42,0,0,0,M),"line");}
  for(int i=0;i<m;i++)for(int k=0;k<8;k++){D v=sep(x[X(i)],x[Y(i)],x[W(i)],k);D e=ev(eval(mk(1,i,0,k),I,tau),x);D sc=k<4?1:1/c; // e should be -v*sc
     if(fabs(e+v*sc)>1e-9){printf("SEPARATION k %d mismatch %g %g\n",k,e,-v*sc);exit(1);}if(k>=4&&v>=0){int q=k-4;D r=q==0||q==2?x[X(i)]+x[W(i)]-px:px+K*u-x[X(i)],h=q<2?x[Y(i)]+x[W(i)]-py:py+K*u-x[Y(i)];if(r>0&&h>0){D th=(q==0||q==3)?r:h;x[TH+i]=th/tau;chk(mk(20,i,0,q),"th");chk(ng(mk(20,i,0,q)),"th");chk(mk(21,i,0,q),"th");}}}
  n++;}
 printf("%ld packings, %ld conditions, largest value %.3g (must be <= 0)\n",n,rows,worst);for(auto&p:cnt)printf(" type %d: %ld\n",p.first,p.second);}
