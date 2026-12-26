// One tilted square P and nine upright squares in [0,3]^2 (units 1/3). Claim: total <= 9.
// Input: the cases of Theorem 36, one per line: for each upright square the vertical and the horizontal grid lines that it meets, and the
// lines that meet the copy Q of P. For each case: branch and bound over the separations and over tau = tan t.
// Every closed case has multipliers whose combination of the conditions gives total <= 9 on a whole interval of tau.
// This is checked with Bernstein coefficients and error bounds, and with exact fractions near tau = 0.
#include <cstdio>
#include <cmath>
#include <cstring>
#include <cstdlib>
#include <vector>
#include <algorithm>
#include <random>
#include <ctime>
using namespace std;typedef double D;
const int NV=42,MR=300,CB=1000;const D SAFE=1e-10;
static inline int X(int i){return 3*i;}static inline int Y(int i){return 3*i+1;}static inline int W(int i){return 3*i+2;}
const int PX=27,PY=28,PK=29,TH=30,AA=39,BB=40,KK=41; // corner of P's box, PK = K cos t, TH+i = thin depth of an entering square / tau, offsets a, b, side K
struct Row{D a[NV];D b;Row(){memset(a,0,sizeof a);b=0;}};
struct Con{short ty,i,j,k;bool neg;int mask;D e[11];}; // polynomial rows in tau
struct Iv{D a,b;};
D GOAL=9;D KA,KB;D UBV[NV];
static D wf(D t){return sqrt(1+t*t);}
static D dn_(D v){return floor(v*4096-1e-9)/4096;} // safe rounding to short binary fractions
static D wdn(D t){return t==0?1:wf(t)-1e-15;}
static D wlow(const Iv&I,D t){return I.b<=.11?1+floor((.5-I.b*I.b/8)*1048576-1e-6)/1048576*t*t:wdn(I.a);}
// upper bound of w on the interval, a polynomial of degree at most 2
static D chord(const Iv&I,D t){if(I.b<=.11)return 1+t*t/2;D wa=wf(I.a),wb=wf(I.b);return I.b>I.a?wa+(wb-wa)*(t-I.a)/(I.b-I.a):wa;}
// depths at corner q (0 LL,1 LR,2 UL,3 UR): add f*r, f*g to row
void addr(Row&w,int i,int q,D f,D t){if(q==0||q==2){w.a[X(i)]+=f;w.a[W(i)]+=f;w.a[PX]-=f;}else{w.a[PX]+=f;w.a[PK]+=f*(1+t);w.a[X(i)]-=f;}}
void addg(Row&w,int i,int q,D f,D t){if(q<2){w.a[Y(i)]+=f;w.a[W(i)]+=f;w.a[PY]-=f;}else{w.a[PY]+=f;w.a[PK]+=f*(1+t);w.a[Y(i)]-=f;}}
// lower bound on the interval of (1+t^2)/(1+t+w): a chord counted by a line is at least this times K'
static D qlow(const Iv&I){static D ca=-1,cb=-1,cv;if(ca==I.a&&cb==I.b)return cv;D m=1;int n=400;for(int i=0;i<=n;i++){D t=I.a+(I.b-I.a)*i/n;m=min(m,(1+t*t)/(1+t+wf(t)));}ca=I.a;cb=I.b;return cv=dn_(m-(I.b-I.a)/n);} // slope below 1 in absolute value
Row eval(const Con&c,const Iv&I,D t){Row r;switch(c.ty){
 case 0:{int a=c.k%2?c.j:c.i,b=c.k%2?c.i:c.j;if(c.k<2){r.a[X(a)]=1;r.a[W(a)]=1;r.a[X(b)]=-1;}else{r.a[Y(a)]=1;r.a[W(a)]=1;r.a[Y(b)]=-1;}break;}
 case 1:{int i=c.i,k=c.k;if(k<4){static const int Q[4]={0,1,0,2};if(k<2)addr(r,i,Q[k],1,t);else addg(r,i,Q[k],1,t);}else{int q=k-4;bool m=(q==0||q==3);addr(r,i,q,m?1:t,t);addg(r,i,q,m?t:1,t);r.a[PK]-=t;}break;}
 case 4:{r.a[X(c.i)]=r.a[W(c.i)]=1;r.b=3;break;}case 5:{r.a[Y(c.i)]=r.a[W(c.i)]=1;r.b=3;break;}
 case 7:{r.a[PX]=1;r.a[PK]=1+t;r.b=3;break;}case 8:{r.a[PY]=1;r.a[PK]=1+t;r.b=3;break;}
 case 9:{r.a[KK]=1;r.b=KB;break;}case 10:{r.a[KK]=-1;r.b=-KA;break;} case 43:{r.a[KK]=1;r.a[PK]=-chord(I,t);break;}case 44:{r.a[KK]=-1;r.a[PK]=wlow(I,t);break;}
 case 12:{for(int i=0;i<9;i++)r.a[W(i)]=1;r.a[KK]=1;r.b=9.75;break;}
 case 20:{int q=c.k;if(q==0||q==3)addr(r,c.i,q,1,t);else addg(r,c.i,q,1,t);r.a[TH+c.i]-=t;break;} // thin depth = tau * TH
 case 21:{int q=c.k;if(q==0||q==3)addg(r,c.i,q,1,t);else addr(r,c.i,q,1,t);r.a[TH+c.i]+=1;r.a[PK]-=1;break;}
 case 40:{int v[3]={c.i,c.j,c.k};for(int q=0;q<3;q++)if(v[q]>=0)r.a[v[q]]+=c.e[q];r.b=c.e[3];break;}
 case 41:{int ax=c.mask;int p=ax?PY:PX,o=ax?BB:AA;D wu=chord(I,t),wl=wlow(I,t);
   if(c.k==0){r.a[p]=1;r.a[PK]=(1+t-wu)/2;r.a[o]=-1;r.b=c.i;} // left end of Q <= line i
   else if(c.k==1){r.a[o]=1;r.a[p]=-1;r.a[PK]=-(1+t+wu)/2;r.b=-c.j;} // line j <= right end
   else if(c.k==2){r.a[o]=1;r.a[p]=-1;r.a[PK]=-(1+t-wl)/2;r.b=1-c.i;} // line i-1 <= left end
   else {r.a[p]=1;r.a[PK]=(1+t+wl)/2;r.a[o]=-1;r.b=c.j+1;}break;} // right end <= line j+1
 case 42:{for(int i=0;i<9;i++)if(c.mask>>i&1)r.a[W(i)]=1;if(c.mask>>9&1)r.a[PK]=I.b<=.11?.5-t/4+t*t/4:qlow(I);r.b=3;break;}
}
 if(c.neg){for(int j=0;j<NV;j++)r.a[j]=-r.a[j];r.b=-r.b;}return r;}
struct Tab{int m;D a[MR][NV+1];D z[NV+1];int nb[NV];int bas[MR];int pos[NV];D t;int rr;};
long nodes=0,lps=0,splits=0,checks=0,failsv=0;D Tcut;
void pivot(Tab&T,int r,int c){D p=1/T.a[r][c];D*R=T.a[r];for(int j=0;j<=NV;j++)R[j]*=p;R[c]=p;
 for(int i=0;i<T.m;i++)if(i!=r){D f=T.a[i][c];if(f!=0){D*A=T.a[i];for(int j=0;j<=NV;j++)A[j]-=f*R[j];A[c]=-f*p;}}
 D f=T.z[c];if(f!=0){for(int j=0;j<=NV;j++)T.z[j]-=f*R[j];T.z[c]=-f*p;}
 int e=T.nb[c],l=T.bas[r];T.nb[c]=l;T.bas[r]=e;if(e<NV)T.pos[e]=r;if(l<NV)T.pos[l]=-(c+1);}
bool ovf=false;
void addrow(Tab&T,const Row&w,int id){if(T.m>=MR-1){ovf=true;return;}D*R=T.a[T.m];for(int j=0;j<=NV;j++)R[j]=0;R[NV]=w.b;for(int v=0;v<NV;v++){D f=w.a[v];if(f==0)continue;if(T.pos[v]<0)R[-T.pos[v]-1]+=f;else{D*A=T.a[T.pos[v]];for(int j=0;j<NV;j++)R[j]-=f*A[j];R[NV]-=f*A[NV];}}
 T.bas[T.m]=CB+id;T.m++;}
typedef vector<pair<int,D>> Dual; // con id -> multiplier
// 0 pruned (dual in y), 1 optimal above cut, 2 trouble
static Dual RAY;static bool isray=false;
int dual(Tab&T,Dual*y){lps++;isray=false;T.rr=-1;for(int it=0;it<600;it++){
  if(T.z[NV]<=Tcut){if(y){y->clear();for(int j=0;j<NV;j++)if(T.nb[j]>=CB&&T.z[j]>1e-12)y->push_back({T.nb[j]-CB,T.z[j]});}return 0;}
  int r=-1;D w=-1e-8;for(int i=0;i<T.m;i++)if(T.a[i][NV]<w){w=T.a[i][NV];r=i;}if(r<0)return 1;int c=-1;D q=1e99;
  for(int j=0;j<NV;j++){D v=T.a[r][j];if(v<-1e-7){D x=T.z[j]/-v;if(x<q-1e-13||(x<q+1e-13&&(c<0||v<T.a[r][c]))){q=x;c=j;}}}
  if(c<0){T.rr=T.bas[r];if(y){isray=true;RAY.clear();D mx=1;for(int j=0;j<NV;j++)if(T.nb[j]>=CB)mx=max(mx,T.a[r][j]);for(int j=0;j<NV;j++)if(T.nb[j]>=CB&&T.a[r][j]>1e-12)RAY.push_back({T.nb[j]-CB,T.a[r][j]/mx});if(T.bas[r]>=CB)RAY.push_back({T.bas[r]-CB,1/mx});y->clear();D l=(T.z[NV]-(Tcut-.3))/-w;for(int j=0;j<NV;j++)if(T.nb[j]>=CB){D v=max(0.,T.z[j])+l*max(0.,T.a[r][j]);if(v>1e-12)y->push_back({T.nb[j]-CB,v});}if(T.bas[r]>=CB)y->push_back({T.bas[r]-CB,l});}return 0;}
  pivot(T,r,c);}return 2;}
D val(const Tab&T,int v){return T.pos[v]<0?0:T.a[T.pos[v]][NV];}
struct Node{vector<Con> c;Iv I;signed char pt[9];signed char sp[9][9];};
int PS=0;
void build(Tab&T,const Node&N,D t){T.m=0;T.t=t;for(int j=0;j<NV;j++){T.nb[j]=j;T.pos[j]=-(j+1);T.z[j]=0;}T.z[NV]=0;for(int i=0;i<9;i++)T.z[W(i)]=-1;T.z[KK]=-1;
 addrow(T,eval(N.c[0],N.I,t),0);pivot(T,0,W(0));for(int j=0;j<NV;j++)if(T.z[j]<1e-12)T.z[j]=(PS?1e-9:1e-11)*(1+((j*(7919+2*PS))%1000)/1000.);
 for(size_t k=1;k<N.c.size();k++)addrow(T,eval(N.c[k],N.I,t),k);}
long exacts=0,retry=0;
typedef __int128 LL;static bool big=false;static D TOL=5e-5;
static LL gc(LL a,LL b){if(a<0)a=-a;if(b<0)b=-b;while(b){LL t=a%b;a=b;b=t;}return a;}
static LL ml(LL a,LL b){LL r;if(__builtin_mul_overflow(a,b,&r))big=true;return r;}static LL ad(LL a,LL b){LL r;if(__builtin_add_overflow(a,b,&r))big=true;return r;}
struct Q{LL p,q;Q(LL a=0,LL b=1){LL g=gc(a,b);if(g==0)g=1;if(b<0)g=-g;p=a/g;q=b/g;}};
static Q operator*(Q a,Q b){LL g=gc(a.p,b.q),h=gc(b.p,a.q);if(!g)g=1;if(!h)h=1;return Q(ml(a.p/g,b.p/h),ml(a.q/h,b.q/g));}
static Q operator+(Q a,Q b){LL g=gc(a.q,b.q);return Q(ad(ml(a.p,b.q/g),ml(b.p,a.q/g)),ml(a.q,b.q/g));}
static Q dy(D v){LL q=1;int n=0;while(v!=floor(v)){v*=2;q*=2;if(++n>80){big=true;break;}}return Q((LL)v,q);}
static Q rat(D v){long h0=0,h1=1,k0=1,k1=0;D x=v;for(int i=0;i<30;i++){D f=floor(x);long h=(long)f*h1+h0,k=(long)f*k1+k0;if(k>200000)break;h0=h1;h1=h;k0=k1;k1=k;if(fabs(v-(D)h/k)<TOL)break;D r=x-f;if(r<1e-12)break;x=1/r;}return Q(h1,k1);}
// value of the combination at tau = 0 in exact arithmetic; all rows have dyadic entries there
bool exact0(const Node&N,Dual&y,bool obj=true){exacts++;big=false;static Q g[NV+1];for(int j=0;j<=NV;j++)g[j]=Q(0);if(obj){for(int j=0;j<9;j++)g[W(j)]=Q(1);g[KK]=Q(1);}for(auto&p:y){Q f=p.second<TOL?Q(0):rat(p.second);p.second=(D)f.p/(D)f.q;if(f.p==0)continue;Q m=f*Q(-1);Row r=eval(N.c[p.first],N.I,0);for(int j=0;j<NV;j++)if(r.a[j]!=0)g[j]=g[j]+m*dy(r.a[j]);if(r.b!=0)g[NV]=g[NV]+f*dy(r.b);if(big)return false;}
 Q s=g[NV];for(int j=0;j<NV;j++)if(g[j].p>0)s=s+g[j]*dy(UBV[j]);if(obj)s=s+Q(-9);return !big&&s.p<=0;}
// upper bound of the objective on the whole interval from multipliers at both ends
D certify(const Node&N,Dual&ya,const Dual&yb,bool ex=false){checks++;static D ga[4][NV+1];memset(ga,0,sizeof ga);D mag=100;D t[4];Iv I=N.I;for(int i=0;i<4;i++)t[i]=I.a+(I.b-I.a)*i/3;
 for(int i=0;i<4;i++){for(int j=0;j<9;j++)ga[i][W(j)]=1;ga[i][KK]=1;}
 auto acc=[&](const Dual&y,bool first){for(auto&p:y){for(int i=0;i<4;i++){D l=first?1-i/3.:i/3.;if(l==0)continue;Row r=eval(N.c[p.first],I,t[i]);D f=l*p.second;for(int j=0;j<NV;j++){ga[i][j]-=f*r.a[j];mag+=f*fabs(r.a[j])*UBV[j];}ga[i][NV]+=f*r.b;mag+=f*fabs(r.b);}}};
 acc(ya,true);acc(yb,false);D B[4]={0,0,0,0};
 for(int j=0;j<=NV;j++){D f0=ga[0][j],f1=ga[1][j],f2=ga[2][j],f3=ga[3][j];D b[4]={f0,(-5*f0+18*f1-9*f2+2*f3)/6,(2*f0-9*f1+18*f2-5*f3)/6,f3};for(int i=0;i<4;i++)B[i]+=j==NV?b[i]:max(0.,b[i])*UBV[j];}
 D err=SAFE+3e-14*mag;D rest=max(B[1],max(B[2],B[3]))+err;
 if(I.a==0&&!ex&&B[0]+err>9&&B[0]<9+1e-4){if(exact0(N,ya))return certify(N,ya,yb,true);}
 if(ex)return rest;return max(B[0]+err,rest);}
bool infeas(const Node&N,Dual&ya,const Dual&yb){checks++;static D ga[4][NV+1];memset(ga,0,sizeof ga);D mag=100;D t[4];Iv I=N.I;for(int i=0;i<4;i++)t[i]=I.a+(I.b-I.a)*i/3;
 TOL=3e-3;bool e0=exact0(N,ya,false);TOL=5e-5;if(!e0)return false;
 auto acc=[&](const Dual&y,bool first){for(auto&p:y){for(int i=0;i<4;i++){D l=first?1-i/3.:i/3.;if(l==0)continue;Row r=eval(N.c[p.first],I,t[i]);D f=l*p.second;for(int j=0;j<NV;j++){ga[i][j]-=f*r.a[j];mag+=f*fabs(r.a[j])*UBV[j];}ga[i][NV]+=f*r.b;mag+=f*fabs(r.b);}}};
 acc(ya,true);acc(yb,false);D B[4]={0,0,0,0};
 for(int j=0;j<=NV;j++){D f0=ga[0][j],f1=ga[1][j],f2=ga[2][j],f3=ga[3][j];D b[4]={f0,(-5*f0+18*f1-9*f2+2*f3)/6,(2*f0-9*f1+18*f2-5*f3)/6,f3};for(int i=0;i<4;i++)B[i]+=j==NV?b[i]:max(0.,b[i])*UBV[j];}
 return max(B[1],max(B[2],B[3]))<-1e-12-3e-14*mag;} // no point for any tau in (0,b]
// the same after multiplying the claim by tau, for multipliers that grow like 1/tau
static D CT;
bool certtau1(const Node&N,Dual ya,Dual yb,D ta){checks++;static D ga[4][NV+1];memset(ga,0,sizeof ga);D mag=100;D t[4];Iv I=N.I;for(int i=0;i<4;i++)t[i]=I.a+(I.b-I.a)*i/3;
 for(auto&p:ya)p.second*=ta;for(auto&p:yb)p.second*=N.I.b;TOL=CT;bool e0=exact0(N,ya,false);TOL=5e-5;if(!e0)return false;
 for(int i=0;i<4;i++){for(int j=0;j<9;j++)ga[i][W(j)]=t[i];ga[i][KK]=t[i];ga[i][NV]=-9*t[i];}
 auto acc=[&](const Dual&y,bool first){for(auto&p:y){for(int i=0;i<4;i++){D l=first?1-i/3.:i/3.;if(l==0)continue;Row r=eval(N.c[p.first],I,t[i]);D f=l*p.second;for(int j=0;j<NV;j++){ga[i][j]-=f*r.a[j];mag+=f*fabs(r.a[j])*UBV[j];}ga[i][NV]+=f*r.b;mag+=f*fabs(r.b);}}};
 acc(ya,true);acc(yb,false);D B[4]={0,0,0,0};
 for(int j=0;j<=NV;j++){D f0=ga[0][j],f1=ga[1][j],f2=ga[2][j],f3=ga[3][j];D b[4]={f0,(-5*f0+18*f1-9*f2+2*f3)/6,(2*f0-9*f1+18*f2-5*f3)/6,f3};for(int i=0;i<4;i++)B[i]+=j==NV?b[i]:max(0.,b[i])*UBV[j];}
 return max(B[1],max(B[2],B[3]))<-1e-12-3e-14*mag;} // no point for any tau in (0,b]
static const D TOLS[4]={2e-2,2e-3,3e-4,4e-5};
bool certtau(const Node&N,const Dual&ya,const Dual&yb,D ta){for(D q:TOLS){CT=q;if(certtau1(N,ya,yb,ta))return true;}return false;}
// round the multipliers of one end to simple fractions that are exact at tau = 0
bool cert0(const Node&N,const Dual&y,const Dual&yb){for(D q:TOLS){Dual y0=y;TOL=q;bool e=exact0(N,y0);TOL=5e-5;if(e&&certify(N,y0,yb,true)<=GOAL)return true;}return false;}
D ev(const Row&r,const D*x){D s=-r.b;for(int j=0;j<NV;j++)s+=r.a[j]*x[j];return s;}
Con mk(int ty,int i=0,int j=0,int k=0,int mask=0){Con c;memset(&c,0,sizeof c);c.ty=ty;c.i=i;c.j=j;c.k=k;c.mask=mask;return c;}
Con ng(Con c){c.neg=!c.neg;return c;}
clock_t T0;D tl;bool stopf=false;D dmin=1e-7;long hist[100];
struct Pr{Node N;Tab A,B;};
void rec(Pr&P,int dep);
// multipliers at tau = t that belong to the basis of another tableau
bool basis(const Node&N,const Tab&S,D t,Dual&y){Tab*Z=new Tab;build(*Z,N,t);bool want[2*CB];memset(want,0,sizeof want);for(int j=0;j<NV;j++)want[S.nb[j]]=true;bool ok=!ovf;
 for(int it=0;it<NV+5&&ok;it++){int br=-1,bc=-1;D bv=1e-6;for(int i=0;i<Z->m;i++)if(want[Z->bas[i]])for(int j=0;j<NV;j++)if(!want[Z->nb[j]]&&fabs(Z->a[i][j])>bv){bv=fabs(Z->a[i][j]);br=i;bc=j;}
  if(br<0){for(int j=0;j<NV;j++)if(!want[Z->nb[j]])ok=false;break;}pivot(*Z,br,bc);}
 if(ok){y.clear();for(int j=0;j<NV;j++)if(Z->nb[j]>=CB&&Z->z[j]>1e-12)y.push_back({Z->nb[j]-CB,Z->z[j]});}delete Z;ovf=false;return ok;}

// Certificates near tau = 0 when the slack is only of second order. The claim is multiplied by tau^s (s = 0 or 1).
// The multipliers are polynomials whose coefficients up to order s+1 are fractions. The coefficients of the resulting inequality up to
// order s+1 are computed exactly, the higher ones with floating point numbers and an error bound.
static D dq(const Q&a){return (D)a.p/(D)a.q;}static Q neg(Q a){a.p=-a.p;return a;}
static bool rat2(D v,D tol,Q&o){D sv=TOL;TOL=tol;Q r=fabs(v)<tol?Q(0):rat(fabs(v));TOL=sv;if(v<0)r=neg(r);o=r;return fabs(dq(r)-v)<=2*tol;}
bool basis2(const Node&N,const Tab&S,D t,Dual&y,Dual&ry){ry.clear();Tab*Z=new Tab;Z->m=0;Z->t=t;for(int j=0;j<NV;j++){Z->nb[j]=j;Z->pos[j]=-(j+1);Z->z[j]=0;}Z->z[NV]=0;for(int i=0;i<9;i++)Z->z[W(i)]=-1;Z->z[KK]=-1;
 static bool want[2*CB];memset(want,0,sizeof want);for(int j=0;j<NV;j++)want[S.nb[j]]=true;
 vector<int> rows;for(size_t k=0;k<N.c.size();k++)if(want[CB+k]||S.rr==(int)(CB+k)){addrow(*Z,eval(N.c[k],N.I,t),k);} // only the rows of the basis are needed
 bool ok=!ovf;for(int it=0;it<2*NV+5&&ok;it++){int br=-1,bc=-1;D bv=1e-7;for(int i=0;i<Z->m;i++)if(want[Z->bas[i]])for(int j=0;j<NV;j++)if(!want[Z->nb[j]]&&fabs(Z->a[i][j])>bv){bv=fabs(Z->a[i][j]);br=i;bc=j;}
  if(br<0){for(int j=0;j<NV;j++)if(!want[Z->nb[j]])ok=false;break;}pivot(*Z,br,bc);}
 if(ok){y.clear();for(int j=0;j<NV;j++)if(Z->nb[j]>=CB)y.push_back({Z->nb[j]-CB,Z->z[j]});
  if(S.rr>=0)for(int i=0;i<Z->m;i++)if(Z->bas[i]==S.rr){for(int j=0;j<NV;j++)if(Z->nb[j]>=CB)ry.push_back({Z->nb[j]-CB,Z->a[i][j]});if(S.rr>=CB)ry.push_back({S.rr-CB,1.});}}delete Z;ovf=false;return ok;}
long c2ok=0;static bool DBG=false;
static bool nonpos(const D*c,int n,D b,D slack){ // c0+c1 t+...+c(n-1) t^(n-1) <= 0 on [0,b], given that the leading nonzero coefficient is exact
 int o=0;while(o<n&&c[o]==0)o++;if(o==n)return true;if(c[o]>0)return false;D e=c[o],p=1;for(int k=o+1;k<n;k++){p*=b;e+=max(0.,c[k])*p;}return e<-slack;}
bool cert3t(const Node&N,const vector<int>&id,const vector<vector<D>>&co,int s,D tol){Iv I=N.I;D b=I.b;big=false;const int E=s+2,DG=s+5;static Q g[5][NV+1];static D f[12][NV+1];
 for(int k=0;k<E;k++)for(int j=0;j<=NV;j++)g[k][j]=Q(0);memset(f,0,sizeof f);D mag=10;
 auto coef=[&](D a0,D a1,D a2,Q*c){Q v0=dy(a0),v1=dy(a1),v2=dy(a2);Q d1=v1+neg(v0),d2=v2+neg(v0);c[0]=v0;c[1]=(Q(4)*d1+neg(d2))*Q(32);c[2]=(d2+Q(-2)*d1)*Q(2048);};
 auto put=[&](int k,int j,const Q&v){if(k<E)g[k][j]=g[k][j]+v;else f[k][j]+=dq(v);};
 for(int j=0;j<9;j++)g[s][W(j)]=Q(1);g[s][KK]=Q(1);g[s][NV]=Q(-9);
 for(size_t n=0;n<id.size();n++){Q y[5];D z[6];D tl=tol;bool all0=true;for(int k=0;k<E;k++){if(!rat2(co[n][k],tl,y[k]))return false;z[k]=dq(y[k]);if(z[k]!=0)all0=false;tl*=15;}z[E]=co[n][E];if(all0&&z[E]<1e-6)continue;
  {D m[6];for(int k=0;k<=E;k++)m[k]=-z[k];if(!nonpos(m,E+1,b,0)){if(DBG)printf("  sign %g %g %g ty %d\n",z[0],z[1],z[2],N.c[id[n]].ty);return false;}}
  Row r0=eval(N.c[id[n]],I,0),r1=eval(N.c[id[n]],I,1/64.),r2=eval(N.c[id[n]],I,1/32.);
  for(int j=0;j<=NV;j++){D a0=j==NV?-r0.b:r0.a[j],a1=j==NV?-r1.b:r1.a[j],a2=j==NV?-r2.b:r2.a[j];if(a0==0&&a1==0&&a2==0)continue;Q c[3];coef(a0,a1,a2,c);
   for(int k=0;k<=E;k++)for(int l=0;l<3;l++){if(k+l<E){if(y[k].p&&c[l].p)g[k+l][j]=g[k+l][j]+neg(y[k]*c[l]);}else{D v=z[k]*dq(c[l]);f[k+l][j]-=v;mag+=fabs(v);}}if(big)return false;}}
 D eps=1e-13*mag;D M=1e-9+eps;D add[12]={0};bool exs=false;for(int j=0;j<=NV;j++){D c[12];bool ex0=true;for(int k=0;k<E;k++){c[k]=dq(g[k][j]);if(g[k][j].p)ex0=false;}for(int k=E;k<DG;k++)c[k]=f[k][j]+eps;
  D h=0,p=1;h=c[E];for(int k=E+1;k<DG;k++){p*=b;h+=max(0.,c[k])*p;}
  if(j==NV){if(ex0&&!exs){M+=h;return M<=0;}D e[12];for(int k=0;k<DG;k++)e[k]=c[k]+add[k];e[E]+=max(M,0.)+1e-9;bool q=nonpos(e,DG,b,1e-14);if(DBG&&!q)printf("  end %g %g M %g\n",c[0],c[1],M);return q;}
  if(ex0)M+=max(0.,h)*UBV[j];else if(!nonpos(c,DG,b,1e-14)){exs=true;for(int k=0;k<DG;k++)add[k]+=max(0.,c[k])*UBV[j]*(1+1e-12);}}
 return false;}
bool cert2(const Node&N,const Tab&S){if(N.I.a!=0||N.I.b>.0626)return false;const int n=10;const D h=1.0/300;static Dual y[n],ry[n];static D q[n][CB];static bool on[CB];memset(q,0,sizeof q);memset(on,0,sizeof on);
 static D q0[n][CB],q1[n][CB];memset(q0,0,sizeof q0);memset(q1,0,sizeof q1);
 for(int k=0;k<n;k++){if(!basis2(N,S,(k+1)*h,y[k],ry[k]))return false;for(auto&p:y[k]){q0[k][p.first]=p.second;if(fabs(p.second)>1e-11)on[p.first]=true;}for(auto&p:ry[k]){q1[k][p.first]=p.second;if(fabs(p.second)>1e-11)on[p.first]=true;}}
 static long double iv[n][n];static bool init=false;if(!init){init=true;long double a[n][2*n];for(int i=0;i<n;i++)for(int j=0;j<2*n;j++)a[i][j]=j<n?powl(i+1,j):(j-n==i);for(int c=0;c<n;c++){int p=c;for(int i=c;i<n;i++)if(fabsl(a[i][c])>fabsl(a[p][c]))p=i;for(int j=0;j<2*n;j++)swap(a[c][j],a[p][j]);long double d=a[c][c];for(int j=0;j<2*n;j++)a[c][j]/=d;for(int i=0;i<n;i++)if(i!=c){long double m=a[i][c];for(int j=0;j<2*n;j++)a[i][j]-=m*a[c][j];}}for(int i=0;i<n;i++)for(int j=0;j<n;j++)iv[i][j]=a[i][n+j];}
 for(D la:{0.,1.,8.,64.})for(int ro=0;ro<3;ro++){if(la>0&&S.rr<0)break;if(la==0&&ro)break;for(int k=0;k<n;k++)for(int i=0;i<CB;i++){D ta=(k+1)*h;q[k][i]=q0[k][i]+la*q1[k][i]/(ro==0?1:ro==1?ta:ta*ta);}
 for(int s=ro;s<3;s++){vector<int> id;vector<vector<D>> co;D mx=0;for(int i=0;i<CB;i++)if(on[i]){vector<D> c(s+3);for(int k=0;k<s+3;k++){long double v=0;for(int m=0;m<n;m++)v+=iv[k][m]*q[m][i]*(s==0?1.0:s==1?(m+1)*h:(m+1)*h*(m+1)*h);c[k]=(D)(v/powl(h,k));}id.push_back(i);co.push_back(c);mx=max(mx,fabs(c[0]));}
  if(DBG)printf(" s %d\n",s);for(D tol:{1e-8,1e-7,1e-6,1e-5})if(cert3t(N,id,co,s,tol)){c2ok++;return true;}}}
 return false;}
long bas_=0,drops=0,far_=0;
bool shared(const Node&N,const Tab&A,const Tab&B,Dual&ya,Dual&yb){D ta=N.I.a==0?min(1e-5,N.I.b/8):N.I.a;Dual v;
 if(basis(N,A,N.I.b,v)){Dual u=ya;if(certify(N,u,v)<=GOAL){bas_++;return true;}if(N.I.a==0){if(cert0(N,v,v)||certtau(N,v,v,N.I.b)){bas_++;return true;}}}
 if(basis(N,B,ta,v)){if(certify(N,v,yb)<=GOAL){bas_++;return true;}}return false;}
// near tau = 0 the linear programs are too degenerate: propose multipliers at a larger tau, they are checked on N's interval anyway
bool cert2far(const Node&N){if(N.I.a!=0||N.I.b>.03)return false;static const D S[4]={.03,.012,.005,.002};for(D t:S){if(t<N.I.b)break;Tab*Z=new Tab;Node M=N;build(*Z,M,t);Dual u;int q=dual(*Z,&u);bool ok=!ovf&&(q==0||(q==1&&Z->z[NV]<=9+1e-7))&&cert2(M,*Z);ovf=false;delete Z;if(ok)return true;}return false;}
// after new rows: solve at both ends; prune, or split tau, or recurse
void go(Node&N,int dep){Pr*P=new Pr;P->N=N;build(P->A,P->N,N.I.a==0?min(1e-5,N.I.b/8):N.I.a);Dual ya,yb;int sa=dual(P->A,&ya);Dual ra;bool ia=sa==0&&isray;if(ia)ra=RAY;build(P->B,P->N,N.I.b);int sb=dual(P->B,&yb);Dual rb;bool ib=sb==0&&isray;if(ib)rb=RAY;
 if(ovf){ovf=false;puts("overflow");stopf=true;delete P;return;}
 auto opt=[&](Tab&T,int st,Dual&y){if(st==0)return true;if(st!=1||T.z[NV]>GOAL+1e-9)return false;y.clear();for(int j=0;j<NV;j++)if(T.nb[j]>=CB&&T.z[j]>1e-12)y.push_back({T.nb[j]-CB,T.z[j]});return true;};
 if((sa||sb)&&opt(P->A,sa,ya)&&opt(P->B,sb,yb)){if(certify(P->N,ya,yb)<=GOAL){delete P;return;}
  Dual q=yb;if(certify(P->N,q,yb)<=GOAL){delete P;return;}q=ya;if(certify(P->N,q,ya)<=GOAL){delete P;return;}
  if(shared(P->N,P->A,P->B,ya,yb)){delete P;return;}
  if(N.I.a==0){if(cert0(P->N,yb,yb)){delete P;return;}
   Dual y1=ya;if(exact0(P->N,y1)&&certify(P->N,y1,y1,true)<=GOAL){delete P;return;}
   if(certtau(P->N,yb,yb,N.I.b)){delete P;return;}
   if(cert2(P->N,P->A)||cert2(P->N,P->B)||cert2far(P->N)){delete P;return;}}}
 if(N.I.a==0&&N.I.b<.002&&(sa==0||P->A.z[NV]<=9+1e-7)&&(sb==0||P->B.z[NV]<=9+1e-7)){ // the ends are too close to 0 to see the slack: choose the next split at a larger tau
  for(D t:{.012,.004}){auto Q=new Pr;Q->N=N;build(Q->A,Q->N,t);Dual u;int q=dual(Q->A,&u);bool g=!ovf&&q==1&&Q->A.z[NV]>9+1e-8;ovf=false;if(g){Q->B=Q->A;delete P;far_++;rec(*Q,dep);delete Q;return;}delete Q;}}
 if(sa==0&&sb==0){D ce=certify(P->N,ya,yb);if(ce<=GOAL){delete P;return;}
  {Dual q=yb;if(certify(P->N,q,yb)<=GOAL){delete P;return;}q=ya;if(certify(P->N,q,ya)<=GOAL){delete P;return;}if(shared(P->N,P->A,P->B,ya,yb)){delete P;return;}} // the same multipliers at both ends, or the same basis
  if(ce>9.2||N.I.b-N.I.a<1e-3)for(int tr=1;tr<=6;tr++){ // numerical trouble: solve again with another perturbation
   PS=tr;auto Q=new Pr;Q->N=N;build(Q->A,Q->N,N.I.a==0?min(1e-5,N.I.b/8):N.I.a);Dual u,v;int s1=dual(Q->A,&u);build(Q->B,Q->N,N.I.b);int s2=dual(Q->B,&v);PS=0;bool g=!ovf&&s1==0&&s2==0&&certify(Q->N,u,v)<=9;ovf=false;delete Q;if(g){delete P;retry++;return;}}
  if(N.I.a==0){ // look for a proof that no packing with these separations exists
   auto Q=new Pr;D sv=Tcut;Tcut=-1e18;build(Q->A,P->N,min(1e-4,N.I.b/8));Dual u;bool ok=dual(Q->A,&u)==0&&isray;Dual r1=RAY;if(ok){build(Q->B,P->N,N.I.b);ok=dual(Q->B,&u)==0&&isray;}Tcut=sv;delete Q;if(ok&&infeas(P->N,r1,RAY)){delete P;return;}if(certtau(P->N,ya,yb,min(1e-5,N.I.b/8))||certtau(P->N,yb,yb,N.I.b)){delete P;return;}
   if(cert0(P->N,yb,yb)){delete P;return;}}
  if(N.I.a==0&&(cert2(P->N,P->A)||cert2(P->N,P->B)||cert2far(P->N))){delete P;return;}
  // The conditions "not an earlier option" only avoid double work. If they make a degenerate node, drop them: this only enlarges the case.
  if(N.I.b-N.I.a<1e-6||N.I.b<4e-4){Node M=N;M.c.clear();bool any=false;for(auto&c:N.c)if(c.neg&&c.ty<=1)any=true;else M.c.push_back(c);if(any){delete P;drops++;go(M,dep);return;}}
  if(N.I.b-N.I.a<dmin||N.I.b<1e-4){failsv++;printf("FAIL tau %.8f %.8f\n",N.I.a,N.I.b);stopf=true;delete P;return;}
  splits++;D m=(N.I.a+N.I.b)/2;Node L=N;L.I.b=m;delete P;go(L,dep);if(!stopf){Node R=N;R.I.a=m;go(R,dep);}return;}
 rec(*P,dep);delete P;}
void rec(Pr&P,int dep){nodes++;if(dep<100)hist[dep]++;if((clock()-T0)/(D)CLOCKS_PER_SEC>tl){stopf=true;return;}
 Node&N=P.N;Tab&T=P.A.z[NV]>=P.B.z[NV]?P.A:P.B;D x[NV];for(int v=0;v<NV;v++)x[v]=val(T,v);
 struct C{D v;int i,j;};vector<C> c;
 for(int i=0;i<9;i++){if(N.pt[i]<0){D b=1e9;for(int k=0;k<8;k++)b=min(b,ev(eval(mk(1,i,0,k),N.I,T.t),x)*(k>=4?.6:1));if(b>1e-7)c.push_back({b,i,-1});}for(int j=i+1;j<9;j++)if(N.sp[i][j]<0){D b=1e9;for(int k=0;k<4;k++)b=min(b,ev(eval(mk(0,i,j,k),N.I,T.t),x));if(b>1e-7)c.push_back({b,i,j});}}
 vector<char> act(N.c.size(),0);for(Tab*U:{&P.A,&P.B})for(int j=0;j<NV;j++)if(U->nb[j]>=CB&&U->nb[j]-CB<(int)N.c.size())act[U->nb[j]-CB]=1;
 {vector<Con> k;for(size_t i=0;i<N.c.size();i++)k.push_back(N.c[i]);N.c.swap(k);}
 int bi=-1,bj=-1;
 if(c.empty()){
  for(int i=0;i<9&&bi<0;i++)if(N.pt[i]<0)bi=i;
  if(bi<0){if(N.I.b-N.I.a<dmin){printf("FAIL packing %.6f tau %.8f K' %.4f\n",T.z[NV],T.t,x[PK]);for(int i=0;i<9;i++)printf(" (%.3f %.3f %.3f)%d",x[X(i)],x[Y(i)],x[W(i)],N.pt[i]);puts("");stopf=true;return;}
    splits++;D m=(N.I.a+N.I.b)/2;Node L=N;L.I.b=m;go(L,dep+1);if(!stopf){Node R=N;R.I.a=m;go(R,dep+1);}return;}}
 else{sort(c.begin(),c.end(),[](const C&a,const C&b){return a.v>b.v;});int nc=min<int>(c.size(),6);D bs=1e99;static Tab U;
  for(int q=0;q<nc;q++){D sc=0;int K=c[q].j<0?8:4;vector<Row> dn;for(int k=0;k<K;k++){Con k0=c[q].j<0?mk(1,c[q].i,0,k):mk(0,c[q].i,c[q].j,k);U=T;Row r=eval(k0,N.I,T.t);addrow(U,r,900);for(auto&d:dn){Row e;for(int v=0;v<NV;v++)e.a[v]=-d.a[v];e.b=-d.b;addrow(U,e,900);}if(K==4||k<4)dn.push_back(r);if(dual(U,nullptr)!=0)sc+=pow(4,(U.z[NV]-9)*12)+.3;if(sc>=bs)break;}
   if(sc<bs){bs=sc;bi=c[q].i;bj=c[q].j;}if(sc==0)break;}}
 vector<Con> dn;int K=bj<0?8:4;
 for(int k=0;k<K;k++){Node M=N;Con k0=bj<0?mk(1,bi,0,k):mk(0,bi,bj,k);if(bj<0&&k>=4){Con e=mk(20,bi,0,k-4);M.c.push_back(e);M.c.push_back(ng(e));M.c.push_back(mk(21,bi,0,k-4));}else M.c.push_back(k0);for(auto&d:dn)M.c.push_back(ng(d));if(K==4||k<4)dn.push_back(k0);if(bj<0)M.pt[bi]=k;else M.sp[bi][bj]=k;go(M,dep+1);if(stopf)return;}}

int main(int n,char**v){ // tau_a tau_b K_a K_b time [claim] < cases. A case: 9 pairs of codes (1,2,4,3,6 = set of lines met, 8+l = no line, between lines l-1 and l), then the first and last vertical and horizontal line of Q
 D a=atof(v[1]),b=atof(v[2]);KA=atof(v[3]);KB=atof(v[4]);tl=atof(v[5]);D goal=n>6?atof(v[6]):9;GOAL=goal;Tcut=goal-.002;for(int j=0;j<NV;j++)UBV[j]=3;UBV[AA]=UBV[BB]=1;UBV[PK]=UBV[KK]=KB;
 DBG=getenv("DBG");int c[9],r[9],g[4];long id=0,bad=0,tot=0;D tt=0;while(true){bool ok=true;for(int i=0;i<9;i++)if(scanf("%d %d",&c[i],&r[i])!=2)ok=false;for(int i=0;i<4;i++)if(scanf("%d",&g[i])!=1)ok=false;if(!ok)break;
 Node N;N.I={a,b};memset(N.pt,-1,sizeof N.pt);memset(N.sp,-1,sizeof N.sp);auto add=[&](Con c){N.c.push_back(c);};add(mk(12));for(int i=0;i<9;i++){add(mk(4,i));add(mk(5,i));}add(mk(7));add(mk(8));add(mk(9));add(mk(10));add(mk(43));add(mk(44));
 auto gen=[&](int i,D x,int j,D y,int k,D z,D b){Con q=mk(40,i,j,k);q.e[0]=x;q.e[1]=y;q.e[2]=z;q.e[3]=b;add(q);};
 gen(AA,1,-1,0,-1,0,1);gen(BB,1,-1,0,-1,0,1);
 for(int i=0;i<9;i++)for(int ax=0;ax<2;ax++){int q=ax?r[i]:c[i],p=ax?Y(i):X(i),o=ax?BB:AA;int lo,hi;if(q>=8){hi=q-9;lo=q-8;}else{lo=q&1?0:q&2?1:2;hi=q&4?2:q&2?1:0;}
  // lines lo..hi are met (empty if hi=lo-1): p<=o+lo, p+d>=o+hi, p>=o+lo-1, p+d<=o+hi+1
  if(q<8){gen(p,1,o,-1,-1,0,lo);gen(p,-1,W(i),-1,o,1,-hi);}if(lo>0)gen(o,1,p,-1,-1,0,1-lo);if(hi<2)gen(p,1,W(i),1,o,-1,hi+1);
  }
 for(int ax=0;ax<2;ax++){Con q=mk(41,g[2*ax],g[2*ax+1],0,ax);add(q);q.k=1;add(q);q.k=2;if(g[2*ax]>0)add(q);q.k=3;if(g[2*ax+1]<2)add(q);}
 auto key=[&](int q)->D{return q>=8?q-8-.5:q&1?0:q&2?1:2;};
 for(int l=0;l<3;l++)for(int ax=0;ax<2;ax++){int m=0;for(int i=0;i<9;i++){int q=ax?r[i]:c[i];if(q<8&&(q>>l&1))m|=1<<i;}if(l>=g[2*ax]&&l<=g[2*ax+1])m|=512;Con q=mk(42,0,0,0,m);q.e[1]=1;add(q);}
 for(int i=0;i<9;i++)for(int j=i+1;j<9;j++){if(c[i]<8&&c[j]<8&&(c[i]&c[j]))N.sp[i][j]=key(r[i])<key(r[j])?2:3;else if(r[i]<8&&r[j]<8&&(r[i]&r[j]))N.sp[i][j]=key(c[i])<key(c[j])?0:1;if(N.sp[i][j]>=0)add(mk(0,i,j,N.sp[i][j]));}
 T0=clock();stopf=false;long n0=nodes;go(N,0);D e=(clock()-T0)/(D)CLOCKS_PER_SEC;tt+=e;tot++;if(stopf||e>5){if(stopf)bad++;printf("%s %ld: nodes %ld time %.1f |",stopf?"NOTDONE":"slow",id,nodes-n0,e);for(int i=0;i<9;i++)printf(" %d %d",c[i],r[i]);printf(" %d %d %d %d\n",g[0],g[1],g[2],g[3]);fflush(stdout);}id++;}
 printf("tau [%.5f,%.5f] K [%.4f,%.4f]: %ld types, %ld not done, nodes %ld lps %ld splits %ld exact %ld second %ld time %.1f\n",a,b,KA,KB,tot,bad,nodes,lps,splits,exacts,c2ok,tt);}
