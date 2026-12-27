// Branch and bound over order relations and conditions of the lemmas (stanley-rectangle, PROOF.md section 7A). Floating point: a guide, not a proof.
// n squares in [0,L]x[0,1], total > T.  variables s,b,X,Y. every condition is a linear inequality; negations are closed.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cmath>
#include <vector>
#include <algorithm>
#include <random>
#include <chrono>
#include <cstdint>
using namespace std;typedef double D;
int n,N;D Lx,T;vector<D> Gs;
struct E{D v[50];D k;E(){memset(this,0,sizeof*this);}};              // sum v z + k <= 0
E operator+(E a,const E&b){for(int i=0;i<N;i++)a.v[i]+=b.v[i];a.k+=b.k;return a;}
E operator*(D t,E a){for(int i=0;i<N;i++)a.v[i]*=t;a.k*=t;return a;}E operator-(const E&a,const E&b){return a+(-1.)*b;}
E var(int i){E e;e.v[i]=1;return e;}E cst(D k){E e;e.k=k;return e;}
D ev(const E&e,const D*z){D r=e.k;for(int i=0;i<N;i++)r+=e.v[i]*z[i];return r;}
uint64_t hs(const E&e,int sg){uint64_t h=1469598103934665603ULL;for(int i=0;i<=N;i++){long long q=llround((i<N?e.v[i]:e.k)*sg*1e8);h=(h^(uint64_t)q)*1099511628211ULL;h^=h>>29;}return h;}
struct Dict{                                                          // dual simplex dictionary: rows w = b0 + sum a t, t >= 0, w >= 0
 int m;vector<D> a;vector<D> b0;vector<char> kd;char nk[50];   // kind 1: can be found again, dropped when slack
 D d[50],obj;D zc[50],za[50][50];       // z_j = zc + za t
 void init(){m=0;kd.clear();memset(nk,0,sizeof nk);a.clear();b0.clear();obj=0;memset(za,0,sizeof za);for(int j=0;j<N;j++){d[j]=j<n;zc[j]=j<n;za[j][j]=j<n?-1:1;}obj=n;}
 void purge(){int w=0;for(int i=0;i<m;i++){if(kd[i]&&b0[i]>1e-6)continue;if(w!=i){memcpy(&a[w*N],&a[i*N],N*sizeof(D));b0[w]=b0[i];kd[w]=kd[i];}w++;}m=w;a.resize(w*N);b0.resize(w);kd.resize(w);}
 void add_(const E&e){add(e,0);}
 void add(const E&e,char k=1){kd.push_back(k);                                                 // -(v z + k) >= 0
  D c=-e.k,r[50];memset(r,0,sizeof r);for(int i=0;i<N;i++)if(e.v[i]!=0){c-=e.v[i]*zc[i];for(int j=0;j<N;j++)r[j]-=e.v[i]*za[i][j];}
  a.insert(a.end(),r,r+N);b0.push_back(c);m++;}
 int solve(D stop){                                                   // 1 optimal, 0 infeasible or below stop
  for(int it=0;it<4000;it++){
   int r=-1;D w=-1e-9;for(int i=0;i<m;i++)if(b0[i]<w){D mx=1e-12;const D*q=&a[i*N];for(int j=0;j<N;j++)mx+=q[j]*q[j];D s=b0[i]/sqrt(mx);if(r<0||s<w){r=i;w=s;if(w>-1e-9)w=-1e-9;}}
   if(r<0)return 1;D*q=&a[r*N];int c=-1;D best=1e300;for(int j=0;j<N;j++)if(q[j]>1e-7){D t=d[j]/q[j];if(t<best-1e-12||(t<best+1e-12&&c>=0&&q[j]>q[c])){best=min(best,t);c=j;}}
   if(c<0)return 0;
   D p=1/q[c],row[50],B=-b0[r]*p;for(int j=0;j<N;j++)row[j]=-q[j]*p;row[c]=p;   // t_c = B + sum row t (t_c now is the slack w)
   for(int i=0;i<m;i++)if(i!=r){D*x=&a[i*N];D f=x[c];if(f!=0){x[c]=0;b0[i]+=f*B;for(int j=0;j<N;j++)x[j]+=f*row[j];}}
   for(int i=0;i<N;i++){D f=za[i][c];if(f!=0){za[i][c]=0;zc[i]+=f*B;for(int j=0;j<N;j++)za[i][j]+=f*row[j];}}
   D f=d[c];d[c]=0;obj-=f*B;for(int j=0;j<N;j++){d[j]+=f*row[j];if(d[j]<0&&d[j]>-1e-11)d[j]=0;}
   for(int j=0;j<N;j++)q[j]=row[j];b0[r]=B;swap(kd[r],nk[c]);                              // row r now holds t_c >= 0
   if(obj<=stop)return 0;}
  return 1;}
};
#define S_(i) var(i)
#define B_(i) var(n+(i))
E P_(int ax,int i){return var((2+ax)*n+i);}
E Gg(int i){return .5*S_(i)-.5*B_(i);}
E rel(int ax,int a,int b){return P_(ax,a)-P_(ax,b)+Gg(a)+Gg(b);}       // a before b
E nrel(int ax,int a,int b){return -1.*rel(ax,a,b);}
D LAM[6][2]={{0,1},{.5,2},{1,3},{1.5,4},{2,6.3},{3,12.4}},PR[8][2]={{.02,.0201},{.05,.0501},{.1,.1002},{.2,.2028},{.3,.358},{.35,.4882},{.4,.72},{.45,1.363}};
D CV[12][3]={{0,0,0},{0,.2,.0204},{0,.5,.078},{0,1,.1961},{.1,.1,0},{.1,.3,.0159},{.1,.75,.0969},{.2,.2,0},{.2,.5,.0256},{.2,1,.1159},{.4,.4,0},{.4,.75,.0254}};
const int NL=10;D TL[NL][2]={{0.01227,0.01250},{0.02410,0.02500},{0.04647,0.05004},{0.06727,0.07514},{0.08663,0.10033},{0.11486,0.14092},{0.15164,0.20271},{0.18733,0.27675},{0.22014,0.36502},{0.26309,0.54630}};   // b >= TL0*s  =>  tan t >= TL1
const int NT=9;D TH[NT][2]={{0.00619,0.00626},{0.01226,0.01251},{0.02409,0.02501},{0.04646,0.05005},{0.06726,0.07515},{0.08662,0.10034},{0.11485,0.14093},{0.15163,0.20272},{0.20054,0.30934}};   // b <= TH0*s  =>  tan t <= TH1
const int NB=17;D BR[NB][7]={{0.000000,0.012270,0.500000,0.000000,0.012530,0.512600,0.500000},{0.012260,0.024100,0.500038,0.012480,0.025030,0.525400,0.512500},{0.024090,0.046470,0.500156,0.024980,0.050070,0.551300,0.525200},{0.046460,0.067270,0.500625,0.050020,0.075170,0.577900,0.551200},{0.067260,0.086630,0.501408,0.075120,0.100360,0.605200,0.577800},{0.086620,0.104650,0.502509,0.100310,0.125680,0.633100,0.605000},{0.104640,0.121430,0.503930,0.125630,0.151160,0.661700,0.632900},{0.121420,0.137070,0.505676,0.151110,0.176830,0.690900,0.661500},{0.137060,0.151640,0.507753,0.176780,0.202740,0.720900,0.690800},{0.151630,0.167810,0.510167,0.202680,0.234170,0.757800,0.720800},{0.167800,0.182660,0.513520,0.234120,0.266050,0.795800,0.757700},{0.182650,0.200550,0.517386,0.266000,0.309360,0.848200,0.795700},{0.200540,0.220140,0.523372,0.309310,0.365060,0.916600,0.848100},{0.220130,0.236930,0.532266,0.365000,0.422820,0.988500,0.916500},{0.236920,0.263090,0.542847,0.422760,0.546330,1.143900,0.988300},{0.263080,0.283110,0.569740,0.546270,0.713940,1.355000,1.143700},{0.283100,0.292900,0.614333,0.713870,1.000000,1.707200,1.354800}};   // bracket of b/s: lo,hi, 1/(2cos t)>=, tan>=, tan<=, core>=1/2-k1 b/s, core<=1/2-k2 b/s
D CI[3][2]={{.2,.2088},{.35,.4084},{.45,.6268}};
D SF[7][5]={{.1,.1,1.7,.046,.051},{.2,.2,1.5,.103,.102},{1/3.,1/3.,1.2,.15,.172},{1/3.,1/3.,1.7,.34,.172},{.5,1/3.,1.2,.27,.172},{.1,1/3.,1.7,.046,.172},{.2,1/3.,4/3.,.075,.172}};
D K3[6][2]={{.06,1/3.},{.075,.42},{.092,.5},{.125,2/3.},{.16,.8},{.27,9}};
struct Rid{int id;};                                                    // relation literal: ax+2*(a+10*c)+400*neg
int rid(int ax,int a,int c,int neg=0){return ax+2*(a+10*c)+400*neg;}
E RT[800];uint64_t RHv[800];
E relE(int id){int g=id/400,k=id%400,ax=k%2,a=(k/2)%10,c=k/20;return g?nrel(ax,a,c):rel(ax,a,c);}
struct Co{int id;E e;Co(Rid r):id(r.id),e(RT[r.id]){}Co(const E&x):id(-1),e(x){}};
#include <bitset>
int LEV=0;                                                                // 0: table BR, 1..3: finer brackets around the present tilt
void bracket(int lev,D bh,D*o){                                           // b/s in [o0,o1] with constants as in BR, t from a grid of step .02/4^(lev-1)
 D u=1/(1-min(bh,.29289)),t=asin(min(1.,u/sqrt(2.)))-M_PI/4,h=.02/pow(4,lev-1);D a=floor(t/h)*h,e=min(a+h,M_PI/4);auto f=[](D t){return 1-1/(cos(t)+sin(t));};
 o[0]=a<=0?0:floor(f(a)*1e6)/1e6;o[1]=e>.785?.2929:ceil(f(e)*1e6)/1e6;D ta=max(0.,a-2e-5),tb=min(M_PI/4,e+2e-5);o[2]=floor(1/(2*cos(ta))*1e7)/1e7;o[3]=floor(tan(ta)*1e6)/1e6;o[4]=ceil(tan(tb)*1e6)/1e6;
 D hi=0,lo=9;for(int i=0;i<=20;i++){D g=max(ta,1e-6)+(tb-max(ta,1e-6))*i/20,r=(1-(cos(g)-sin(g)))/2/f(g);hi=max(hi,r);lo=min(lo,r);}o[5]=ceil(hi*1e4)/1e4+1e-4;o[6]=floor(lo*1e4)/1e4-1e-4;}
struct Node{Dict d;vector<uint64_t> lit;bitset<800> rb;D v,wt=1;bool has(uint64_t h)const{return find(lit.begin(),lit.end(),h)!=lit.end();}bool hasR(int id)const{return rb[id];}};
struct Cand{int viol=0,grp=0;D g;vector<Co> co;E e;int tag;vector<char> open;};
D ar(D s,D b){D q=s*s/(s-b);return .5*(2-1./n)*s*s+q*q/(2*n);}
long nlp=0;
bool solveN(Node&x){                                                   // LP with separation of the convex inequalities; false if closed
 D stop=T+1e-7;
 for(int it=0;it<40;it++){nlp++;if(!x.d.solve(stop)){x.v=-1;return false;}
  D*z=x.d.zc;x.v=x.d.obj-T;if(x.v<=1e-7)return false;bool cut=false;
  // sums of the r largest sides
  int o[10];for(int i=0;i<n;i++)o[i]=i;sort(o,o+n,[&](int a,int b){return z[a]>z[b];});D cs=0;for(int r=1;r<n;r++){cs+=z[o[r-1]];if(cs>Gs[r-1]+1e-6){E e=cst(-Gs[r-1]);for(int i=0;i<r;i++)e.v[o[i]]=1;x.d.add(e);cut=true;}}
  D A=0;for(int i=0;i<n;i++)A+=ar(max(z[i],.02),min(z[n+i],.29*max(z[i],.02)));
  if(A>Lx+1e-4){E e=cst(-Lx);for(int i=0;i<n;i++){D s=max(z[i],.02),b=min(z[n+i],.29*s),h=1e-5,gs=(ar(s+h,b)-ar(s-h,b))/(2*h),gb=(ar(s,b+h)-ar(s,b-h))/(2*h);e.v[i]+=gs;e.v[n+i]+=gb;e.k+=ar(s,b)-gs*s-gb*b;}x.d.add(e);cut=true;}
  for(int i=0;i<n;i++){D s=z[i],b=z[n+i];if(s<1e-3)continue;
   if(b>s-s*s+1e-5){D a=(1+(b/max(s,1e-9)>1-s?s:s))/2;a=s;E e=B_(i)-(1-2*a)*S_(i);e.k=-a*a;x.d.add(e);cut=true;}
   D t=b/s,h=(s/2+b/2+t*b-t*t*s/2);                                       // h >= s/2+b/2+tb-t^2 s/2, best t = b/s
   for(int ax=0;ax<2;ax++){D p=z[(2+ax)*n+i],L=ax?1:Lx;E hb=(.5-t*t/2)*S_(i)+(.5+t)*B_(i);
    if(h-p>1e-5){x.d.add(hb-P_(ax,i));cut=true;}if(h+p-L>1e-5){x.d.add(hb+P_(ax,i)-cst(L));cut=true;}}}
  if(!cut)return true;}
 return true;}
void push(Node&x,const Co&c){if(c.id>=0){if(x.rb[c.id])return;x.d.add(RT[c.id],0);x.rb[c.id]=1;}else{x.d.add(c.e,0);x.lit.push_back(hs(c.e,1));}}
Co neg(const Co&c){return c.id>=0?Co(Rid{c.id<400?c.id+400:c.id-400}):Co(-1.*c.e);}
void cands(const Node&x,vector<Cand>&out,int allow){
 const D*z=x.d.zc;auto s=[&](int i){return z[i];};auto b=[&](int i){return z[n+i];};
 int G0=0;auto put=[&](vector<Co> co,const E&e,int tag){D g=ev(e,z);if(g<1e-6)return;Cand c;c.g=g;c.grp=G0*20+tag;c.e=e;c.tag=tag;
   int vi=0;for(auto&q:co){if(q.id>=0&&x.rb[q.id>=400?q.id-400:q.id+400])return;vi+=ev(q.e,z)>1e-7;}if(vi>allow)return;c.viol=vi;
   for(auto&q:co)if(q.id<0&&x.has(hs(q.e,-1)))return;
   for(auto&q:co)if(q.id>=0?!x.rb[q.id]:!x.has(hs(q.e,1)))c.co.push_back(q);out.push_back(c);};
 auto sg=[&](int i,int p){return p?cst(.5)-var(4*n+i):var(4*n+i)-cst(.5);};static bool R[2][10][10];static bool St[2][10][10];
 for(int ax=0;ax<2;ax++)for(int a=0;a<n;a++)for(int q=0;q<n;q++)R[ax][a][q]=a!=q&&z[(2+ax)*n+q]-z[(2+ax)*n+a]>=(s(a)-b(a)+s(q)-b(q))/2-1e-7;
 for(int ax=0;ax<2;ax++)for(int a=0;a<n;a++)for(int q=0;q<n;q++)St[ax][a][q]=R[ax][a][q]&&!R[1-ax][a][q]&&!R[1-ax][q][a];
 auto strong=[&](vector<Co>&c,int ax,int a,int q){c.push_back(Rid{rid(ax,a,q)});c.push_back(Rid{rid(1-ax,a,q,1)});c.push_back(Rid{rid(1-ax,q,a,1)});};
 for(int ax=0;ax<2;ax++){D L=ax?1:Lx,H=ax?Lx:1;auto P=[&](int i){return z[(2+ax)*n+i];};auto V=[&](int i){return z[(3-ax)*n+i];};
  // shift: a below c in the other axis
  for(int a=0;a<n;a++)for(int c=0;c<n;c++)if(R[1-ax][a][c]){G0=500+ax+2*(a+10*c);int l=P(a)<=P(c)?a:c,r=l==a?c:a;D w=max(H-s(a)-s(c),1e-4),bs=b(a)+b(c),dx=P(r)-P(l);D Lb=floor(bs/(2*w)*8+.5)/8;for(D Lq:{.5,1.,1.5,2.,Lb}){if(Lq<.5||Lq>60)continue;D mu=max(2*Lq,Lq*Lq);if(Lq*bs-mu*(H-s(a)-s(c))-dx<1e-6)continue;
     put({Rid{rid(1-ax,a,c)},P_(ax,l)-P_(ax,r)},P_(ax,l)-P_(ax,r)+Lq*(B_(a)+B_(c))-mu*(cst(H)-S_(a)-S_(c)),0);}
     if(.5*bs-(H-s(a)-s(c))>1e-6){static const D KQ[5][2]={{.05,.556},{.0866,.606},{.16,.74},{.2,.848},{.2929,1.7072}};bool mp=(ax==1)==(r==c);  // mp: tilts with sign + fit the shift
      for(int j:{a,c})for(int k=0;k<5;k++)if(b(j)<=KQ[k][0]*s(j)+1e-7&&(allow||dx<=.5*s(j)-KQ[k][1]*b(j)+1e-7)){vector<Co> co={Rid{rid(1-ax,a,c)},P_(ax,l)-P_(ax,r),sg(j,!mp),P_(ax,r)-P_(ax,l)-.5*S_(j)+KQ[k][1]*B_(j)};if(k<4)co.push_back(B_(j)-KQ[k][0]*S_(j));
        put(co,.5*(B_(a)+B_(c))-(cst(H)-S_(a)-S_(c)),13);break;}}}
  for(int p=0;p<n;p++)for(int q=0;q<n;q++)if(R[ax][p][q]){Rid rl{rid(ax,p,q)};G0=1+ax+2*(p+10*q);
   {D dv=fabs(V(p)-V(q)),bg=1e-6;for(int bi=0;bi<8;bi++)if(allow||dv<=PR[bi][0]*(s(p)+s(q))+1e-7)if(.5*(s(p)+s(q))-PR[bi][1]*(b(p)+b(q))-(P(q)-P(p))>bg){E dy=P_(1-ax,q)-P_(1-ax,p),lim=PR[bi][0]*(S_(p)+S_(q));put({rl,dy-lim,-1.*dy-lim},P_(ax,p)-P_(ax,q)+.5*(S_(p)+S_(q))-PR[bi][1]*(B_(p)+B_(q)),1);}}
   {D dv=fabs(V(p)-V(q));if(dv<=.5*(s(p)+s(q)))for(int k=0;k<NT;k++)if(b(p)<=TH[k][0]*s(p)+1e-7&&b(q)<=TH[k][0]*s(q)+1e-7){if(.5*(s(p)+s(q))-TH[k][1]*dv-(P(q)-P(p))>1e-6){E dy=P_(1-ax,q)-P_(1-ax,p);if(V(q)<V(p))dy=-1.*dy;
      put({rl,-1.*dy,dy-.5*(S_(p)+S_(q)),B_(p)-TH[k][0]*S_(p),B_(q)-TH[k][0]*S_(q)},P_(ax,p)-P_(ax,q)+.5*(S_(p)+S_(q))-TH[k][1]*dy,1);}}}
   for(int sd=0;sd<2;sd++){int A=sd?q:p,B=sd?p:q;bool left=!sd;D al=s(A)-b(A),pa=left?P(A):L-P(A),e=pa+al/2,C=left?P(B):L-P(B),f=e+s(B)/2-C;
    if(f+.3*b(B)<1e-6&&f+b(B)<1e-6)continue;
    E eA=S_(A)-B_(A),PA=left?P_(ax,A):cst(L)-P_(ax,A),ee=PA+.5*eA,CC=left?P_(ax,B):cst(L)-P_(ax,B),F=ee-CC+.5*S_(B);
    D below=V(B)-V(A)+al/2,above=V(A)+al/2-V(B);E bl=P_(1-ax,B)-P_(1-ax,A)+.5*eA,ab=P_(1-ax,A)+.5*eA-P_(1-ax,B);
    {D bg=1e-6;for(int bi=0;bi<12;bi++)if(allow||(below>=CV[bi][0]*s(B)-1e-7&&above>=CV[bi][0]*s(B)-1e-7))if(f+CV[bi][1]*b(B)-CV[bi][2]*s(B)>bg)put({rl,CV[bi][0]*S_(B)-bl,CV[bi][0]*S_(B)-ab},F+CV[bi][1]*B_(B)-CV[bi][2]*S_(B),2);}
    {D bg=1e-6;for(int bi=0;bi<8;bi++)if(allow||(-below<=PR[bi][0]*s(B)+1e-7&&-above<=PR[bi][0]*s(B)+1e-7))if(f-PR[bi][1]*b(B)>bg)put({rl,-1.*bl-PR[bi][0]*S_(B),-1.*ab-PR[bi][0]*S_(B)},F-PR[bi][1]*B_(B),3);}
    for(int k=0;k<2;k++){D d=k?-above:-below;if(d>=-1e-7&&f>1e-6){E de=k?-1.*ab:-1.*bl;for(int i=0;i<NT;i++)if(b(B)<=TH[i][0]*s(B)+1e-7){if(f-TH[i][1]*d>1e-6)put({rl,-1.*de,B_(B)-TH[i][0]*S_(B)},F-TH[i][1]*de,4);}}if(d<-1e-7)continue;E de=k?-1.*ab:-1.*bl;for(int i=0;i<3;i++)if((allow||d<=CI[i][0]*s(B)+1e-7)&&f-CI[i][1]*d>1e-6)put({rl,-1.*de,de-CI[i][0]*S_(B)},F-CI[i][1]*de,4);}
    // distance to B on the edge that faces A, with the direction of the tilt. o = offset on the side that leans out. A covers [lo,hi]
    for(int sp=0;sp<2;sp++){bool up=((ax==0)==left)==(sp==1);D hi=up?above:below,lo=-(up?below:above);E oh=up?ab:bl,ol=-1.*(up?bl:ab);
     for(int k0=0;k0<(LEV?1:NB);k0++){D BQ[1][7];int k=k0;D (*BR)[7]=::BR;if(LEV){if(s(B)<1e-3)continue;bracket(LEV,b(B)/s(B),BQ[0]);BR=BQ;k=0;}D r=b(B)-0;if(r<BR[k][0]*s(B)-1e-7||r>BR[k][1]*s(B)+1e-7)continue;D cl=.5*s(B)-BR[k][5]*b(B),cu=.5*s(B)-BR[k][6]*b(B);
      vector<Co> br={rl,sg(B,sp)};if(BR[k][0]>0)br.push_back(BR[k][0]*S_(B)-B_(B));if(BR[k][1]<.2928)br.push_back(B_(B)-BR[k][1]*S_(B));E CL=.5*S_(B)-BR[k][5]*B_(B),CU=.5*S_(B)-BR[k][6]*B_(B),F0=F+(BR[k][2]-.5)*S_(B);D f0=f+(BR[k][2]-.5)*s(B);
      if(hi<=cl+1e-7){D tn=hi>=0?BR[k][3]:BR[k][4];if(f0+tn*hi>1e-6){auto c=br;c.push_back(oh-CL);c.push_back(hi>=0?-1.*oh:oh);put(c,F0+tn*oh,12);}}
      if(hi>=cu-1e-7&&lo<=cl+1e-7){for(int q=0;q<2;q++){D tt=q?min(b(B)/max(s(B),1e-9),.29):0;tt=floor(tt*50+.5)/50;if(f+.5*b(B)+tt*b(B)-tt*tt*s(B)/2>1e-6){auto c=br;c.push_back(CU-oh);c.push_back(ol-CL);put(c,F+(.5+tt)*B_(B)-tt*tt/2*S_(B),14);}}}
      if(hi>=cl-1e-7&&lo<=cl+1e-7&&f0+BR[k][3]*cl>1e-6){auto c=br;c.push_back(CL-oh);c.push_back(ol-CL);put(c,F0+BR[k][3]*CL,15);}
      }}
    if(!St[ax][p][q])continue;
    for(int w2=0;w2<2;w2++){D a2=w2?s(A):al,e2=w2?s(A):e,f2=e2+s(B)/2-C;if(f2+b(B)/2<1e-6)continue;E aE=w2?S_(A):eA,F2=(w2?S_(A):ee)-CC+.5*S_(B);vector<Co> c0;strong(c0,ax,p,q);
     if(f2>1e-6&&H-a2<=s(B)/2+1e-7){auto c=c0;c.push_back(cst(H)-aE-.5*S_(B));put(c,F2,5);}
     for(int up=0;up<2;up++){
      for(int U=-1;U<n;U++){if(U>=0&&(U==A||U==B||!(up?St[1-ax][A][U]:St[1-ax][U][A])))continue;
       for(int Q=-1;Q<n;Q++){if(Q>=0&&(Q==A||Q==B||!(up?St[1-ax][B][Q]:St[1-ax][Q][B])))continue;
        D w=H-a2-(U>=0?s(U):0),k=H-a2-(Q>=0?s(Q):0);if(w>(allow?.6:.5)*s(B)+1e-7||k>(allow?.55:.45)*s(B)+1e-7)continue;
        auto cc=[&](){vector<Co> c=c0;if(U>=0)up?strong(c,1-ax,A,U):strong(c,1-ax,U,A);if(Q>=0)up?strong(c,1-ax,B,Q):strong(c,1-ax,Q,B);return c;};
        E W=cst(H)-aE,K=W;if(U>=0)W=W-S_(U);if(Q>=0)K=K-S_(Q);
        if(f2>1e-6&&(allow||(w<=s(B)/3+1e-7&&k<=.45*s(B)+1e-7&&a2<=1.7*s(B)+1e-7))){auto c=cc();c.push_back(W-1/3.*S_(B));c.push_back(K-.45*S_(B));c.push_back(aE-1.7*S_(B));put(c,F2,6);}
        D bg=1e-6;for(int bi=0;bi<7;bi++)if(allow||(w<=SF[bi][0]*s(B)+1e-7&&k<=SF[bi][1]*s(B)+1e-7&&a2<=SF[bi][2]*s(B)+1e-7))if(f2+b(B)/2-SF[bi][3]*w-SF[bi][4]*max(k,0.)>bg){auto c=cc();c.push_back(W-SF[bi][0]*S_(B));c.push_back(aE-SF[bi][2]*S_(B));if(k<=0){c.push_back(K);put(c,F2+.5*B_(B)-SF[bi][3]*W,7);}else{c.push_back(K-SF[bi][1]*S_(B));c.push_back(-1.*K);put(c,F2+.5*B_(B)-SF[bi][3]*W-SF[bi][4]*K,7);}}
       }}}}
   }}
  {static const D KP[5][2]={{.05,.556},{.0866,.606},{.16,.74},{.2,.848},{.2929,1.7072}};
   auto kp=[&](int i,bool&any){for(int k=0;k<4;k++)if(b(i)<=KP[k][0]*s(i)+1e-7)return k;any=true;return 4;};
   for(int a=0;a<n;a++)for(int m1=0;m1<n;m1++)if(R[ax][a][m1])for(int c=0;c<n;c++)if(R[ax][m1][c]){
    for(int d=-1;d<n;d++){if(d>=0&&!R[ax][c][d])continue;int q[4]={a,m1,c,d},k=d<0?3:4;D su=0;for(int i=0;i<k;i++)su+=s(q[i]);if(su<=H+1e-6)continue;
     bool an=false;int K[4];for(int i=0;i<k;i++)K[i]=kp(q[i],an);bool ok=true;for(int i=0;i<k&&ok;i++)for(int j=0;j<i;j++)if(fabs(V(q[i])-V(q[j]))>.5*(s(q[i])+s(q[j]))-KP[K[i]][1]*b(q[i])-KP[K[j]][1]*b(q[j])+1e-7)ok=false;
     if(!ok&&!allow)continue;vector<Co> co;E e=cst(-H);for(int i=0;i<k;i++){e=e+S_(q[i]);if(i)co.push_back(Rid{rid(ax,q[i-1],q[i])});if(K[i]<4)co.push_back(B_(q[i])-KP[K[i]][0]*S_(q[i]));for(int j=0;j<i;j++){E D1=P_(1-ax,q[i])-P_(1-ax,q[j]),M=.5*(S_(q[i])+S_(q[j]))-KP[K[i]][1]*B_(q[i])-KP[K[j]][1]*B_(q[j]);co.push_back(D1-M);co.push_back(-1.*D1-M);}}
     put(co,e,11);}}}
  for(int O=0;O<n;O++){G0=1000+ax+2*O;
   for(int sd=0;sd<2;sd++)for(int a=0;a<n;a++)for(int c=0;c<n;c++){if(a==O||c==O||a==c||!St[1-ax][a][c])continue;if(!(sd?St[ax][O][a]&&St[ax][O][c]:St[ax][a][O]&&St[ax][c][O]))continue;
     D C=sd?L-P(O):P(O);D aa=s(a)-b(a),ac=s(c)-b(c),ea=(sd?L-P(a):P(a))+aa/2,ec=(sd?L-P(c):P(c))+ac/2;if(aa>1.293*s(O)||ac>1.293*s(O))continue;
     if(.5*(ea+ec)-C+.5*s(O)-.5*(H-aa-ac)<1e-6)continue;
     E Aa=S_(a)-B_(a),Ac=S_(c)-B_(c),Ea=(sd?cst(L)-P_(ax,a):P_(ax,a))+.5*Aa,Ec=(sd?cst(L)-P_(ax,c):P_(ax,c))+.5*Ac,CC=sd?cst(L)-P_(ax,O):P_(ax,O);
     vector<Co> co;sd?strong(co,ax,O,a):strong(co,ax,a,O);sd?strong(co,ax,O,c):strong(co,ax,c,O);strong(co,1-ax,a,c);co.push_back(Aa-1.293*S_(O));co.push_back(Ac-1.293*S_(O));
     put(co,.5*(Ea+Ec)-CC+.5*S_(O)-.5*(cst(H)-Aa-Ac),8);}
   for(int a=0;a<n;a++)if(a!=O&&St[ax][a][O])for(int r=0;r<n;r++)if(r!=O&&r!=a&&St[ax][O][r])for(int va=0;va<2;va++)for(int vr=0;vr<2;vr++){
     D al=va?s(a):s(a)-b(a),ar_=vr?s(r):s(r)-b(r),ea=va?s(a):P(a)+al/2,er=vr?s(r):L-P(r)+ar_/2,tot=ea+er+s(O)-L,e=2*H-al-ar_-s(O);if(tot<1e-6)continue;
     E Al=va?S_(a):S_(a)-B_(a),Ar=vr?S_(r):S_(r)-B_(r),Ea=va?S_(a):P_(ax,a)+.5*Al,Er=vr?S_(r):cst(L)-P_(ax,r)+.5*Ar,To=Ea+Er+S_(O)-cst(L),Ee=cst(2*H)-Al-Ar-S_(O);
     vector<Co> c0;strong(c0,ax,a,O);strong(c0,ax,O,r);
     if(e<=0){auto c=c0;c.push_back(Ee);put(c,To,9);}
     else for(int i=0;i<6;i++)if(e<=K3[i][1]*s(O)+1e-7&&tot-K3[i][0]*e>1e-6){auto c=c0;if(i<5)c.push_back(Ee-K3[i][1]*S_(O));c.push_back(-1.*Ee);put(c,To-K3[i][0]*Ee,9);}
     for(int d=0;d<n;d++)if(d!=a&&d!=r&&d!=O&&(St[1-ax][O][d]||St[1-ax][d][O])&&e<=s(d)&&H-al<=s(O)&&H-ar_<=s(O)&&tot-.5*b(O)-.5*(H-s(O)-s(d))>1e-6){auto c=c0;St[1-ax][O][d]?strong(c,1-ax,O,d):strong(c,1-ax,d,O);c.push_back(Ee-S_(d));c.push_back(cst(H)-Al-S_(O));c.push_back(cst(H)-Ar-S_(O));put(c,To-.5*B_(O)-.5*(cst(H)-S_(O)-S_(d)),10);}}
  }
 }}
// slope: b_m <= (H-s_m-s_d)/t + t s_m/2 for a pair related on an axis; shift for a pair related only on one axis is found by the candidates
void slopes(const Node&x,vector<E>&add){const D*z=x.d.zc;for(int ax=0;ax<2;ax++){D H=ax?1:Lx;for(int a=0;a<n;a++)for(int c=0;c<n;c++)if(a!=c&&z[a]>.01){if(!x.rb[rid(ax,a,c)]&&!x.rb[rid(ax,c,a)])continue;
  D g=max(H-z[a]-z[c],1e-6),t=min(max(sqrt(2*g/z[a]),.01),1.);if(z[n+a]>g/t+t*z[a]/2+1e-5){E e=B_(a)+1/t*(S_(a)+S_(c))-t/2*S_(a);e.k=-H/t;add.push_back(e);}}}}
int FR=6;
bool solveF(Node&x,bool full=true){for(int it=0;;it++){if(!solveN(x))return false;vector<E> a;slopes(x,a);
  if(a.empty()&&full&&it<FR){vector<Cand> cs;cands(x,cs,0);for(auto&c:cs)if(c.co.empty()&&c.g>1e-5)a.push_back(c.e);if(a.size()>12)a.resize(12);}
  if(a.empty())return true;for(auto&e:a)x.d.add(e);}}
struct Ch{Node x;bool open;};
int AL=0,RF=0,GM=1;D PW=3,CW=.02;int W=6;long lvc[5];D done=0;long nodes=0,leaves=0,stuck=0;long tagc[20],hist[10];
bool expand(const Node&x,vector<Ch>&best,int&tag){                       // chooses a branching; false if stuck
 const D*z=x.d.zc;D sc=1e300;best.clear();
 auto tryit=[&](vector<vector<Co>> kids,int tg){D q=0;vector<Ch> ch;for(auto&k:kids){Ch c;c.x=x;for(auto&e:k)push(c.x,e);c.open=solveF(c.x,false);if(c.open)q+=pow(c.x.v/x.v,PW);if(q>=sc)return;ch.push_back(move(c));}for(auto&c:ch)if(c.open&&c.x.lit.size()==x.lit.size()&&c.x.rb==x.rb)return;if(q<sc){sc=q;best=move(ch);tag=tg;}};
 for(int a=0;a<n;a++)for(int c=a+1;c<n;c++){vector<vector<Co>> kids;bool pos=false,neg_=false;for(int ax=0;ax<2&&!pos;ax++)for(int o=0;o<2;o++){int e=o?rid(ax,c,a):rid(ax,a,c);if(x.rb[e]){pos=true;break;}if(x.rb[e+400])neg_=true;else if(ax||!o)kids.push_back({Rid{e}});}
   if(!pos&&neg_){if(kids.empty())kids.push_back({cst(1)});tryit(kids,16);return true;}}   // a relation was excluded: one of the others holds
 vector<pair<D,pair<int,int>>> pr;auto g=[&](int i){return (z[i]-z[n+i])/2;};
 for(int a=0;a<n;a++)for(int c=a+1;c<n;c++){if(x.rb[rid(0,a,c)]||x.rb[rid(1,a,c)]||x.rb[rid(1,c,a)])continue;D ov=min(g(a)+g(c)-(z[2*n+c]-z[2*n+a]),g(a)+g(c)-fabs(z[3*n+c]-z[3*n+a]));if(ov>1e-6)pr.push_back({-ov,{a,c}});}
 sort(pr.begin(),pr.end());
 for(int i=0;i<(int)pr.size()&&i<3;i++){int a=pr[i].second.first,c=pr[i].second.second;tryit({{Rid{rid(0,a,c)}},{Rid{rid(0,a,c,1)},Rid{rid(1,a,c)}},{Rid{rid(0,a,c,1)},Rid{rid(1,c,a)}}},17);if(sc==0)return true;}
 if(RF&&!pr.empty())return sc<1e300;
 vector<Cand> cs;cands(x,cs,AL);if(cs.empty()&&pr.empty())cands(x,cs,1);if(cs.empty()&&pr.empty())cands(x,cs,2);
 for(LEV=1;LEV<=3&&cs.empty()&&pr.empty();LEV++){cands(x,cs,0);lvc[LEV]+=!cs.empty();}LEV=0;if(CW>=0)sort(cs.begin(),cs.end(),[](const Cand&a,const Cand&b){return a.co.size()*CW-a.g<b.co.size()*CW-b.g;});else sort(cs.begin(),cs.end(),[](const Cand&a,const Cand&b){return a.viol!=b.viol?a.viol<b.viol:a.co.size()!=b.co.size()?a.co.size()<b.co.size():a.g>b.g;});
 int k=0;vector<int> gs;for(auto&c:cs){if(k>=W)break;if(count(gs.begin(),gs.end(),c.grp)>=GM)continue;gs.push_back(c.grp);k++;vector<vector<Co>> kids;vector<Co> f=c.co;f.push_back(c.e);kids.push_back(f);vector<Co> pre;for(auto&q:c.co){auto h=pre;h.push_back(neg(q));kids.push_back(h);pre.push_back(q);}tryit(kids,c.tag);if(sc==0)break;if(c.co.empty())break;}
 return sc<1e300;}
mt19937_64 rng;
int main(int c,char**v){                                                 // n L T mode count seed W maxdepth
 n=atoi(v[1]);N=5*n;auto fr=[](const char*s){double a,b=1;sscanf(s,"%lf/%lf",&a,&b);return a/b;};Lx=fr(v[2]);T=fr(v[3]);int mode=atoi(v[4]);long cnt=atol(v[5]);rng.seed(atol(v[6]));W=atoi(v[7]);int md=c>8?atoi(v[8]):400;if(c>9)PW=atof(v[9]);if(c>10)CW=atof(v[10]);if(c>11)AL=atoi(v[11]);if(c>12)RF=atoi(v[12]);if(c>13)GM=atoi(v[13]);
 Gs=n==6?(Lx<1.4?vector<D>{1,4/3.,11/6.,2,2+4/9.}:vector<D>{1,70/41.,2,(70/41.+3)/2,1+70/41.}):n==7?vector<D>{1,1.5,2,13/6.,2.5,3}:vector<D>{1,1,1.5,2,2,sqrt(6),sqrt(7),sqrt(8),3};
 for(int ax=0;ax<2;ax++)for(int a=0;a<n;a++)for(int c=0;c<n;c++)for(int g=0;g<2;g++)if(a!=c)RT[rid(ax,a,c,g)]=relE(rid(ax,a,c,g));
 if(getenv("GS")){Gs.clear();char*p=getenv("GS");while(*p){Gs.push_back(strtod(p,&p));if(*p==',')p++;}}   // bounds for 1,2,.. squares in the same rectangle
 Node r;r.d.init();for(int i=0;i<n;i++){E e=B_(i)-.292894*S_(i);r.d.add_(e);r.d.add_(P_(0,i)-cst(Lx));r.d.add_(P_(1,i)-cst(1));r.d.add_(var(4*n+i)-cst(1));for(auto q:{pair<D,D>{.25,0},{.16,.2},{.09,.4},{.36,-.2}}){E t=B_(i)-q.second*S_(i);t.k=-q.first;r.d.add_(t);}
  if(i){E t=P_(0,i-1)-Gg(i-1)-P_(0,i)+Gg(i);r.d.add_(t);}for(int ax=0;ax<2;ax++){E h=.5*S_(i)+.5*B_(i);r.d.add_(h-P_(ax,i));r.d.add_(h+P_(ax,i)-cst(ax?1:Lx));}}
 if(!solveF(r)){puts("closed at the root");return 0;}printf("root excess %.4f\n",r.v);
 auto t0=chrono::steady_clock::now();auto sec=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
 if(mode==0){                                                             // Knuth probes
  D sn=0,sn2=0,ss=0,cost=0;long st=0;D dsum=0;for(long p=0;p<cnt;p++){Node x=r;D w=1,tot=1;int d=0;while(true){vector<Ch> ch;int tg;long l0=nlp;struct Q{D&c;long&n;long l;D&w;~Q(){c+=w*(n-l);}};D w0=w;Q q_{cost,nlp,l0,w0};if(!solveF(x))break;x.d.purge();if(d>=md||!expand(x,ch,tg)){ss+=w;st++;if(st<=6){printf("stuck d=%d v=%.5f s:",d,x.v);for(int i=0;i<n;i++)printf(" %.2f",x.d.zc[i]);printf(" b:");for(int i=0;i<n;i++)printf(" %.2f",x.d.zc[n+i]);printf("\n");}break;}
    d++;vector<int> o;for(int i=0;i<(int)ch.size();i++)if(ch[i].open)o.push_back(i);tot+=w*ch.size();if(o.empty())break;w*=o.size();Node y=move(ch[o[rng()%o.size()]].x);x=move(y);}
   sn+=tot;sn2+=tot*tot;dsum+=d;}
  printf("LP cost %.3g per tree | ",cost/cnt);printf("probes %ld mean nodes %.3g +- %.2g  stuck leaves %.3g (share %.3f) mean depth %.1f  LPs %ld  %.1f s\n",cnt,sn/cnt,sqrt(max(0.,sn2/cnt-sn/cnt*sn/cnt)/cnt),ss/cnt,(D)st/cnt,dsum/cnt,nlp,sec());
 }else{vector<Node> S;S.push_back(r);int pi=c>14?atoi(v[14]):0,pk=c>15?atoi(v[15]):1;     // part pi of pk
   if(pk>1){vector<Node> F=move(S);while(F.size()<400&&!F.empty()){vector<Node> G;for(auto&x:F){if(!solveF(x))continue;x.d.purge();vector<Ch> ch;int tg;if(!expand(x,ch,tg)){G.push_back(x);continue;}for(auto&q:ch)if(q.open)G.push_back(move(q.x));}F=move(G);}
     S.clear();for(size_t i=0;i<F.size();i++)if((int)(i%pk)==pi)F[i].wt=1.*pk/F.size(),S.push_back(move(F[i]));printf("part %d/%d: %zu of %zu start nodes\n",pi,pk,S.size(),F.size());}
   while(!S.empty()&&nodes<cnt){Node x=move(S.back());S.pop_back();nodes++;if(!solveF(x)){leaves++;done+=x.wt;continue;}vector<Ch> ch;int tg;x.d.purge();if(!expand(x,ch,tg)){done+=x.wt;stuck++;hist[min(9,max(0,(int)(-log10(x.v)*2)))]++;if(stuck<=8||stuck%5000==0){printf("stuck v=%.5f",x.v);for(int i=0;i<N;i++)printf(" %.3f",x.d.zc[i]);printf("\n");}continue;}tagc[tg]++;
    sort(ch.begin(),ch.end(),[](const Ch&a,const Ch&b){return a.x.v>b.x.v;});int no=0;for(auto&q:ch)no+=q.open;if(!no)done+=x.wt;for(auto&q:ch)if(q.open){q.x.wt=x.wt/no;S.push_back(move(q.x));}else leaves++;
    if(nodes%20000==0){printf("  done %.4f nodes %ld leaves %ld stack %zu stuck %ld  %.0f s\n",done,nodes,leaves,S.size(),stuck,sec());printf("     now v=%.6f lits %zu rels %zu rows %d:",x.v,x.lit.size(),x.rb.count(),x.d.m);for(int i=0;i<N;i++)printf(" %.3f",x.d.zc[i]);puts("");fflush(stdout);}}
  printf("%s nodes %ld leaves %ld stuck %ld LPs %ld %.1f s | branchings",S.empty()?"FINISHED":"stopped",nodes,leaves,stuck,nlp,sec());for(int i=0;i<18;i++)printf(" %ld",tagc[i]);printf("\nfiner brackets used: %ld %ld %ld",lvc[1],lvc[2],lvc[3]);printf("\nstuck by -2log10(excess):");for(int i=0;i<10;i++)printf(" %ld",hist[i]);puts("");}
}
