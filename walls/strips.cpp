// Theorem 51 (b): ten squares, J of them with tilt < theta ("free"), M=10-J with tilt >= theta ("tilted"). Units 1/3, total 9.
// lower bound for the empty area (wall strips of width w, strips of width q along inner sides of corner squares) against 0.9 - sum (d-0.9)^2.
// boxes for the J free sides; every table entry is a bound for a whole cell.   usage: strips J theta w_min w_max [halvings] [search]
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <map>
#include <array>
#include <algorithm>
#include <cstring>
#include <random>
using namespace std; typedef double D;
const int NL=41,NT=40,NY=12; int J,M; D th,w,h,q,om,lam[NL],DS=.35;
// area below height e of a square whose chord at height y above its lowest point is at most min(y/m,K,(T-y)/m)
D area(D e,D m,D K,D T){ if(e<=0)return 0; e=min(e,T); if(m<1e-12)return K*e; D p=min(K*m,T/2),r; if(e<=p)return e*e/(2*m); r=p*p/(2*m); D b=T-p; if(e<=b)return r+(p/m)*(e-p); r+=(p/m)*(b-p); return r+((T-b)*(T-b)-(T-e)*(T-e))/(2*m);}
D sq2(int i,int n){D x=(D)i/n;return x*x;}
struct Cell{D d0,d1;};
D vup(D d0,D d1,D t0,D t1,D y0){D m=sin(t0)*cos(t0);return area(w-y0,m,d1/cos(t1),d1*(sin(t1)+cos(t1)));}   // y0 = lower end
D chlo(D d0,D d1,D t0,D t1,D y0,D y1){D m=sin(t1)*cos(t1),a=h-y1,b=h-y0;D r=min(d0/cos(t0),(d0*(sin(t0)+cos(t0))-b)/max(m,1e-12));r=min(r,a/max(m,1e-12));return max(0.,r);}
struct Tab{D c;D a[NL];};
map<int,array<D,NL>> phiC[40];
#define phi phiC[cf]
int cf=0,ncf=1;D CW[40],CH[40]; const D GH=.005;
const array<D,NL>&Phi(int k){ // g in [k*2GH-GH, k*2GH+GH]
  auto it=phi.find(k);if(it!=phi.end())return it->second; array<D,NL> r;r.fill(-1e9);D gm=2*GH*k;
  const int ND=900,Nt=24,Ny=14;
  for(int i=0;i<ND;i++){D d0=.002*i,d1=d0+.002,x=max(0.,max(d0-.9+gm-GH,-(d1-.9+gm+GH))),co=.5*x*x;
   for(int j=0;j<Nt;j++){D t0=th+(M_PI/4-th)*sq2(j,Nt),t1=th+(M_PI/4-th)*sq2(j+1,Nt);
    for(int y=0;y<Ny;y++){D y0=w*sq2(y,Ny),y1=w*sq2(y+1,Ny),v=vup(d0,d1,t0,t1,y0)-co,c=chlo(d0,d1,t0,t1,y0,y1);for(int l=0;l<NL;l++)r[l]=max(r[l],v-lam[l]*c);}}}
  return phi[k]=r;}
// tables for a free square with side in a cell. type 0: one wall. type 1+m+3*r: at a corner, m inner strips alive, r=1 shortened windows
map<array<long,7>,Tab> tbC[40];
#define tb tbC[cf]
// type: 0 one wall; otherwise 1+m+3*r+6*nb+18*op: corner, m inner strips alive, r shortened windows, nb first squares at the next corners, op one at the opposite corner
// bk: the largest bonus of a strip of the other corner squares is at most bk/1000
D bonmax(D d1){return max(0.,(d1-w)*q/2-q*q/tan(th)/4);}
// room E=d1+sg/100 for its extent; em/100: largest room of the others
const Tab& tabf(D d0,D d1,int type,int bk,int sg,int em){
  if(type==0||(type-1)%3==0&&type<7)bk=sg=em=0; if(type<19)em=0; array<long,7> key={lround(d0*1e6),lround(d1*1e6),type,bk,sg,em,type&&bk?lround(q*1e4):0};D E=d1+sg/100.,O=3-em/100.;auto it=tb.find(key);if(it!=tb.end())return it->second;
  Tab T;T.c=-1e9;for(int l=0;l<NL;l++)T.a[l]=-1e9;
  for(int j=0;j<NT;j++){D t0=th*sq2(j,NT),t1=th*sq2(j+1,NT);
    if(type==0){for(int y=0;y<NY;y++){D y0=w*sq2(y,NY),y1=w*sq2(y+1,NY),v=vup(d0,d1,t0,t1,y0),c=chlo(d0,d1,t0,t1,y0,y1);T.c=max(T.c,v);for(int l=0;l<NL;l++)T.a[l]=max(T.a[l],v-lam[l]*c);}continue;}
    int z=type-1,m=z%3,r=z/3%2,nb=z/6%3,op=z/18;D BB=bk/1000.;D bon=0,rho=th-t1;
    if(m&&rho>1e-6&&q<=DS*sin(rho)){D L=d0-(w+q*sin(t1))/cos(t1)-(r?q:0);bon=L*q/2-q*q/tan(rho)/4;
      // squares that cross the line of the side beyond its inner end: at most a triangle with angle rho at the inner corner (cut off at distance q if the window is shortened)
      D ct=1/tan(rho),z=r?max(0.,q*ct-q):q*ct;bon-=z*z/ct/2;}
    D mc=1e9;for(int y=0;y<NY;y++)mc=min(mc,chlo(d0,d1,t0,t1,w*sq2(y,NY),w*sq2(y+1,NY)));
    D best=-1e9,u1=d1*(sin(t1)+cos(t1));
    for(int x=0;x<NY;x++)for(int y=0;y<=x;y++){D x0=w*sq2(x,NY),x1=w*sq2(x+1,NY),y0=w*sq2(y,NY),y1=w*sq2(y+1,NY);
      D com=d0>=sqrt(2.)*w?max(0.,(w-x1)*(w-y1)-d1*sin(t1)*(w-y0)-(w-x0)*(w-x0)*tan(t1)/2):0;
      if(d0>=sqrt(2.)*w)com=max(com,0.);
      D com2=d0>=sqrt(2.)*w?max(0.,(w-x1)*(w-y1)-d1*sin(t1)*(w-x0)-(w-y0)*(w-y0)*tan(t1)/2):0; // other sense of the tilt
      D un=vup(d0,d1,t0,t1,y0)+vup(d0,d1,t0,t1,x0)-min(com,com2);
      // flush position covers most
      D ex=x1+u1,ey=y1+u1;int k=0;D pay=0;
      if(ex>E)k++; if(ey>E)k++; k=min(k,nb); pay+=2*k*BB; bool lost=k>0; if(op&&min(ex,ey)>E)lost=true; if(op&&min(ex,ey)>O-q)pay+=2*BB;
      // the same at the end near the wall; the window starts at distance >= gap2 from that corner
      D bb=0;if(bon>0){D ct=1/tan(rho),gap2=max(0.,w-x1-d1*sin(t1)-q*sin(t1)),z=max(0.,q*ct-gap2);bb=max(0.,bon-z*z/ct/2);}
      D val=un-(lost?0:m)*bb+pay; best=max(best,val/2);}
    T.c=max(T.c,best);for(int l=0;l<NL;l++)T.a[l]=max(T.a[l],best-lam[l]*mc);}
  return tb[key]=T;}
struct Asg{int J;vector<array<int,5>> v;};
vector<array<int,5>> asg; // codes 0 none,1..4 wall,5..8 corner j,j+1
void gen(){int n=1;for(int i=0;i<J;i++)n*=9;for(int c=0;c<n;c++){array<int,5>a{};int x=c;for(int i=0;i<J;i++){a[i]=x%9;x/=9;}
  // up to rotation: the first square that is at a wall or corner has index 0
  int f=-1;for(int i=0;i<J&&f<0;i++)if(a[i])f=a[i];if(f>0&&f!=1&&f!=5)continue;asg.push_back(a);}}
D bound1(const Cell*c,array<int,5>*wh=0){
  D s0=0,s1=0,V=0;for(int i=0;i<J;i++){s0+=c[i].d0-.9;s1+=c[i].d1-.9;D x=max(0.,max(c[i].d0-.9,.9-c[i].d1));V+=x*x;}
  D g0=s0/M,g1=s1/M,gg=(g0<=0&&g1>=0)?0:min(g0*g0,g1*g1);if(V+M*gg>.9)return 1;
  int k0=(int)floor((g0+GH)/(2*GH)),k1=(int)floor((g1+GH)/(2*GH)); array<D,NL>P;P.fill(-1e9);for(int k=k0;k<=k1;k++){auto&r=Phi(k);for(int l=0;l<NL;l++)P[l]=max(P[l],r[l]);}
  D base[11][NL];for(int n=0;n<=10;n++)for(int l=0;l<NL;l++)base[n][l]=n*P[l]+3*lam[l];
  const Tab*tt[5][7];memset(tt,0,sizeof tt);
  static D memo[300000];static int stamp[300000];static int st=0;st++;static int par[300000];
  D worst=1e9;bool big=g1>.2;
  for(auto&a:asg){
    bool ok=true;int first[5]={0};int nf=0;
    for(int i=0;i<J&&ok;i++)if(a[i]>=5){bool f=true;for(int j=0;j<J;j++)if(j!=i&&a[j]==a[i]){
        if(c[min(i,j)==i?i:j].d0<0){} D lo=min(c[i].d0,c[j].d0),hi=max(c[i].d1,c[j].d1);if(lo>hi/sqrt(8.)+w){ok=false;break;} if(j<i)f=false;} first[i]=f;nf+=f;}
    if(!ok)continue;
    int type[5];int oth=J-nf;int m=big||q==0?0:max(0,2-oth);D bm=0;int occ[4]={0};
    for(int i=0;i<J;i++)if(first[i]){bm=max(bm,bonmax(c[i].d1));occ[a[i]-5]=1;} D sg=.3,em=0;
    for(int i=0;i<J;i++)if(first[i])for(int j=0;j<J;j++)if(j!=i&&first[j])sg=min(sg,(3-2*q-c[i].d1-c[j].d1)/2);
    if(sg<0)m=0; int isg=m?(int)floor(sg*50+1e-9)*2:0;for(int i=0;i<J;i++)if(first[i])em=max(em,c[i].d1+isg/100.);if(em+q>3-w-.01)m=0;if(!m)isg=0;
    int iem[5];for(int i=0;i<J;i++){D e=0;for(int j=0;j<J;j++)if(j!=i)e=max(e,c[j].d1+isg/100.);iem[i]=m?(int)ceil(e*50)*2:0;} int bk=m?(int)ceil(bm*200)*5:0;
    for(int i=0;i<J;i++){if(!a[i])type[i]=0;else if(a[i]<5)type[i]=1;else {int p=a[i]-5;type[i]=first[i]?(m?2+m+3*(oth>0)+6*(occ[(p+1)%4]+occ[(p+3)%4])+18*occ[(p+2)%4]:2):2;}}  // code: 1+type of tabf; 0 absent
    D tot=0;
    for(int j=0;j<4;j++){int key=0;for(int i=0;i<J;i++){int on=a[i]==j+1||(a[i]>=5&&(a[i]-5==j||(a[i]-4)%4==j));int cc=!on?0:type[i]<=2?type[i]:3+(type[i]-2)/6;key=key*9+cc;}
      key=key*3+m; if(key>=300000)abort(); bool share=true;
      if(!share||stamp[key]!=st||par[key]!=isg*1000+bk){par[key]=isg*1000+bk;stamp[key]=st;D C=0;D A[NL]={0};for(int i=0;i<J;i++){int on=a[i]==j+1||(a[i]>=5&&(a[i]-5==j||(a[i]-4)%4==j));if(!on)continue;const Tab&T=tabf(c[i].d0,c[i].d1,type[i]-1,bk,isg,iem[i]);C+=T.c;for(int l=0;l<NL;l++)A[l]+=T.a[l];}
        D best=-1e9;for(int n=0;n<=M;n++){D v=n*om+C;for(int l=0;l<NL;l++)v=min(v,base[n][l]+A[l]);best=max(best,v);}memo[key]=best;}
      tot+=memo[key];}
    if(-tot<worst){worst=-tot;if(wh)*wh=a;}
  }
  return 12*w-4*w*w+worst-.9+V+M*gg;}
void setcfg(int i){cf=i;w=CW[i];h=CH[i];om=w*w/(2*sin(th)*cos(th));for(int l=0;l<NL;l++)lam[l]=w*2.5*l/(NL-1);}
D boundq(const Cell*c,array<int,5>*wh=0){D b=-1e9;static D last=.1;D qs[]={last,0,.025,.05,.075,.1,.125,.15,.175,.2};array<int,5>x{};
  for(int i=0;i<10;i++){if(i&&qs[i]==qs[0])continue;q=qs[i];D f=bound1(c,&x);if(f>b){b=f;last=q;if(wh)*wh=x;}if(b>1e-6&&!wh)return b;if(b<-.1&&i>4)break;}return b;}
D bound(const Cell*c,array<int,5>*wh=0){static int lastc=0;D b=-1e9;array<int,5>x{};int l0=lastc;for(int i=0;i<ncf;i++){int k=i==0?l0:(i<=l0?i-1:i);setcfg(k);D f=boundq(c,&x);if(f>b){b=f;lastc=k;if(wh)*wh=x;}if(b>1e-6)return b;}return b;}
int main(int n,char**v){J=atoi(v[1]);M=10-J;th=atof(v[2])*M_PI/180;D w0=atof(v[3]),w1=atof(v[4]);int maxl=n>5?atoi(v[5]):8;bool search=n>6;ncf=0;
  for(D a=w0;a<=w1+1e-9;a+=.01)for(D b:{.4,.45,.5}){if((3-2*a)/sqrt(2.)<1.8)continue;CW[ncf]=a;CH[ncf++]=b;}
  gen();
  if(J==0){D f=bound(0);printf("J 0 theta %s w in [%s,%s]: %s margin %.2e\n",v[2],v[3],v[4],f>1e-6?"closed":"OPEN",f);return f<=1e-6;}
  if(search){mt19937 R(1);uniform_real_distribution<D>U(0,1);normal_distribution<D>N;D bb=1e9;Cell B[5];array<int,5>ba{};
    for(int rep=0;rep<6;rep++){Cell c[5];for(int i=0;i<J;i++){D x=.8+.4*U(R);c[i]={x,x};}sort(c,c+J,[](Cell a,Cell b){return a.d0>b.d0;});D f=bound(c);
      for(int it=0;it<250;it++){Cell e[5];D s=.15*pow(.02,it/250.);for(int i=0;i<J;i++){D x=c[i].d0+(U(R)<.5?s*N(R):0);x=min(1.8,max(.01,x));e[i]={x,x};}sort(e,e+J,[](Cell a,Cell b){return a.d0>b.d0;});D g=bound(e);if(g<f){f=g;copy(e,e+5,c);}if(tb.size()>200000)tb.clear();}
      if(f<bb){bb=f;copy(c,c+5,B);bound(B,&ba);}}
    printf("J %d th %s min %.4f at",J,v[2],bb);for(int i=0;i<J;i++)printf(" %.3f(%d)",B[i].d0,ba[i]);puts("");return 0;}
  // proof: sides sorted, d_1>=d_2>=...
  struct Bx{Cell c[5];int l;};vector<Bx>s;Bx r;for(int i=0;i<J;i++)r.c[i]={0,1.8};r.l=0;s.push_back(r);long cnt=0,op=0;D low=1;
  while(!s.empty()){Bx b=s.back();s.pop_back();cnt++;D f=bound(b.c);if(f>1e-6){low=min(low,f);continue;}
    int i=0;for(int j=1;j<J;j++)if(b.c[j].d1-b.c[j].d0>b.c[i].d1-b.c[i].d0+1e-12)i=j;
    if(b.c[i].d1-b.c[i].d0<1.8/(1<<maxl)*1.0001){if(!op++){printf("OPEN %.5f",f);for(int k=0;k<J;k++)printf(" [%.4f,%.4f]",b.c[k].d0,b.c[k].d1);puts("");}if(op>0)break;continue;}
    D m=(b.c[i].d0+b.c[i].d1)/2;Bx x=b,y=b;x.c[i].d1=m;y.c[i].d0=m;for(Bx*z:{&x,&y}){bool ok=true;for(int k=0;k+1<J;k++)if(z->c[k].d1<z->c[k+1].d0+1e-12&&z->c[k].d1<=z->c[k+1].d0)ok=false;if(ok)s.push_back(*z);}
    if(cnt%200000==0){fprintf(stderr,"%ld stack %zu\n",cnt,s.size());}}
  printf("J %d theta %s w in [%s,%s]: boxes %ld %s smallest margin %.2e\n",J,v[2],v[3],v[4],cnt,op?"OPEN":"closed",low);return op>0;}
