// Theorem 50: two tilted squares of side at most 1 (units 1/3), eight upright ones. Is a total above 9 possible for tilts in a box [t1lo,t1hi]x[t2lo,t2hi]?
// Cases: which grid lines meet which square (hits), then the axis or side that separates each pair. Every case is closed by multipliers of linear
// inequalities that are tested at 5 or 9 points of the box of tilts (floating point). If they fail, the box is halved or the case is split further.
// Before a case is closed the multipliers are compared with the original inequalities ("drift" counts tables that had to be rebuilt).
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <cstring>
#include <vector>
#include <algorithm>
#include <ctime>
#include <functional>
using namespace std;typedef double D;
const int NU=8,NV=3*NU+6+2,MR=230,PD=40;
static inline int X(int i){return 3*i;}static inline int Y(int i){return 3*i+1;}static inline int W(int i){return 3*i+2;}
static inline int CX(int p){return 24+3*p;}static inline int CY(int p){return 25+3*p;}static inline int CK(int p){return 26+3*p;}const int AA=30,BB=31;
struct Row{D a[NV];D b;Row(){memset(a,0,sizeof a);b=0;}};
struct Tab{int m;alignas(64) D z[NV+1];int nb[NV];int bas[MR];int pos[NV];alignas(64) D a[MR][PD];
 void copy(const Tab&o){memcpy(this,&o,offsetof(Tab,a)+sizeof(D)*PD*o.m);}};
D GOAL;long lps=0,nodes=0,leaves=0,types=0;D best=0;clock_t T0;D TL;bool stopf=false;
void pivot(Tab&T,int r,int c){D p=1/T.a[r][c];D*R=T.a[r];for(int j=0;j<=NV;j++)R[j]*=p;R[c]=p;for(int i=0;i<T.m;i++)if(i!=r){D f=T.a[i][c];if(f!=0){D*A=T.a[i];for(int j=0;j<=NV;j++)A[j]-=f*R[j];A[c]=-f*p;}}D f=T.z[c];if(f!=0){for(int j=0;j<=NV;j++)T.z[j]-=f*R[j];T.z[c]=-f*p;}int e=T.nb[c],l=T.bas[r];T.nb[c]=l;T.bas[r]=e;if(e<NV)T.pos[e]=r;if(l<NV)T.pos[l]=-(c+1);}
int ADDID=0;long purged=0,rowsum=0,rown=0;
void add(Tab&T,const Row&w){if(T.m>=MR-1){puts("overflow");exit(1);}D*R=T.a[T.m];for(int j=0;j<=NV;j++)R[j]=0;R[NV]=w.b;for(int v=0;v<NV;v++){D f=w.a[v];if(f==0)continue;if(T.pos[v]<0)R[-T.pos[v]-1]+=f;else{D*A=T.a[T.pos[v]];for(int j=0;j<NV;j++)R[j]-=f*A[j];R[NV]-=f*A[NV];}}T.bas[T.m]=1000+ADDID;T.m++;}
bool feas(Tab&T){lps++;for(int it=0;it<800;it++){if(T.z[NV]<=GOAL)return false;int r=-1;D w=-1e-8;for(int i=0;i<T.m;i++)if(T.a[i][NV]<w){w=T.a[i][NV];r=i;}if(r<0)return true;int c=-1;D q=1e99;for(int j=0;j<NV;j++){D v=T.a[r][j];if(v<-1e-7){D x=T.z[j]/-v;if(x<q-1e-13||(x<q+1e-13&&(c<0||v<T.a[r][c]))){q=x;c=j;}}}if(c<0)return false;pivot(T,r,c);}puts("cycling");return true;}
D val(const Tab&T,int v){return T.pos[v]<0?0:T.a[T.pos[v]][NV];}
struct Box{D c[2],h[2];};
struct Geo{D th[2],HB[2],NX[2][4],NY[2][4],PP,WS[2];void set(D a,D b){th[0]=a;th[1]=b;for(int p=0;p<2;p++){HB[p]=(fabs(cos(th[p]))+fabs(sin(th[p])))/2;for(int q=0;q<4;q++){NX[p][q]=cos(th[p]+q*M_PI/2);NY[p][q]=sin(th[p]+q*M_PI/2);}WS[p]=1+fabs(sin(2*th[p]))/20;}PP=(fabs(cos(a-b))+fabs(sin(a-b)))/2;}} G0;
struct Desc{int ty,i,j,k,q;}; // 0 const row index, 1 P box wall, 2 upright i vs P p option k, 3 PP option k, 4 line row, 5 area cut
vector<Desc> DR;vector<Row> CR0;vector<vector<D>> AC;struct LR{Row r;bool in[2];};vector<LR> LRs;D KH[2];
// a code: 1,2,4,3,6 lines met; 8+l gap
static int cnt(int q){return q>=8?0:__builtin_popcount(q);}
static int lo(int q){return q>=8?q-8:(q&1?0:q&2?1:2);}static int hi(int q){return q>=8?q-9:(q&4?2:q&2?1:0);}
static D key(int q){return q>=8?q-8.5:lo(q);}
struct St{int cu[NU][2];int cp[2][2];int n;signed char sp[NU][NU];signed char pt[NU][2];signed char pp;bool cov[9];int need;}; // cu codes of placed uprights
Row gen(const Desc&d,const Geo&g){if(d.ty==0)return CR0[d.i];Row r;
 if(d.ty==1){int p=d.i,f=d.j;r.a[CX(p)+f]=d.k;r.a[CK(p)]=g.HB[p];r.b=d.k>0?3:0;return r;}
 if(d.ty==2){int i=d.i,p=d.j,k=d.k;if(k<4){D s=k%2?-1:1;int f=k<2?0:1,c=k<2?CX(p):CY(p);r.a[3*i+f]=s;if(k%2==0)r.a[W(i)]=1;r.a[c]=-s;r.a[CK(p)]=g.HB[p];return r;}
  int q=k-4;D nx=g.NX[p][q],ny=g.NY[p][q];r.a[X(i)]=-nx;r.a[Y(i)]=-ny;r.a[W(i)]=-(min(nx,0.)+min(ny,0.));r.a[CX(p)]=nx;r.a[CY(p)]=ny;r.a[CK(p)]=.5;return r;}
 if(d.ty==3){int k=d.k,p=k<4?0:1,o=1-p,q=k%4;D nx=g.NX[p][q],ny=g.NY[p][q];r.a[CX(p)]=nx;r.a[CY(p)]=ny;r.a[CX(o)]=-nx;r.a[CY(o)]=-ny;r.a[CK(p)]=.5;r.a[CK(o)]=g.PP;return r;}
 if(d.ty==4){r=LRs[d.i].r;for(int p=0;p<2;p++)if(LRs[d.i].in[p])r.a[CK(p)]=1/(2*g.HB[p]+1);return r;}
 if(d.ty==6){for(int i=0;i<NU;i++)r.a[W(i)]=1;for(int p=0;p<2;p++)r.a[CK(p)]=p==d.i?1/(2*g.HB[p]):1;r.b=9;return r;} // Theorem 37 with the inner upright square of P_i
 const vector<D>&x=AC[d.i];r.b=9;for(int i=0;i<NU+2;i++){int v=i<NU?W(i):CK(i-NU);D w=i<NU?1:g.WS[i-NU];r.a[v]=2*w*x[i];r.b+=w*x[i]*x[i];}return r;}
void push(Tab&T,const Desc&d){DR.push_back(d);ADDID=(int)DR.size()-1;add(T,gen(d,G0));}
D nbound(int id){if(id<1000)return id<30&&id%3==2?2:3;int i=id-1000;return i==0?9.5:DR[i].ty==5?18:3;}
// delete rows that cannot become violated
void purge(Tab&T){D U[NV];for(int j=0;j<NV;j++)U[j]=nbound(T.nb[j]);rown++;rowsum+=T.m;for(int i=0;i<T.m;){if(T.bas[i]>=1000){D s=T.a[i][NV];const D*A=T.a[i];for(int j=0;j<NV;j++)s-=max(A[j],0.)*U[j];if(s>1e-7){T.m--;if(i<T.m){memcpy(T.a[i],T.a[T.m],sizeof(D)*PD);T.bas[i]=T.bas[T.m];if(T.bas[i]<NV)T.pos[T.bas[i]]=i;}purged++;continue;}}i++;}}
void addc(Tab&T,const Row&r){CR0.push_back(r);push(T,{0,(int)CR0.size()-1,0,0,0});}
struct Mark{size_t d,c,a,l;};Mark mark(){return {DR.size(),CR0.size(),AC.size(),LRs.size()};}void back(const Mark&m){DR.resize(m.d);CR0.resize(m.c);AC.resize(m.a);LRs.resize(m.l);}
D GL=9;long certs=0,cfail=0,splits=0,rebuilt=0;D MARG;int infr;
// dual simplex; returns 0: bound<=goal, 1: feasible, 2: infeasible (row infr)
long cyc=0;bool CYC=false;
int lpx(Tab&T,D goal){lps++;for(int it=0;it<1500;it++){if(T.z[NV]<=goal)return 0;int r=-1;D w=-1e-8;if(it<250){for(int i=0;i<T.m;i++)if(T.a[i][NV]<w){w=T.a[i][NV];r=i;}}else{static unsigned long rs=88172645463325252ULL;int c0=0;for(int i=0;i<T.m;i++)if(T.a[i][NV]<-1e-8){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;if(rs%++c0==0)r=i;}}if(r<0)return 1;int c=-1;D q=1e99;for(int j=0;j<NV;j++){D v=T.a[r][j];if(v<-1e-7){D x=T.z[j]/-v;if(x<q-1e-13||(x<q+1e-13&&(c<0||v<T.a[r][c]))){q=x;c=j;}}}if(c<0){infr=r;return 2;}pivot(T,r,c);}cyc++;CYC=true;return 1;}
// does the certificate (basis of T) hold on the box?
long drift=0;bool DRIFT=false;D worstd=0;
bool cert(const Tab&T,int st,const Box&B){certs++;DRIFT=false;D dl=max(B.h[0],B.h[1]);D safe=.5*dl*dl+1e-6;
 D lam=0;if(st==2){D v=-T.a[infr][NV];lam=max(0.,(T.z[NV]-(GL-.25)))/v;if(lam>200)lam=max(0.,min(200.,(T.z[NV]-(GL-.03))/v*1.5));}
 // identity: T = B0 - sum Z_j N_j ; N_j: nonbasic variables and slacks at the tilt G0
 D Z0[NV+1];for(int j=0;j<=NV;j++)Z0[j]=T.z[j]+(lam?lam*T.a[infr][j]:0);
 {// the identity is checked with the original inequalities
  D c[NV+1];for(int v=0;v<NV;v++)c[v]=(v<24?(v%3==2):v<30?((v-24)%3==2):0);c[NV]=0;auto acc=[&](int i,D y){if(y==0)return;if(DR[i].ty==0){const Row&R=CR0[DR[i].i];for(int v=0;v<NV;v++)c[v]-=y*R.a[v];c[NV]+=y*R.b;}else{Row R=gen(DR[i],G0);for(int v=0;v<NV;v++)c[v]-=y*R.a[v];c[NV]+=y*R.b;}};
  for(int j=0;j<NV;j++){if(T.nb[j]>=1000)acc(T.nb[j]-1000,Z0[j]);else c[T.nb[j]]+=Z0[j];}if(lam>0){if(T.bas[infr]>=1000)acc(T.bas[infr]-1000,lam);else c[T.bas[infr]]+=lam;}
  D e=fabs(c[NV]-Z0[NV]);for(int v=0;v<NV;v++)e=max(e,fabs(c[v]));if(e>1e-7){drift++;DRIFT=true;return false;}worstd=max(worstd,e);}
 int col[NV+1],id[NV+1],np=0;Row R0[NV+1];for(int j=0;j<NV;j++)if(T.nb[j]>=1000&&DR[T.nb[j]-1000].ty){col[np]=j;id[np]=T.nb[j]-1000;R0[np]=gen(DR[id[np]],G0);np++;}
 int nq=np;if(lam>0&&T.bas[infr]>=1000&&DR[T.bas[infr]-1000].ty){col[nq]=-1;id[nq]=T.bas[infr]-1000;R0[nq]=gen(DR[id[nq]],G0);nq++;}
 static const int SX[9]={0,1,1,-1,-1,1,-1,0,0},SY[9]={0,1,-1,1,-1,0,0,1,-1};int ns=dl>.03?9:5;
 for(int s=0;s<ns;s++){Geo g;g.set(B.c[0]+SX[s]*B.h[0],B.c[1]+SY[s]*B.h[1]);D Z[NV+1];memcpy(Z,Z0,sizeof Z);D dA[NV+1][NV+1];for(int q=0;q<nq;q++){Row r=gen(DR[id[q]],g);for(int v=0;v<NV;v++)dA[q][v]=R0[q].a[v]-r.a[v];dA[q][NV]=r.b-R0[q].b;}
  D y[NV+1];for(int q=0;q<nq;q++)y[q]=q<np?Z[col[q]]:lam;D dy[NV+1];memcpy(dy,y,sizeof dy);D left=0;
  for(int it=0;it<4;it++){D e[NV+1]={0};for(int q=0;q<nq;q++)if(dy[q]!=0)for(int v=0;v<=NV;v++)e[v]+=dy[q]*dA[q][v];
   Z[NV]+=e[NV];D mx=0;for(int v=0;v<NV;v++)mx=max(mx,fabs(e[v]));if(it==3||mx<1e-10){for(int v=0;v<NV;v++)left+=fabs(e[v])*3;break;}
   for(int v=0;v<NV;v++)if(e[v]!=0){if(T.pos[v]<0)Z[-T.pos[v]-1]-=e[v];else{const D*A=T.a[T.pos[v]];D ev_=e[v];for(int j=0;j<NV;j++)Z[j]+=ev_*A[j];Z[NV]+=ev_*A[NV];}}
   for(int q=0;q<np;q++){dy[q]=Z[col[q]]-y[q];y[q]=Z[col[q]];}for(int q=np;q<nq;q++)dy[q]=0;}
  D b=Z[NV]+left;for(int j=0;j<NV;j++)if(Z[j]<0){int id_=T.nb[j]-1000;b-=Z[j]*(id_<0?(T.nb[j]<30&&T.nb[j]%3==2?2:3):id_==0?9.5:DR[id_].ty==5?18:DR[id_].ty==0&&CR0[DR[id_].i].b==0?3:3);}
  if(b>GL-safe){cfail++;return false;}}
 return true;}
D val(const Tab&T,int v);
int CR=3;D SPL=.3,ABSM=.03; // near 9: branch first, then split the box
// 0 closed on the box, 1 alive, 2 split the box
bool XOK=false;D XO[NV];long soft=0;int cert2(const Box&B,Tab&T0);long moved=0;D R3=.02;
void build(Tab&T);long redo=0;int alive1(Tab&T,const Box&B);
int alive(Tab&T,const Box&B){XOK=false;CYC=false;int a=alive1(T,B);if(CYC){CYC=false;redo++;build(T);a=alive1(T,B);if(CYC){CYC=false;DRIFT=false;return 2;}}if(DRIFT){redo++;DRIFT=false;build(T);a=alive1(T,B);if(DRIFT){DRIFT=false;a=2;}}if(a==1&&!XOK){bool bad=false;for(int v=0;v<NV;v++){D x=val(T,v);if(x<-1e-5||x>3.001)bad=true;}if(bad){redo++;build(T);a=alive1(T,B);DRIFT=false;if(a==1)for(int v=0;v<NV;v++)if(val(T,v)<-1e-5||val(T,v)>3.001)a=2;}}return a;}
int alive1(Tab&T,const Box&B){D dl=max(B.h[0],B.h[1]);D saf=.5*dl*dl+1e-5;
 for(int r=0;;r++){int st=lpx(T,GL-min(.3,.01+.6*dl));
  if(st==1){D z=T.z[NV];
   if(r<CR&&T.m<=MR-60){vector<D>x(NU+2);D a=0;for(int i=0;i<NU+2;i++){int v=i<NU?W(i):CK(i-NU);x[i]=val(T,v);a+=(i<NU?1:G0.WS[i-NU])*x[i]*x[i];}if(a>9.02){AC.push_back(x);push(T,{5,(int)AC.size()-1,0,0,0});continue;}}
   if(z>GL-saf)return 1;if(cert(T,0,B))return 0;if(DRIFT)return 2;if(z>GL-max(ABSM,SPL*dl)-saf)return 1;return cert2(B,T);}
  if(cert(T,st,B))return 0;if(DRIFT)return 2;
  if(st==2)return cert2(B,T);
  st=lpx(T,GL-.6);if(st==1){D z=T.z[NV];if(z>GL-saf)return 1;if(cert(T,0,B))return 0;if(DRIFT)return 2;if(z>GL-max(ABSM,SPL*dl)-saf)return 1;return cert2(B,T);}
  if(cert(T,st,B))return 0;if(DRIFT)return 2;return cert2(B,T);}}
extern Tab*ROOT;void rootz(Tab&T);
void build(Tab&T){rebuilt++;rootz(T);for(size_t i=1;i<DR.size();i++){ADDID=i;add(T,gen(DR[i],G0));if(i%12==0){if(lpx(T,-1e9)==1&&i%24==0)purge(T);}}}
D val(const Tab&T,int v);long c2=0,c2ok=0;
void multip(const Tab&T,int st,vector<D>&y){y.assign(DR.size(),0);D lam=0;if(st==2){D v=-T.a[infr][NV];lam=max(0.,(T.z[NV]-(GL-.25)))/v;if(lam>200)lam=max(0.,min(200.,(T.z[NV]-(GL-.03))/v*1.5));}for(int j=0;j<NV;j++)if(T.nb[j]>=1000)y[T.nb[j]-1000]=max(0.,T.z[j]+(st==2?lam*T.a[infr][j]:0));if(st==2&&T.bas[infr]>=1000)y[T.bas[infr]-1000]+=lam;}
D evalb(const vector<D>&y,D a,D b_){Geo g;g.set(a,b_);D res[NV],b=0;for(int v=0;v<NV;v++)res[v]=(v<24?(v%3==2):v<30?((v-24)%3==2):0);for(size_t i=0;i<y.size();i++)if(y[i]>0){Row R=gen(DR[i],g);b+=y[i]*R.b;for(int v=0;v<NV;v++)res[v]-=y[i]*R.a[v];}for(int v=0;v<NV;v++)if(res[v]>0)b+=res[v]*(v>=30?1:v<24?(v%3==2?2:3):((v-24)%3==2?KH[(v-24)/3]:3));return b;}
// multipliers solved at the four corners of the box and interpolated in between
D SOFT=getenv("SOFT")?atof(getenv("SOFT")):0;
long c3=0,c3ok=0;
// all inequalities relaxed by their largest change on the box: then one linear program is enough for the whole box
 // point of the relaxed problem, used only to choose the next branch
bool cert3(const Box&B){c3++;D dl=max(B.h[0],B.h[1]);Geo gs=G0;G0.set(B.c[0],B.c[1]);Geo gc[4];for(int s=0;s<4;s++)gc[s].set(B.c[0]+(s&1?1:-1)*B.h[0],B.c[1]+(s&2?1:-1)*B.h[1]);Tab*N=new Tab;rootz(*N);
 auto U=[&](int v){return v>=30?1.:v<24?(v%3==2?2.:3.):((v-24)%3==2?KH[(v-24)/3]:3.);};
 for(size_t i=1;i<DR.size();i++){Row r=gen(DR[i],G0);if(DR[i].ty){D e=0;for(int s=0;s<4;s++){Row q=gen(DR[i],gc[s]);D x=max(0.,q.b-r.b);for(int v=0;v<NV;v++)x+=max(0.,r.a[v]-q.a[v])*U(v);e=max(e,x);}r.b+=e*(1+2*dl)+2*dl*dl;}ADDID=i;add(*N,r);if(i%12==0)lpx(*N,-1e9);}
 int st=lpx(*N,GL-1e-6);if(st==1)for(int v=0;v<NV;v++)XO[v]=val(*N,v);delete N;G0=gs;if(st!=1){c3ok++;return true;}return false;}
int cert2(const Box&B,Tab&T0){c2++;D dl=max(B.h[0],B.h[1]),safe=.5*dl*dl+1e-6;Geo gs=G0;Tab*N=new Tab;vector<D> y[4];bool ok=true;for(int s=0;s<4&&ok;s++){D a=B.c[0]+(s&1?1:-1)*B.h[0],b=B.c[1]+(s&2?1:-1)*B.h[1];G0.set(a,b);build(*N);int st=lpx(*N,GL-.4);if(st==1&&N->z[NV]>GL-ABSM){T0.copy(*N);moved++;delete N;return 1;}multip(*N,st,y[s]);if(evalb(y[s],a,b)>GL-safe)ok=false;}
 delete N;G0=gs;if(!ok){if(dl<max(R3,SOFT)){if(cert3(B))return 0;if(dl<SOFT){XOK=true;soft++;return 1;}}return 2;}for(int i=-2;i<=2&&ok;i++)for(int j=-2;j<=2;j++){if((i==2||i==-2)&&(j==2||j==-2))continue;D u=(i+2)/4.,v=(j+2)/4.;vector<D>z(DR.size());for(size_t q=0;q<z.size();q++)z[q]=(1-u)*(1-v)*y[0][q]+u*(1-v)*y[1][q]+(1-u)*v*y[2][q]+u*v*y[3][q];if(evalb(z,B.c[0]+i*.5*B.h[0],B.c[1]+j*.5*B.h[1])>GL-safe){ok=false;break;}}
 c2ok+=ok;if(ok)return 0;if(dl<max(R3,SOFT)){if(cert3(B))return 0;if(dl<SOFT){XOK=true;soft++;return 1;}}return 2;}
void codeU(Tab&T,int i,int ax,int q){int p=ax?Y(i):X(i),o=ax?BB:AA;int l=lo(q),h=hi(q);auto R=[&](D cp,D co,D cw,D b){Row r;r.a[p]=cp;r.a[o]=co;r.a[W(i)]=cw;r.b=b;addc(T,r);};
 if(q<8){R(1,-1,0,l);R(-1,1,-1,-h);if(l>0)R(-1,1,0,1-l);if(h<2)R(1,-1,1,h+1);}else{if(l>0)R(-1,1,0,1-l);if(l<3)R(1,-1,1,l);}}
void codeP(Tab&T,int p,int ax,int q){int c=ax?CY(p):CX(p),o=ax?BB:AA;int l=lo(q),h=hi(q);auto R=[&](D s,D k,D b){Row r;r.a[c]=s;r.a[o]=-s;r.a[CK(p)]=k;r.b=b;addc(T,r);};
 if(q<8){R(1,-.5,l);R(-1,-.5,-h);if(l>0)R(-1,.5,1-l);if(h<2)R(1,.5,h+1);}else{if(l>0)R(-1,.5,1-l);if(l<3)R(1,.5,l);}}
void sepU(Tab&T,int i,int j,int k){int a=k%2?j:i,b=k%2?i:j;Row r;int f=k<2?0:1;r.a[3*a+f]=1;r.a[W(a)]=1;r.a[3*b+f]=-1;addc(T,r);}
Row rowP(int i,int p,int k){return gen({2,i,p,k,0},G0);}
Row rowPP(int k){return gen({3,0,0,k,0},G0);}
D ev(const Row&r,const D*x){D s=-r.b;for(int j=0;j<NV;j++)s+=r.a[j]*x[j];return s;}
void show(const St&S,const D*x,D v){printf("PACKING %.6f:",v);for(int i=0;i<NU;i++)printf(" (%.3f %.3f %.3f)",x[X(i)],x[Y(i)],x[W(i)]);for(int p=0;p<2;p++)printf(" P(%.3f %.3f %.3f)",x[CX(p)],x[CY(p)],x[CK(p)]);puts("");fflush(stdout);}
template<class F> void step(Tab&T,St&S,const Box&B,F f,int dep=0){if(stopf)return;Mark mk=mark();Geo gs0=G0;int a=alive(T,B);if(a==1){purge(T);f(T,S,B);}else if(a==2){splits++;int d=B.h[0]>=B.h[1]?0:1;if(B.h[d]<2e-4){{Tab*Q=new Tab;build(*Q);int st=lpx(*Q,8.);printf("too small box %.5f %.5f rebuilt st %d z %.6f rows %zu",B.c[0],B.c[1],st,Q->z[NV],DR.size());for(int e=0;e<4;e++){G0.set(B.c[0]+(e&1?1:-1)*B.h[0],B.c[1]+(e&2?1:-1)*B.h[1]);build(*Q);st=lpx(*Q,8.);printf(" | %d %.6f",st,Q->z[NV]);}puts("");}stopf=true;return;}
  Geo gs=G0;back(mk);Tab*N=new Tab;for(int e=-1;e<=1;e+=2){Box C=B;C.h[d]/=2;C.c[d]+=e*C.h[d];G0.set(C.c[0],C.c[1]);build(*N);step(*N,S,C,f,dep+1);back(mk);}delete N;G0=gs;}back(mk);G0=gs0;}
// geometry branching once all codes are known
void geo(Tab&T,St&S,const Box&B){if(stopf)return;bool xo=XOK;XOK=false;if((clock()-T0)/(D)CLOCKS_PER_SEC>TL){stopf=true;return;}nodes++;D x[NV];for(int j=0;j<NV;j++)x[j]=xo?XO[j]:val(T,j);
 int bt=-1,bi=0,bj=0;D bv=1e-6;Row opt[8];int no=0;
 for(int i=0;i<NU;i++)for(int j=i+1;j<NU;j++)if(S.sp[i][j]<0){D v=min(min(x[X(i)]+x[W(i)]-x[X(j)],x[X(j)]+x[W(j)]-x[X(i)]),min(x[Y(i)]+x[W(i)]-x[Y(j)],x[Y(j)]+x[W(j)]-x[Y(i)]));if(v>bv){bv=v;bt=0;bi=i;bj=j;}}
 for(int i=0;i<NU;i++)for(int p=0;p<2;p++)if(S.pt[i][p]<0){D v=1e9;for(int k=0;k<8;k++)v=min(v,ev(rowP(i,p,k),x));if(v>bv){bv=v;bt=1;bi=i;bj=p;}}
 if(S.pp<0){D v=1e9;for(int k=0;k<8;k++)v=min(v,ev(rowPP(k),x));if(v>bv){bv=v;bt=2;}}
 if(bt<0){leaves++;if(!xo&&T.z[NV]>GL+1e-7){best=T.z[NV];show(S,x,best);stopf=true;return;}
  int d=B.h[0]>=B.h[1]?0:1;if(B.h[d]<2e-4){printf("too small box at a leaf %.4f %.4f z %.6f\n",B.c[0],B.c[1],T.z[NV]);stopf=true;return;}
  splits++;Geo gs=G0;Mark mk=mark();Tab*N=new Tab;for(int e=-1;e<=1;e+=2){Box C=B;C.h[d]/=2;C.c[d]+=e*C.h[d];G0.set(C.c[0],C.c[1]);build(*N);step(*N,S,C,[](Tab&t,St&z,const Box&b){geo(t,z,b);});back(mk);}delete N;G0=gs;return;}
 no=bt==0?4:8;pair<D,int> od[8];for(int k=0;k<no;k++){Row r;if(bt==0){int a=k%2?bj:bi,b=k%2?bi:bj;int f=k<2?0:1;r.a[3*a+f]=1;r.a[W(a)]=1;r.a[3*b+f]=-1;}else r=bt==1?rowP(bi,bj,k):rowPP(k);opt[k]=r;od[k]={ev(r,x),k};}sort(od,od+no);
 Tab*N=new Tab;for(int q=0;q<no;q++){int k=od[q].second;N->copy(T);Mark mk=mark();if(bt==0)addc(*N,opt[k]);else push(*N,bt==1?Desc{2,bi,bj,k,0}:Desc{3,0,0,k,0});signed char&s=bt==0?S.sp[bi][bj]:bt==1?S.pt[bi][bj]:S.pp;s=k;step(*N,S,B,[](Tab&t,St&z,const Box&b){geo(t,z,b);});s=-1;back(mk);}delete N;}
// line rows for everything placed so far: added when a square is placed (row over all placed squares on the line)
void lineRows(Tab&T,const St&S,int ax,int q){if(q>=8)return;for(int l=0;l<3;l++)if(q>>l&1){Row r;r.b=3;for(int i=0;i<S.n;i++)if(S.cu[i][ax]<8&&(S.cu[i][ax]>>l&1))r.a[W(i)]=1;LR L;L.r=r;for(int p=0;p<2;p++)L.in[p]=S.cp[p][ax]<8&&(S.cp[p][ax]>>l&1);LRs.push_back(L);push(T,{4,(int)LRs.size()-1,0,0,0});}}
bool place(Tab&T,St&S,int cx,int cy){int i=S.n;S.cu[i][0]=cx;S.cu[i][1]=cy;S.n++;int c[2]={cx,cy};
 for(int ax=0;ax<2;ax++)for(int l=0;l<3;l++)if(c[ax]<8&&(c[ax]>>l&1)){int k=0;for(int j=0;j<S.n;j++)if(S.cu[j][ax]<8&&(S.cu[j][ax]>>l&1))k++;if(k>4)return false;}
 codeU(T,i,0,cx);codeU(T,i,1,cy);
 for(int j=0;j<i;j++){bool vx=cx<8&&S.cu[j][0]<8&&(cx&S.cu[j][0]),vy=cy<8&&S.cu[j][1]<8&&(cy&S.cu[j][1]);if(vx&&vy)return false;if(vx||vy){int ax=vx?1:0;D a=key(S.cu[j][ax]),b=key(c[ax]);int o=S.cu[j][ax];
   if(o>=8&&c[ax]<8&&lo(c[ax])<=lo(o)-1&&hi(c[ax])>=lo(o))return false;if(c[ax]>=8&&o<8&&lo(o)<=lo(c[ax])-1&&hi(o)>=lo(c[ax]))return false; // inside
   int k=(vx?2:0)+(a<=b?0:1);S.sp[j][i]=k;sepU(T,j,i,k);}}
 lineRows(T,S,0,cx);lineRows(T,S,1,cy);return true;}
D THR=9;long early=0;
// while squares are still being placed: branch at once on a pair that overlaps by more than THR
void refine(Tab&T,St&S,const Box&B,const function<void(Tab&,St&,const Box&)>&f){if(stopf)return;if(THR>=5){f(T,S,B);return;}
 D x[NV];for(int j=0;j<NV;j++)x[j]=val(T,j);int bt=-1,bi=0,bj=0;D bv=THR;
 for(int i=0;i<S.n;i++)for(int j=i+1;j<S.n;j++)if(S.sp[i][j]<0){D v=min(min(x[X(i)]+x[W(i)]-x[X(j)],x[X(j)]+x[W(j)]-x[X(i)]),min(x[Y(i)]+x[W(i)]-x[Y(j)],x[Y(j)]+x[W(j)]-x[Y(i)]));if(v>bv){bv=v;bt=0;bi=i;bj=j;}}
 for(int i=0;i<S.n;i++)for(int p=0;p<2;p++)if(S.pt[i][p]<0){D v=1e9;for(int k=0;k<8;k++)v=min(v,ev(rowP(i,p,k),x));if(v>bv){bv=v;bt=1;bi=i;bj=p;}}
 if(S.pp<0){D v=1e9;for(int k=0;k<8;k++)v=min(v,ev(rowPP(k),x));if(v>bv){bv=v;bt=2;}}
 if(bt<0){f(T,S,B);return;}early++;int no=bt==0?4:8;Row opt[8];pair<D,int> od[8];for(int k=0;k<no;k++){if(bt==0){int a=k%2?bj:bi,b=k%2?bi:bj;int g=k<2?0:1;Row r;r.a[3*a+g]=1;r.a[W(a)]=1;r.a[3*b+g]=-1;opt[k]=r;}else opt[k]=bt==1?rowP(bi,bj,k):rowPP(k);od[k]={ev(opt[k],x),k};}sort(od,od+no);
 Tab*N=new Tab;for(int q=0;q<no;q++){int k=od[q].second;N->copy(T);Mark mk=mark();if(bt==0)addc(*N,opt[k]);else push(*N,bt==1?Desc{2,bi,bj,k,0}:Desc{3,0,0,k,0});signed char&s=bt==0?S.sp[bi][bj]:bt==1?S.pt[bi][bj]:S.pp;s=k;step(*N,S,B,[&](Tab&t,St&z,const Box&b){refine(t,z,b,f);});s=-1;back(mk);}delete N;}
int R5[5]={1,2,4,3,6};
void rest(Tab&T,St&S,const Box&B,int from,int sm,int sn,int slack){ // remaining squares without grid points, codes in nondecreasing order
 if(stopf)return;int left=NU-S.n;if(left==0){if(sm!=10||sn!=10)return;types++;geo(T,S,B);return;}
 if(sm>10||sn>10||sm+left<10||sn+left<10||sm+sn+left+min(left,0)<20)return;
 // code list: 0..11 type(1,0), 12..23 type (0,1), 24..39 type (0,0)
 Tab*N=new Tab;for(int e=from;e<40;e++){int cx,cy,z=0;if(e<12){cx=1<<(e/4);cy=8+e%4;}else if(e<24){cy=1<<((e-12)/4);cx=8+e%4;}else{cx=8+(e-24)/4;cy=8+e%4;z=1;}if(slack-z<0)break;N->copy(T);St S2=S;if(sm+cnt(cx)>10||sn+cnt(cy)>10)continue;Mark mk=mark();if(place(*N,S2,cx,cy)){int a=sm+cnt(cx),b=sn+cnt(cy),z2=slack-z;step(*N,S2,B,[=](Tab&t,St&q,const Box&bx){refine(t,q,bx,[=](Tab&t,St&q,const Box&bx){rest(t,q,bx,e,a,b,z2);});});}back(mk);}delete N;}
void cover(Tab&T,St&S,const Box&B,int k,int sm,int sn,int slack){ // slack: how many more points may stay free or units of Z may be spent
 if(stopf)return;while(k<9&&S.cov[k])k++;if(k==9){rest(T,S,B,0,sm,sn,slack);return;}
 if(slack>0){S.cov[k]=true;cover(T,S,B,k+1,sm,sn,slack-1);S.cov[k]=false;}
 if(S.n==NU)return;int i=k/3,j=k%3;Tab*N=new Tab;for(int w=1;w<=2;w++)for(int h=1;h<=2;h++){if(i+w>3||j+h>3)continue;int z=(w-1)*(h-1);if(slack<z)continue;St S2=S;bool ok=true;for(int p=i;p<i+w;p++)for(int q=j;q<j+h;q++){if(S2.cov[3*p+q])ok=false;S2.cov[3*p+q]=true;}if(!ok)continue;
  N->copy(T);if(sm+w>10||sn+h>10)continue;Mark mk=mark();if(place(*N,S2,((1<<w)-1)<<i,((1<<h)-1)<<j)){int a=sm+w,b=sn+h,z2=slack-z;step(*N,S2,B,[=](Tab&t,St&q,const Box&bx){refine(t,q,bx,[=](Tab&t,St&q,const Box&bx){cover(t,q,bx,k+1,a,b,z2);});});}back(mk);}delete N;}
static int rc(int q){if(q>=8)return 8+3-(q-8);int r=0;for(int b=0;b<3;b++)if(q>>b&1)r|=1<<(2-b);return r;}
void rootz(Tab&T){ADDID=0;T.m=0;for(int j=0;j<NV;j++){T.nb[j]=j;T.pos[j]=-(j+1);T.z[j]=0;}T.z[NV]=0;for(int i=0;i<NU;i++)T.z[W(i)]=-1;T.z[CK(0)]=T.z[CK(1)]=-1;add(T,CR0[0]);pivot(T,0,W(0));for(int j=0;j<NV;j++)if(T.z[j]<1e-12)T.z[j]=1e-10*(1+((j*7919)%1000)/1000.);}
int main(int c,char**v){ // t1lo t1hi t2lo t2hi time K1lo K1hi K2lo K2hi [part parts]
 int only=c>10?atoi(v[10]):-1,parts=c>11?atoi(v[11]):1;int qi=0;Box B;B.c[0]=(atof(v[1])+atof(v[2]))/2;B.h[0]=(atof(v[2])-atof(v[1]))/2;B.c[1]=(atof(v[3])+atof(v[4]))/2;B.h[1]=(atof(v[4])-atof(v[3]))/2;TL=atof(v[5]);if(getenv("ABSM"))ABSM=atof(getenv("ABSM"));if(getenv("R3"))R3=atof(getenv("R3"));if(getenv("THR"))THR=atof(getenv("THR"));if(getenv("GL"))GL=atof(getenv("GL"));if(getenv("SPL"))SPL=atof(getenv("SPL"));D L[2]={atof(v[6]),atof(v[8])},H[2]={atof(v[7]),atof(v[9])};KH[0]=H[0];KH[1]=H[1];
 G0.set(B.c[0],B.c[1]);T0=clock();Tab*T=new Tab;{Row r;for(int i=0;i<NU;i++)r.a[W(i)]=1;r.a[CK(0)]=r.a[CK(1)]=1;r.b=9.5;CR0.push_back(r);DR.push_back({0,0,0,0,0});}rootz(*T);
 for(int i=0;i<NU;i++)for(int f=0;f<2;f++){Row r;r.a[3*i+f]=1;r.a[W(i)]=1;r.b=3;addc(*T,r);}
 for(int p=0;p<2;p++){for(int f=0;f<2;f++){push(*T,{1,p,f,1,0});push(*T,{1,p,f,-1,0});}Row r;r.a[CK(p)]=1;r.b=H[p];addc(*T,r);Row q;q.a[CK(p)]=-1;q.b=-L[p];addc(*T,q);}
 {Row r;r.a[CK(0)]=-1;r.a[CK(1)]=-1;r.b=-1;addc(*T,r);} // eight upright squares have total at most 8
if(!getenv("NO37")){push(*T,{6,0,0,0,0});push(*T,{6,1,0,0,0});}
 {Row r;r.a[AA]=1;r.b=1;addc(*T,r);Row q;q.a[BB]=1;q.b=1;addc(*T,q);}lpx(*T,-1e9);
 static const int C9[9]={1,2,4,3,6,8,9,10,11};Tab*N=new Tab;long pc=0;
 for(int a=0;a<9&&!stopf;a++)for(int b=0;b<9;b++)for(int d=0;d<9;d++)for(int e=0;e<9;e++){int q[4]={C9[a],C9[b],C9[d],C9[e]};int m[4];for(int i=0;i<4;i++)m[i]=cnt(q[i]);bool ok=true;for(int p=0;p<2;p++){int A=m[2*p],B=m[2*p+1];if((A==0&&B==2)||(A==2&&B==0))ok=false;if(max(A,B)==2&&H[p]<=1)ok=false;if(min(A,B)==0&&L[p]>=1)ok=false;}if(!ok)continue;
  int sl=9+m[0]*m[1]+m[2]*m[3]-(m[0]-1)*(m[1]-1)-(m[2]-1)*(m[3]-1)-10;if(sl<0)continue;{int w[4]={q[0],q[1],q[2],q[3]};bool mn=true;for(int k=0;k<3;k++){int y[4]={rc(w[1]),w[0],rc(w[3]),w[2]};memcpy(w,y,sizeof w);if(lexicographical_compare(w,w+4,q,q+4))mn=false;}if(!mn)continue;}if(only>=0&&(qi++)%parts!=only)continue;N->copy(*T);Mark mk=mark();St S;memset(&S,0,sizeof S);memset(S.sp,-1,sizeof S.sp);memset(S.pt,-1,sizeof S.pt);S.pp=-1;S.n=0;S.cp[0][0]=q[0];S.cp[0][1]=q[1];S.cp[1][0]=q[2];S.cp[1][1]=q[3];
  for(int p=0;p<2;p++)for(int ax=0;ax<2;ax++)codeP(*N,p,ax,S.cp[p][ax]);pc++;long ty=types,nd=nodes;clock_t t1=clock();int A=m[0]+m[2],Bb=m[1]+m[3];step(*N,S,B,[=](Tab&t,St&z,const Box&bx){cover(t,z,bx,0,A,Bb,sl);});back(mk);printf("  Q %d %d | %d %d slack %d types %ld nodes %ld time %.2f\n",q[0],q[1],q[2],q[3],sl,types-ty,nodes-nd,(clock()-t1)/(D)CLOCKS_PER_SEC);fflush(stdout);if(stopf)goto end;}
 end:printf("box t1 %.3f..%.3f t2 %.3f..%.3f K1 [%.2f,%.2f] K2 [%.2f,%.2f]: %s Qcodes %ld types %ld nodes %ld leaves %ld lps %ld rows %.0f certs %ld failed %ld splits %ld rebuilt %ld c2 %ld/%ld moved %ld c3 %ld/%ld drift %ld redo %ld err %.1e cyc %ld soft %ld time %.1f\n",B.c[0]-B.h[0],B.c[0]+B.h[0],B.c[1]-B.h[1],B.c[1]+B.h[1],L[0],H[0],L[1],H[1],stopf?"TIME":"done",pc,types,nodes,leaves,lps,rowsum/(D)max(rown,1L),certs,cfail,splits,rebuilt,c2ok,c2,moved,c3ok,c3,drift,redo,worstd,cyc,soft,(clock()-T0)/(D)CLOCKS_PER_SEC);}
