// Upright packings of k^2+1 squares with total k^2 (units 1/k), type (B): grid lines at 0+,1+,...; all numbers of hits are k^2.
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <cstring>
#include <vector>
#include <algorithm>
#include <ctime>
using namespace std;typedef double D;
#ifndef K_
#define K_ 3
#endif
const int KK=K_,NU=KK*KK+1,NV=3*NU,MR=330;
static inline int X(int i){return 3*i;}static inline int Y(int i){return 3*i+1;}static inline int W(int i){return 3*i+2;}

struct Row{D a[NV];D b;Row(){memset(a,0,sizeof a);b=0;}};
struct Tab{int m;D z[NV+1];int nb[NV];int bas[MR];int pos[NV];D a[MR][NV+1];
 void copy(const Tab&o){memcpy(this,&o,offsetof(Tab,a)+sizeof(D)*(NV+1)*o.m);}};
D GOAL;long lps=0,nodes=0,leaves=0,types=0;D best=0;clock_t T0;D TL;bool stopf=false;
void pivot(Tab&T,int r,int c){D p=1/T.a[r][c];D*R=T.a[r];for(int j=0;j<=NV;j++)R[j]*=p;R[c]=p;for(int i=0;i<T.m;i++)if(i!=r){D f=T.a[i][c];if(f!=0){D*A=T.a[i];for(int j=0;j<=NV;j++)A[j]-=f*R[j];A[c]=-f*p;}}D f=T.z[c];if(f!=0){for(int j=0;j<=NV;j++)T.z[j]-=f*R[j];T.z[c]=-f*p;}int e=T.nb[c],l=T.bas[r];T.nb[c]=l;T.bas[r]=e;if(e<NV)T.pos[e]=r;if(l<NV)T.pos[l]=-(c+1);}
void add(Tab&T,const Row&w){if(T.m>=MR-1){puts("overflow");exit(1);}D*R=T.a[T.m];for(int j=0;j<=NV;j++)R[j]=0;R[NV]=w.b;for(int v=0;v<NV;v++){D f=w.a[v];if(f==0)continue;if(T.pos[v]<0)R[-T.pos[v]-1]+=f;else{D*A=T.a[T.pos[v]];for(int j=0;j<NV;j++)R[j]-=f*A[j];R[NV]-=f*A[NV];}}T.bas[T.m]=1000+T.m;T.m++;}
bool feas(Tab&T){lps++;for(int it=0;it<800;it++){if(T.z[NV]<=GOAL)return false;int r=-1;D w=-1e-8;for(int i=0;i<T.m;i++)if(T.a[i][NV]<w){w=T.a[i][NV];r=i;}if(r<0)return true;int c=-1;D q=1e99;for(int j=0;j<NV;j++){D v=T.a[r][j];if(v<-1e-7){D x=T.z[j]/-v;if(x<q-1e-13||(x<q+1e-13&&(c<0||v<T.a[r][c]))){q=x;c=j;}}}if(c<0)return false;pivot(T,r,c);}puts("cycling");return true;}
D val(const Tab&T,int v){return T.pos[v]<0?0:T.a[T.pos[v]][NV];}
static int cnt(int q){return q>=32?0:__builtin_popcount(q);}
static int lo(int q){return q>=32?q-32:__builtin_ctz(q);}static int hi(int q){return q>=32?q-33:31-__builtin_clz(q);}
static D key(int q){return q>=32?q-32.5:lo(q);}
struct St{int cu[NU][2];int n;signed char sp[NU][NU];bool cov[KK*KK];};
void codeU(Tab&T,int i,int ax,int q){int p=ax?Y(i):X(i);int l=lo(q),h=hi(q);auto R=[&](D cp,D cw,D b){Row r;r.a[p]=cp;r.a[W(i)]=cw;r.b=b;add(T,r);};
 if(q<32){R(1,0,l);R(-1,-1,-h);if(l>0)R(-1,0,1-l);if(h<KK-1)R(1,1,h+1);}else{if(l>0)R(-1,0,1-l);if(l<KK)R(1,1,l);}}
void sepU(Tab&T,int i,int j,int k){int a=k%2?j:i,b=k%2?i:j;Row r;int f=k<2?0:1;r.a[3*a+f]=1;r.a[W(a)]=1;r.a[3*b+f]=-1;add(T,r);}
D ev(const Row&r,const D*x){D s=-r.b;for(int j=0;j<NV;j++)s+=r.a[j]*x[j];return s;}
FILE*out;
// smallest value of r.a x - r.b over the face is not needed: maximise r.a x over it
bool implied(const Tab&T,const Row&r,Tab&N){ // is r satisfied on the whole face total = k^2 ?
 N.copy(T);Row t;t.b=-(KK*KK-1e-6);for(int i=0;i<NU;i++)t.a[W(i)]=-1;add(N,t);if(!feas(N))return true;
 // primal simplex: maximise r.a x
 for(int j=0;j<=NV;j++)N.z[j]=0;for(int v=0;v<NV;v++){D f=r.a[v];if(f==0)continue;if(N.pos[v]<0)N.z[-N.pos[v]-1]-=f;else{D*A=N.a[N.pos[v]];for(int j=0;j<NV;j++)N.z[j]+=f*A[j];N.z[NV]+=f*A[NV];}}
 for(int it=0;it<3000;it++){if(N.z[NV]>r.b+1e-5)return false;int c=-1;if(it<1500){D m=-1e-9;for(int j=0;j<NV;j++)if(N.z[j]<m){m=N.z[j];c=j;}}else for(int j=0;j<NV;j++)if(N.z[j]<-1e-9&&(c<0||N.nb[j]<N.nb[c]))c=j;if(c<0)return true;
  int q=-1;D w=1e99;for(int i=0;i<N.m;i++)if(N.a[i][c]>1e-9){D v=max(N.a[i][NV],0.)/N.a[i][c];if(v<w-1e-12||(v<w+1e-12&&N.bas[i]<N.bas[q])){w=v;q=i;}}if(q<0)return false;pivot(N,q,c);}
 return false;}
Row rowU(int i,int j,int k){int a=k%2?j:i,b=k%2?i:j;Row r;int f=k<2?0:1;r.a[3*a+f]=1;r.a[W(a)]=1;r.a[3*b+f]=-1;return r;}
void geo(Tab&T,St&S){if(stopf)return;if((clock()-T0)/(D)CLOCKS_PER_SEC>TL){stopf=true;return;}nodes++;D x[NV];for(int j=0;j<NV;j++)x[j]=val(T,j);
 int bi=-1,bj=0;D bv=1e-6;
 for(int i=0;i<NU;i++)for(int j=i+1;j<NU;j++)if(S.sp[i][j]<0){D v=1e9;for(int k=0;k<4;k++)v=min(v,ev(rowU(i,j,k),x));if(v>bv){bv=v;bi=i;bj=j;}}
 static Tab IM;if(bi<0)for(int i=0;i<NU&&bi<0;i++)for(int j=i+1;j<NU&&bi<0;j++)if(S.sp[i][j]<0){bool im=false;for(int k=0;k<4&&!im;k++){Row r=rowU(i,j,k);if(ev(r,x)<1e-6&&implied(T,r,IM)){im=true;S.sp[i][j]=10+k;}}if(!im){bi=i;bj=j;}}
 if(bi<0){leaves++;for(int i=0;i<NU;i++)for(int j=i+1;j<NU;j++)fputc('0'+S.sp[i][j]%10,out);fputc('\n',out);for(int i=0;i<NU;i++)for(int j=i+1;j<NU;j++)if(S.sp[i][j]>=10)S.sp[i][j]=-1;return;}
 St S0=S;Tab*N=new Tab;for(int k=0;k<4;k++){N->copy(T);add(*N,rowU(bi,bj,k));if(feas(*N)){S=S0;S.sp[bi][bj]=k;geo(*N,S);}}S=S0;for(int i=0;i<NU;i++)for(int j=i+1;j<NU;j++)if(S.sp[i][j]>=10)S.sp[i][j]=-1;delete N;}
// line rows for everything placed so far: added when a square is placed (row over all placed squares on the line)
void lineRows(Tab&T,const St&S,int ax,int q){if(q>=32)return;for(int l=0;l<KK;l++)if(q>>l&1){Row r;r.b=KK;for(int i=0;i<S.n;i++)if(S.cu[i][ax]<32&&(S.cu[i][ax]>>l&1))r.a[W(i)]=1;add(T,r);}}
bool place(Tab&T,St&S,int cx,int cy){int i=S.n;S.cu[i][0]=cx;S.cu[i][1]=cy;S.n++;int c[2]={cx,cy};
 codeU(T,i,0,cx);codeU(T,i,1,cy);
 for(int j=0;j<i;j++){bool vx=cx<32&&S.cu[j][0]<32&&(cx&S.cu[j][0]),vy=cy<32&&S.cu[j][1]<32&&(cy&S.cu[j][1]);if(vx&&vy)return false;if(vx||vy){int ax=vx?1:0;D a=key(S.cu[j][ax]),b=key(c[ax]);int o=S.cu[j][ax];
   if(o>=32&&c[ax]<32&&lo(c[ax])<=lo(o)-1&&hi(c[ax])>=lo(o))return false;if(c[ax]>=32&&o<32&&lo(o)<=lo(c[ax])-1&&hi(o)>=lo(c[ax]))return false; // inside
   int k=(vx?2:0)+(a<=b?0:1);S.sp[j][i]=k;sepU(T,j,i,k);}}
 lineRows(T,S,0,cx);lineRows(T,S,1,cy);return feas(T);}
// squares without grid points; codes in nondecreasing order. all numbers of hits must be k^2
void rest(Tab&T,St&S,int from,int sm,int sn,int z){if(stopf)return;int left=NU-S.n;if(left==0){if(sm!=KK*KK||sn!=KK*KK)return;types++;geo(T,S);return;}
 if(sm+left<KK*KK||sn+left<KK*KK||sm>KK*KK||sn>KK*KK)return;const int A=KK*(KK+1);
 Tab*N=new Tab;for(int e=from;e<2*A+(KK+1)*(KK+1);e++){int cx,cy,zz=0;if(e<A){cx=1<<(e/(KK+1));cy=32+e%(KK+1);}else if(e<2*A){cy=1<<((e-A)/(KK+1));cx=32+(e-A)%(KK+1);}else{cx=32+(e-2*A)/(KK+1);cy=32+(e-2*A)%(KK+1);zz=1;}if(z+zz>1)break;
  N->copy(T);St S2=S;if(place(*N,S2,cx,cy))rest(*N,S2,e,sm+cnt(cx),sn+cnt(cy),z+zz);}delete N;}
void cover(Tab&T,St&S,int k,int sm,int sn,int free_,int z){ // free grid points: at most one, and then Z=0; covered all: Z=1
 if(stopf)return;while(k<KK*KK&&S.cov[k])k++;if(k==KK*KK){if(free_+z>1)return;rest(T,S,0,sm,sn,z);return;}
 if(free_==0){S.cov[k]=true;cover(T,S,k+1,sm,sn,1,z);S.cov[k]=false;}
 if(S.n==NU)return;int i=k/KK,j=k%KK;Tab*N=new Tab;for(int w=1;w<=KK;w++)for(int h=max(1,w-1);h<=min(KK,w+1);h++){if(i+w>KK||j+h>KK)continue;int zz=(w-1)*(h-1);if(z+zz>1)continue;St S2=S;bool ok=true;for(int p=i;p<i+w;p++)for(int q=j;q<j+h;q++){if(S2.cov[KK*p+q])ok=false;S2.cov[KK*p+q]=true;}if(!ok)continue;
  N->copy(T);if(place(*N,S2,((1<<w)-1)<<i,((1<<h)-1)<<j))cover(*N,S2,k+1,sm+w,sn+h,free_,z+zz);}delete N;}
int main(int c,char**v){TL=atof(v[1]);out=fopen(v[2],"w");GOAL=KK*KK-1e-7;T0=clock();Tab*T=new Tab;T->m=0;for(int j=0;j<NV;j++){T->nb[j]=j;T->pos[j]=-(j+1);T->z[j]=0;}T->z[NV]=0;for(int i=0;i<NU;i++)T->z[W(i)]=-1;
 {Row r;for(int i=0;i<NU;i++)r.a[W(i)]=1;r.b=KK*KK+.5;add(*T,r);pivot(*T,0,W(0));for(int j=0;j<NV;j++)if(T->z[j]<1e-12)T->z[j]=1e-11*(1+((j*7919)%1000)/1000.);}
 for(int i=0;i<NU;i++)for(int f=0;f<2;f++){Row r;r.a[3*i+f]=1;r.a[W(i)]=1;r.b=KK;add(*T,r);}
 St S;memset(&S,0,sizeof S);memset(S.sp,-1,sizeof S.sp);S.n=0;cover(*T,S,0,0,0,0,0);
 printf("k %d %s types %ld nodes %ld faces %ld lps %ld time %.1f\n",KK,stopf?"TIME":"done",types,nodes,leaves,lps,(clock()-T0)/(D)CLOCKS_PER_SEC);}
