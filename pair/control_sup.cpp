// lower estimate of the largest total for fixed tilts: random separating directions + local improvement by exact LP (dense simplex), n squares, unit [0,3]
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <random>
#include <algorithm>
#include <ctime>
using namespace std;typedef double D;
int n=10;const int MV=33,MR=700;mt19937_64 rg;
struct LP{int m,nv;vector<vector<D>>a;vector<int>bas,nb;vector<D>z;}; // max sum K, x>=0
// dual simplex start: all coefficients of the objective are <=0 after bounding? use primal: rhs>=0 needed. we use big rhs trick: total bound pivot
struct Tab{int m;D z[MV+1];int nb[MV];int bas[MR];int pos[MV];D a[MR][MV+1];};
static int NV;
void pivot(Tab&T,int r,int c){D p=1/T.a[r][c];D*R=T.a[r];for(int j=0;j<=NV;j++)R[j]*=p;R[c]=p;for(int i=0;i<T.m;i++)if(i!=r){D f=T.a[i][c];if(f!=0){D*A=T.a[i];for(int j=0;j<=NV;j++)A[j]-=f*R[j];A[c]=-f*p;}}D f=T.z[c];if(f!=0){for(int j=0;j<=NV;j++)T.z[j]-=f*R[j];T.z[c]=-f*p;}int e=T.nb[c],l=T.bas[r];T.nb[c]=l;T.bas[r]=e;if(e<NV)T.pos[e]=r;if(l<NV)T.pos[l]=-(c+1);}
struct Row{D a[MV];D b;};
void add(Tab&T,const Row&w){D*R=T.a[T.m];for(int j=0;j<=NV;j++)R[j]=0;R[NV]=w.b;for(int v=0;v<NV;v++){D f=w.a[v];if(f==0)continue;if(T.pos[v]<0)R[-T.pos[v]-1]+=f;else{D*A=T.a[T.pos[v]];for(int j=0;j<NV;j++)R[j]-=f*A[j];R[NV]-=f*A[NV];}}T.bas[T.m]=1000+T.m;T.m++;}
bool solve(Tab&T,D goal){for(int it=0;it<1500;it++){if(T.z[NV]<=goal)return false;int r=-1;D w=-1e-9;for(int i=0;i<T.m;i++)if(T.a[i][NV]<w){w=T.a[i][NV];r=i;}if(r<0)return true;int c=-1;D q=1e99;for(int j=0;j<NV;j++){D v=T.a[r][j];if(v<-1e-7){D x=T.z[j]/-v;if(x<q-1e-12||(x<q+1e-12&&(c<0||v<T.a[r][c]))){q=x;c=j;}}}if(c<0)return false;pivot(T,r,c);}return false;}
vector<D> th,H;vector<D> cx,cy;
Row sep(int i,int j,int k){ // normal k: 0..3 of i, 4..7 of j ; i before j along it
 int p=k<4?i:j;D an=th[p]+(k%4)*M_PI/2,nx=cos(an),ny=sin(an);Row r{};r.a[3*i]=nx;r.a[3*i+1]=ny;r.a[3*j]=-nx;r.a[3*j+1]=-ny;auto h=[&](int s){return (fabs(cos(th[s]-an))+fabs(sin(th[s]-an)))/2;};r.a[3*i+2]=h(i);r.a[3*j+2]=h(j);r.b=0;return r;}
Tab B;
void base(D hi){Tab&T=B;NV=3*n;T.m=0;for(int j=0;j<NV;j++){T.nb[j]=j;T.pos[j]=-(j+1);T.z[j]=j%3==2?-1:0;}T.z[NV]=0;Row r{};for(int i=0;i<n;i++)r.a[3*i+2]=1;r.b=hi;add(T,r);pivot(T,0,2);for(int j=0;j<NV;j++)if(T.z[j]<1e-12)T.z[j]=1e-10*(1+((j*7919)%1000)/1000.);for(int i=0;i<n;i++){D h=(fabs(cos(th[i]))+fabs(sin(th[i])))/2;for(int f=0;f<2;f++){Row q{};q.a[3*i+f]=1;q.a[3*i+2]=h;q.b=3;add(T,q);Row s{};s.a[3*i+f]=-1;s.a[3*i+2]=h;s.b=0;add(T,s);}}}
int main(int c,char**v){D t1=atof(v[1]),t2=atof(v[2]);D TL=atof(v[3]);rg.seed(atoi(v[4]));D KM=c>5?atof(v[5]):0;th.assign(n,0);th[0]=t1;th[1]=t2;base(12);{for(int p=0;p<2;p++){Row q{};q.a[3*p+2]=1;q.b=1;add(B,q);}}if(KM>0)for(int p=0;p<2;p++){Row q{};q.a[3*p+2]=-1;q.b=-KM;add(B,q);}
 clock_t t0=clock();D best=0;vector<D>bx;uniform_real_distribution<D>U(0,1);Tab T;int runs=0;
 while((clock()-t0)/(D)CLOCKS_PER_SEC<TL){runs++;vector<D>X(n),Y(n),S(n);int mode=rg()%3; // start positions
  vector<int>perm(n);for(int i=0;i<n;i++)perm[i]=i;shuffle(perm.begin(),perm.end(),rg);for(int q=0;q<n;q++){int i=perm[q];if(mode<2&&q<9){X[i]=q%3+.5+.35*(U(rg)-.5);Y[i]=q/3+.5+.35*(U(rg)-.5);}else{X[i]=.2+2.6*U(rg);Y[i]=.2+2.6*U(rg);}S[i]=.3*U(rg);if(mode<2)S[i]=q<9?.3:.05;}if(rg()%2){X[1]=X[0];Y[1]=Y[0];S[0]=S[1]=.3;}
  vector<vector<int>>K(n,vector<int>(n,0));D cur=0;
  auto lpv=[&](vector<vector<int>>&KK,D goal)->D{T=B;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(!(i==0&&j==1))add(T,sep(i,j,KK[i][j]));if(!solve(T,goal))return -1;return T.z[NV];};
  auto choose=[&](vector<vector<int>>&KK,D noise){for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){D b=1e9;int nk=(th[i]==0&&th[j]==0)?4:8;for(int k=0;k<nk;k++){Row r=sep(i,j,k);D e=r.a[3*i]*X[i]+r.a[3*i+1]*Y[i]+r.a[3*j]*X[j]+r.a[3*j+1]*Y[j]+r.a[3*i+2]*S[i]+r.a[3*j+2]*S[j]+noise*U(rg);if(e<b){b=e;KK[i][j]=k;}}}};
  choose(K,0);D val=lpv(K,0);if(val<0)continue;auto rd=[&](){for(int i=0;i<n;i++){auto g=[&](int q){return T.pos[q]<0?0.:T.a[T.pos[q]][NV];};X[i]=g(3*i);Y[i]=g(3*i+1);S[i]=g(3*i+2);}};rd();int fail=0;
  while(fail<60&&(clock()-t0)/(D)CLOCKS_PER_SEC<TL){auto K2=K;auto X0=X,Y0=Y,S0=S;if(fail%2==0)choose(K2,.02+.3*U(rg)*(fail>10));else{D ns=.02+.15*U(rg);for(int i=0;i<n;i++){X[i]+=ns*(U(rg)-.5);Y[i]+=ns*(U(rg)-.5);}choose(K2,0);}
   D w=lpv(K2,val-1e-9);if(w>val+1e-7){K=K2;val=w;rd();fail=0;}else{if(w>=val-1e-9){K=K2;rd();}else{X=X0;Y=Y0;S=S0;}fail++;}}
  {D bad=0;for(int i=0;i<n;i++){D h=(fabs(cos(th[i]))+fabs(sin(th[i])))/2*S[i];bad=max(bad,max(max(X[i]+h-3,Y[i]+h-3),max(h-X[i],h-Y[i])));for(int j=i+1;j<n;j++)if(!(i==0&&j==1)){Row r=sep(i,j,K[i][j]);bad=max(bad,r.a[3*i]*X[i]+r.a[3*i+1]*Y[i]+r.a[3*j]*X[j]+r.a[3*j+1]*Y[j]+r.a[3*i+2]*S[i]+r.a[3*j+2]*S[j]);}}if(bad>1e-5)continue;}
  if(val>best+1e-6){best=val;bx.clear();for(int i=0;i<n;i++){bx.push_back(X[i]);bx.push_back(Y[i]);bx.push_back(S[i]);}}}
 printf("t %.3f %.3f KM %.2f runs %d best %.5f K1 %.3f K2 %.3f :",t1,t2,KM,runs,best,bx[2],bx[5]);for(int i=2;i<n;i++)printf(" (%.2f %.2f %.3f)",bx[3*i],bx[3*i+1],bx[3*i+2]);printf(" P(%.3f %.3f) P(%.3f %.3f)\n",bx[0],bx[1],bx[3],bx[4]);}
