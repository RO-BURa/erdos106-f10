// Upright packings of k^2+1 squares with total k^2 (units 1/k), type (B): grid lines at 0+,1+,...; all numbers of hits are k^2.
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <cstring>
#include <vector>
#include <algorithm>
#include <ctime>
#include <string>
#include <unordered_set>
#include <random>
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
