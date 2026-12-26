// N tilted squares: E is possible only if (a) area with centre e and free corners, (b) mean ceil(sum X_j(a) - V) <= V-N+1, V = sum K - E. maximise E
#include <cstdio>
#include <cmath>
#include <algorithm>
#include <random>
#include <vector>
using namespace std;typedef double D;mt19937_64 G(11);D U(D a,D b){return a+(b-a)*(G()>>11)*0x1.0p-53;}
int N;const int R=720;
struct P{D K[4],t[4],s[4];};
D area(const P&p){D best=9,al=(5.-N)/(4*N);for(D e=.85;e<=1.03;e+=.01){D q=9-18*e+10*e*e;for(int i=0;i<N;i++){D m=sin(p.t[i])*cos(p.t[i]);q-=(p.K[i]-e)*(p.K[i]-e)+al*p.K[i]*p.K[i]*m;}best=min(best,q/(2*e));}return best;}
vector<D> X(const P&p){vector<D> x(R,0.);for(int i=0;i<N;i++){D c=cos(p.t[i]),s=sin(p.t[i]),K=p.K[i],w=K*(c+s)/2,pl=K*fabs(c-s)/2;
  for(int a=0;a<R;a++)for(int j=-3;j<=3;j++){D z=fabs((a+.5)/R-p.s[i]+j);if(z<w)x[a]+=min((w-z)/(s*c),K/max(c,s));}}return x;}
bool feas(const vector<D>&x,D V){D q=0;for(D v:x)q+=ceil(v-V-1e-9);return q/R<=V-N+1+1e-9;}
D val(const P&p){D S=0,I=0;for(int i=0;i<N;i++){S+=p.K[i];I+=p.K[i]*(1-1/(cos(p.t[i])+sin(p.t[i])));}D hi=min(area(p),I);if(hi<=0)return hi;auto x=X(p);
  // feasibility is monotone: smaller E, larger V is easier
  if(feas(x,S-hi))return hi;D lo=0;if(!feas(x,S-lo))return 0;for(int k=0;k<18;k++){D m=(lo+hi)/2;if(feas(x,S-m))lo=m;else hi=m;}return lo;}
int main(int n,char**v){N=atoi(v[1]);int T=atoi(v[2]);D B=0;P bp;
 for(int st=0;st<T;st++){P p;for(int i=0;i<N;i++){p.K[i]=U(.6,1.3);p.t[i]=U(.05,.785);p.s[i]=U(0,1);}D b=val(p);D h=.2;for(int it=0;it<2500;it++){P q=p;int i=G()%N,k=G()%3;D z=U(-1,1)*pow(10,U(-3.3,-.6));if(k==0)q.K[i]+=z;else if(k==1)q.t[i]=min(.785398,max(.01,q.t[i]+z));else q.s[i]+=z;if(U(0,1)<.3){int j=G()%N;q.K[j]+=U(-1,1)*pow(10,U(-3.3,-.8));}D f=val(q);if(f>=b){b=f;p=q;}}
  if(b>B){B=b;bp=p;}}
 printf("N %d E %.4f total %.4f |",N,B,3+B/3);for(int i=0;i<N;i++)printf(" K %.3f t %.3f s %.3f;",bp.K[i],bp.t[i],bp.s[i]-floor(bp.s[i]));puts("");}
