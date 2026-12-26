// triangle x/a+y/b<=1, x,y>=0 (units 1/k). Disjoint upright squares, each with upper right vertex in the triangle. minimise T - sum(covered) + sum (1-d)^2
#include <bits/stdc++.h>
using namespace std;typedef double D;
mt19937_64 g(5);D U(){return uniform_real_distribution<D>(0,1)(g);}
struct S{D r,t,d;}; // right, top, side
int main(){
 for(D K:{0.6,0.8,0.943,1.0,1.2,1.4142,1.5,1.6,1.7})for(D t:{0.15,0.25,0.4,0.6,0.7854}){
  D a=K*sin(t),b=K*cos(t),T=a*b/2,best=1e9;vector<S>B;
  for(int m=1;m<=5;m++)for(int rep=0;rep<150;rep++){
   vector<S>v(m);auto fix=[&](S&s){s.d=max(.01,min(s.d,3.0));D q=s.r/a+s.t/b;if(q>1){s.r/=q;s.t/=q;}};
   auto ok=[&](vector<S>&v){for(int i=0;i<m;i++){if(v[i].r<=0||v[i].t<=0)return false;for(int j=0;j<i;j++){auto&p=v[i];auto&q=v[j];if(p.r>q.r-q.d+1e-12&&q.r>p.r-p.d+1e-12&&p.t>q.t-q.d+1e-12&&q.t>p.t-p.d+1e-12)return false;}}return true;};
   auto f=[&](vector<S>&v){D c=T;for(auto&s:v)c+=(1-s.d)*(1-s.d)-min(s.r,s.d)*min(s.t,s.d);return c;};
   int tr=0;do{for(auto&s:v){s.r=U()*a;s.t=U()*b;s.d=U()*1.2;fix(s);}}while(!ok(v)&&++tr<20000);if(!ok(v))continue;
   D c=f(v),st=.3;for(int it=0;it<20000;it++){auto w=v;auto&s=w[g()%m];D e=st*pow(1e-4,(D)it/20000);int z=g()%7;if(z&1||z==0)s.r+=e*(U()-.5);if(z&2)s.t+=e*(U()-.5);if(z&4)s.d+=e*(U()-.5);
     if(m>1&&U()<.3){auto&q=w[g()%m];D dd=e*(U()-.5);q.t+=dd;q.r+=e*(U()-.5);fix(q);} fix(s);if(!ok(w))continue;D y=f(w);if(y<c){c=y;v=w;}}
   if(c<best){best=c;B=v;}}
  D u=sin(t)+cos(t),need=(K-K*K/2-.27614)/2;
  printf("K %.3f t %.3f u %.3f  T/2 %.4f min %.4f need %.4f %s n=%d ",K,t,u,T/2,best,need,K*(1-1/u)<.27614?"(inner ok)":"",(int)B.size());for(auto&s:B)printf("(%.2f %.2f %.2f)",s.r,s.t,s.d);puts(best<T/2-1e-6?" <T/2":"");}
}
