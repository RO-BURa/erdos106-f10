#include "lp.h"
// Stage 1: every face (order graph) is covered by k lines, except where one of the needed overlaps fails: recursion into that part.
struct Rel{bool e[2][NU][NU];};              // e[ax][i][j]: hi_i <= lo_j on the axis ax
Row rowE(int ax,int i,int j){Row r;r.a[3*i+ax]=1;r.a[W(i)]=1;r.a[3*j+ax]=-1;return r;}
Tab*B0;mt19937 rg(1);
void base(){Tab*T=B0=new Tab;T->m=0;for(int j=0;j<NV;j++){T->nb[j]=j;T->pos[j]=-(j+1);T->z[j]=0;}T->z[NV]=0;for(int i=0;i<NU;i++)T->z[W(i)]=-1;
 {Row r;for(int i=0;i<NU;i++)r.a[W(i)]=1;r.b=KK*KK+.5;add(*T,r);pivot(*T,0,W(0));for(int j=0;j<NV;j++)if(T->z[j]<1e-12)T->z[j]=1e-11*(1+((j*7919)%1000)/1000.);}
 for(int i=0;i<NU;i++)for(int f=0;f<2;f++){Row r;r.a[3*i+f]=1;r.a[W(i)]=1;r.b=KK;add(*T,r);}}
// maximise c x over the face; T must be primal feasible and contain the row total >= k^2
bool maxi(Tab&N,const D*c0,D stop,D&v){for(int j=0;j<=NV;j++)N.z[j]=0;for(int v=0;v<NV;v++){D f=c0[v];if(f==0)continue;if(N.pos[v]<0)N.z[-N.pos[v]-1]-=f;else{D*A=N.a[N.pos[v]];for(int j=0;j<NV;j++)N.z[j]+=f*A[j];N.z[NV]+=f*A[NV];}}
 lps++;for(int it=0;it<5000;it++){if(N.z[NV]>stop){v=N.z[NV];return true;}int c=-1;if(it<1000){D m=-1e-9;for(int j=0;j<NV;j++)if(N.z[j]<m){m=N.z[j];c=j;}}else for(int j=0;j<NV;j++)if(N.z[j]<-1e-9&&(c<0||N.nb[j]<N.nb[c]))c=j;if(c<0){v=N.z[NV];return true;}
  int q=-1;D w=1e99;for(int i=0;i<N.m;i++)if(N.a[i][c]>1e-8){D v=max(N.a[i][NV],0.)/N.a[i][c];if(v<w-1e-12||(v<w+1e-12&&N.bas[i]<N.bas[q])){w=v;q=i;}}if(q<0){puts("unbounded");exit(1);}pivot(N,q,c);}
 puts("primal cycling");exit(1);}
typedef vector<D> Pt;
Pt point(const Tab&T){Pt p(NV);for(int v=0;v<NV;v++)p[v]=val(T,v);return p;}
bool build(Tab&T,const Rel&R){T.copy(*B0);for(int a=0;a<2;a++)for(int i=0;i<NU;i++)for(int j=0;j<NU;j++)if(R.e[a][i][j])add(T,rowE(a,i,j));if(!feas(T))return false;
 Row t;t.b=-(KK*KK-1e-8);for(int i=0;i<NU;i++)t.a[W(i)]=-1;add(T,t);return feas(T);}
const D EPS=1e-5;
D gap(const Pt&x,int a,int i,int j){return x[3*i+a]+x[W(i)]-x[3*j+a];}
// closure; pool gets points of the face, at least one with hi_i>lo_j for every relation that does not hold on the whole face
void closure(Tab&T,Rel&R,vector<Pt>&P){D v;for(int t=0;t<8;t++){D c[NV];for(int j=0;j<NV;j++)c[j]=(D)(rg()%2001)/1000-1;maxi(T,c,1e9,v);P.push_back(point(T));}
 for(int a=0;a<2;a++)for(int i=0;i<NU;i++)for(int j=0;j<NU;j++)if(i!=j&&!R.e[a][i][j]){bool pos=false;for(auto&x:P)if(gap(x,a,i,j)>EPS){pos=true;break;}if(pos)continue;maxi(T,rowE(a,i,j).a,1e9,v);if(v>EPS)P.push_back(point(T));else R.e[a][i][j]=true;}}
bool grid(Tab&T,const vector<Pt>&P){for(int i=0;i<NU;i++){bool z=true;for(auto&x:P)if(x[W(i)]>EPS)z=false;if(z){D c[NV]={0},v;c[W(i)]=1;maxi(T,c,1e9,v);if(v<=EPS)return true;}}return false;}
// canonical form under relabelling and the 8 symmetries
string canon(const Rel&R0){string best;for(int g=0;g<8;g++){Rel R;for(int a=0;a<2;a++){int b=(g&4)?1-a:a;bool f=g>>a&1;for(int i=0;i<NU;i++)for(int j=0;j<NU;j++)R.e[a][i][j]=f?R0.e[b][j][i]:R0.e[b][i][j];}
  auto code=[&](int i,int j){return R.e[0][i][j]|R.e[0][j][i]<<1|R.e[1][i][j]<<2|R.e[1][j][i]<<3;};
  auto refine=[&](vector<int>&c){for(;;){vector<pair<vector<int>,int>>k(NU);for(int i=0;i<NU;i++){vector<int>q;for(int j=0;j<NU;j++)if(j!=i)q.push_back(c[j]*16+code(i,j));sort(q.begin(),q.end());q.insert(q.begin(),c[i]);k[i]={q,i};}sort(k.begin(),k.end());vector<int>d(NU);int m=0,cc=0;for(int t=0;t<NU;t++){if(t&&k[t].first!=k[t-1].first)cc=t;d[k[t].second]=cc;}for(int t=0;t<NU;t++)m+=d[t]!=c[t];c=d;if(!m)return;}};
  struct Rec{static void go(vector<int>c,decltype(refine)&rf,decltype(code)&cd,string&best){rf(c);int cell=-1;vector<int>num(NU,0);for(int v:c)num[v]++;for(int t=0;t<NU;t++)if(num[t]>1){cell=t;break;}
    if(cell<0){vector<int>o(NU);for(int i=0;i<NU;i++)o[c[i]]=i;string s;for(int i=0;i<NU;i++)for(int j=i+1;j<NU;j++)s+=(char)('a'+cd(o[i],o[j]));if(best.empty()||s<best)best=s;return;}
    for(int i=0;i<NU;i++)if(c[i]==cell){vector<int>d=c;for(int j=0;j<NU;j++)if(j!=i&&c[j]==cell)d[j]=cell+1;go(d,rf,cd,best);}}};
  Rec::go(vector<int>(NU,0),refine,code,best);}return best;}
Rel fromCanon(const string&s){Rel R;memset(&R,0,sizeof R);int p=0;for(int i=0;i<NU;i++)for(int j=i+1;j<NU;j++){int c=s[p++]-'a';R.e[0][i][j]=c&1;R.e[0][j][i]=c>>1&1;R.e[1][i][j]=c>>2&1;R.e[1][j][i]=c>>3&1;}return R;}
unordered_set<string>raw,seen;vector<string>todo;long grids=0,cov=0,open_=0,kids=0,empty_=0;FILE*fo;
void push(Rel R){string q=canon(R);if(!raw.insert(q).second)return;Tab*T=new Tab;if(!build(*T,R)){empty_++;delete T;return;}vector<Pt>P;closure(*T,R,P);if(grid(*T,P)){grids++;delete T;return;}delete T;string c=canon(R);if(seen.insert(c).second)todo.push_back(c);}
int cost[2][NU][NU];bool ov[2][NU][NU];int bestc;vector<int>asg,basg;
void dfs(int i,int c){if(c>=bestc)return;if(i==NU){bestc=c;basg=asg;return;}bool nx=false,ny=false;for(int l=0;l<2*KK;l++){int a=l<KK?0:1;int used=0,lines=0;for(int t=0;t<i;t++)used+=asg[t]==l;if(!used){vector<bool>u(2*KK);for(int t=0;t<i;t++)u[asg[t]]=true;for(bool b:u)lines+=b;if(lines>=KK)continue;if(a==0){if(nx)continue;nx=true;}else{if(ny)continue;ny=true;}}
  int d=0;bool ok=true;for(int t=0;t<i&&ok;t++)if(asg[t]==l){if(!ov[a][t][i])ok=false;else d+=cost[a][t][i]+cost[a][i][t];}if(!ok)continue;asg[i]=l;dfs(i+1,c+d);asg[i]=-1;}}
int main(int c,char**v){GOAL=KK*KK-1e-7;base();T0=clock();TL=atof(v[2]);FILE*f=fopen(v[1],"r");fo=fopen(v[3],"w");char b[200];unordered_set<string>L;while(fscanf(f,"%199s",b)==1)L.insert(b);
 for(auto&s:L){Rel R;memset(&R,0,sizeof R);int p=0;for(int i=0;i<NU;i++)for(int j=i+1;j<NU;j++){int k=s[p++]-'0';int a=k%2?j:i,q=k%2?i:j;R.e[k<2?0:1][a][q]=true;}push(R);}
 printf("strings %zu raw %zu faces %zu grids %ld time %.1f\n",L.size(),raw.size(),todo.size(),grids,(clock()-T0)/(D)CLOCKS_PER_SEC);fflush(stdout);
 Tab*T=new Tab,*N=new Tab;size_t h=0;for(;h<todo.size();h++){if((clock()-T0)/(D)CLOCKS_PER_SEC>TL)break;if(h%2000==0){printf("  %zu/%zu cov %ld open %ld grids %ld\n",h,todo.size(),cov,open_,grids);fflush(stdout);}
  Rel R=fromCanon(todo[h]);if(!build(*T,R)){puts("?? empty");continue;}
  for(int a=0;a<2;a++)for(int i=0;i<NU;i++)for(int j=0;j<NU;j++)if(i!=j){ov[a][i][j]=!R.e[a][i][j]&&!R.e[a][j][i];}
  for(int a=0;a<2;a++)for(int i=0;i<NU;i++)for(int j=0;j<NU;j++){cost[a][i][j]=0;if(i!=j&&ov[a][i][j]){Row r=rowE(a,i,j);D m[NV],w;for(int t=0;t<NV;t++)m[t]=-r.a[t];maxi(*T,m,1e-4,w);cost[a][i][j]=w>-EPS;}}
  bestc=1000;asg.assign(NU,-1);dfs(0,0);
  if(bestc==1000){open_++;fprintf(fo,"%s\n",todo[h].c_str());continue;}
  cov++;for(int i=0;i<NU;i++)for(int j=0;j<NU;j++)if(i!=j&&basg[i]==basg[j]){int a=basg[i]<KK?0:1;if(cost[a][i][j]){Rel S=R;S.e[a][i][j]=true;kids++;push(S);}}}
 printf("k %d %s states %zu/%zu covered by lines %ld, no cover %ld, grids %ld, children %ld, lps %ld time %.1f\n",KK,h<todo.size()?"TIME":"done",h,todo.size(),cov,open_,grids,kids,lps,(clock()-T0)/(D)CLOCKS_PER_SEC);}
