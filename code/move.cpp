// for a packing (upright projections given), smallest number r of upright squares that must get a new interval so that P (length p) also fits, load <= 1
#include <bits/stdc++.h>
using namespace std;typedef pair<double,double> I; // start,len
static const double E=1e-7;
static bool fits(const vector<I>&f,double a,double d){ if(a<-E||a+d>1+E)return false; // load on [a,a+d] of f plus d <=1
  auto ld=[&](double x){double s=0;for(auto&i:f)if(i.first<=x&&x<i.first+i.second)s+=i.second;return s;};
  if(ld(a+3e-7)+d>1+1e-6)return false;for(auto&i:f)if(i.first>a+E&&i.first<a+d-3e-7)if(ld(i.first+3e-7)+d>1+1e-6)return false;return true;}
static bool place(vector<I>&f,vector<double>&L,unsigned used){ int m=L.size();if(used==(1u<<m)-1)return true;
  vector<double>c={0,1};for(auto&i:f){c.push_back(i.first);c.push_back(i.first+i.second);}
  for(int j=0;j<m;j++)if(!(used>>j&1)){vector<double>s;for(double x:c){s.push_back(x);s.push_back(x-L[j]);}sort(s.begin(),s.end());double pr=-9;
    for(double a:s){if(a-pr<1e-9)continue;pr=a;if(fits(f,a,L[j])){f.push_back({a,L[j]});if(place(f,L,used|1u<<j)){f.pop_back();return true;}f.pop_back();}}}
  return false;}
int main(){int n,R;scanf("%d",&R);while(scanf("%d",&n)==1){vector<double>s(n),x(n),y(n);for(auto&v:s)scanf("%lf",&v);for(auto&v:x)scanf("%lf",&v);for(auto&v:y)scanf("%lf",&v);int ans=99;
  for(int r=0;r<=R&&ans==99;r++)for(unsigned S=0;S<(1u<<(n-1))&&ans==99;S++)if(__builtin_popcount(S)==r)for(int ax=0;ax<2&&ans==99;ax++){vector<I>f;vector<double>L={s[0]};for(int i=1;i<n;i++){if(S>>(i-1)&1)L.push_back(s[i]);else f.push_back({(ax?y:x)[i]-s[i]/2,s[i]});}
    if(place(f,L,0))ans=r;}
  printf("%d\n",ans);fflush(stdout);}}
