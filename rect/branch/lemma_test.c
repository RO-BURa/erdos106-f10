#include <stdio.h>
#include <stdlib.h>
#include <math.h>
static unsigned long long S=88172645463325252ULL;double R(){S^=S<<13;S^=S>>7;S^=S<<17;return (S>>11)*(1./9007199254740992.);}
typedef struct{double s,t,x,y;}Q;
#define NB 17
double BR[NB][7]={{0.000000,0.012270,0.500000,0.000000,0.012530,0.512600,0.500000},{0.012260,0.024100,0.500038,0.012480,0.025030,0.525400,0.512500},{0.024090,0.046470,0.500156,0.024980,0.050070,0.551300,0.525200},{0.046460,0.067270,0.500625,0.050020,0.075170,0.577900,0.551200},{0.067260,0.086630,0.501408,0.075120,0.100360,0.605200,0.577800},{0.086620,0.104650,0.502509,0.100310,0.125680,0.633100,0.605000},{0.104640,0.121430,0.503930,0.125630,0.151160,0.661700,0.632900},{0.121420,0.137070,0.505676,0.151110,0.176830,0.690900,0.661500},{0.137060,0.151640,0.507753,0.176780,0.202740,0.720900,0.690800},{0.151630,0.167810,0.510167,0.202680,0.234170,0.757800,0.720800},{0.167800,0.182660,0.513520,0.234120,0.266050,0.795800,0.757700},{0.182650,0.200550,0.517386,0.266000,0.309360,0.848200,0.795700},{0.200540,0.220140,0.523372,0.309310,0.365060,0.916600,0.848100},{0.220130,0.236930,0.532266,0.365000,0.422820,0.988500,0.916500},{0.236920,0.263090,0.542847,0.422760,0.546330,1.143900,0.988300},{0.263080,0.283110,0.569740,0.546270,0.713940,1.355000,1.143700},{0.283100,0.292900,0.614333,0.713870,1.000000,1.707200,1.354800}};
double rho(double t,double a,double b){double c=cos(t),s=sin(t);return fabs(a*c+b*s)+fabs(-a*s+b*c);}
double U(double t){return fabs(cos(t))+fabs(sin(t));} double G(Q a){return a.s/U(a.t)/2;} double H_(Q a){return a.s*U(a.t)/2;} double B(Q a){return a.s-a.s/U(a.t);}
double dm(Q a,Q b,double lo){double best=1e9,dy=b.y-a.y;for(int k=0;k<8;k++){double t=(k<4?a.t:b.t)+k*M_PI/2,nx=cos(t),ny=sin(t),r=(a.s*rho(a.t,nx,ny)+b.s*rho(b.t,nx,ny))/2-ny*dy;
 if(nx>1e-9){double d=r/nx;if(d<lo)d=lo;if(d<best)best=d;}else if(r<=nx*lo+1e-12&&lo<best)best=lo;}return best;}
double TH[9][2]={{0.00619,0.00626},{0.01226,0.01251},{0.02409,0.02501},{0.04646,0.05005},{0.06726,0.07515},{0.08662,0.10034},{0.11485,0.14093},{0.15163,0.20272},{0.20054,0.30934}},KQ[5][2]={{.05,.556},{.0866,.606},{.16,.74},{.2,.848},{.2929,1.7072}};
double val(int L,double*v){ // tilts signed in (-45,45]
 double e1=pow(10,-3*v[7]);Q a={.05+.95*v[0],(v[1]-.5)*M_PI/2*e1,0,0},b={.05+.95*v[2],(v[3]-.5)*M_PI/2*e1,0,0};double g=G(a)+G(b),w=-9;
 if(L<=2){b.y=(v[4]-.5)*2.2*(a.s+b.s)/2;double d=dm(a,b,g),al=a.s-B(a),e=al/2,up=al/2-b.y,dn=b.y+al/2,bs=B(b)/b.s;   // up: A reaches above the centre of B
  if(L==0){int sp=b.t>=0;double hi=sp?up:dn,lo=-(sp?dn:up),s=b.s;for(int k=0;k<NB;k++)if(bs>=BR[k][0]&&bs<=BR[k][1]){double cl=.5*s-BR[k][5]*B(b),cu=.5*s-BR[k][6]*B(b),q=-9;
     if(hi<=cl)q=BR[k][2]*s+(hi>=0?BR[k][3]:BR[k][4])*hi;else if(hi>=cu&&lo<=cl){for(double t=0;t<.3;t+=.02){double h=s/2+B(b)/2+t*B(b)-t*t*s/2;if(h>q)q=h;}}else if(lo<=cl)q=BR[k][2]*s+BR[k][3]*cl;
     if(q>-8&&q-(d-e)>w)w=q-(d-e);}}
  if(L==1){double dv=fabs(b.y);if(dv<=.5*(a.s+b.s))for(int k=0;k<9;k++)if(B(a)<=TH[k][0]*a.s&&bs<=TH[k][0])w=fmax(w,.5*(a.s+b.s)-TH[k][1]*dv-d);}
  if(L==2){double o=fmax(-up,-dn);if(o>=0)for(int k=0;k<9;k++)if(bs<=TH[k][0])w=fmax(w,b.s/2-TH[k][1]*o-(d-e));}
  return w;}
 // stacks: b above a, shift dx = b.x-a.x as chosen; largest gap of H is computed from the least dy
 b.x=(v[4]-.5)*1.2*(a.s+b.s)/2;Q p=a,q=b;p.t=a.t-M_PI/2;q.t=b.t-M_PI/2;p.x=a.y;p.y=-a.x;q.x=0;q.y=-b.x;double dy=dm(p,q,g),W=dy+H_(a)+H_(b)-a.s-b.s,dx=fabs(b.x),bb=B(a)+B(b);  // turned by -90 degrees
 if(L==3){for(double l=.5;l<60;l+=.125)w=fmax(w,l*bb-fmax(2*l,l*l)*W-dx);return w;}
 if(L==4){int mp=!(b.x>=0);/* right shift fits clockwise */for(int j=0;j<2;j++){Q z=j?b:a;if((z.t>=0)==mp&&z.t!=0)continue;for(int k=0;k<5;k++)if(B(z)<=KQ[k][0]*z.s&&dx<=.5*z.s-KQ[k][1]*B(z))w=fmax(w,.5*bb-W);}return w;}
 return -9;}
const char*N[]={"signed edge","tan bound pair","tan bound near","shift L","shift wrong way"};
int main(){for(int L=0;L<5;L++){double top=-9,tv[9];int st=0;for(int r=0;r<12000;r++){double v[9],q[9],f=-9;int g=0;do{for(int i=0;i<9;i++)v[i]=R();f=val(L,v);}while(f<-8&&++g<3000);if(f<-8)continue;st++;double h=.3;
 for(int it=0;it<1500;it++){for(int i=0;i<9;i++){q[i]=v[i]+(R()<.4?h*(R()-.5):0);q[i]=q[i]<0?0:q[i]>1?1:q[i];}double z=val(L,q);if(z>=f){f=z;for(int i=0;i<9;i++)v[i]=q[i];}else h=fmax(h*.99,1e-7);}
 if(f>top){top=f;for(int i=0;i<9;i++)tv[i]=v[i];}}printf("%-16s starts %d largest violation %.2e  at",N[L],st,top);for(int i=0;i<8;i++)printf(" %.4f",tv[i]);puts("");fflush(stdout);}}
