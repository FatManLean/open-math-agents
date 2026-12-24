// Independent second verifier for the CS9 horseshoe (hardware directed rounding, recursive bisection).
// g++ -O2 -std=c++17 -frounding-math -ffp-contract=off -fopenmp second_verifier.cpp -o second_verifier && ./second_verifier
// Integrates (u,v,z)=(ln x, ln y, z) piece by piece with a first-order (mean value) Lohner method.
#include <cfenv>
#include <cmath>
#include <cstdio>
#include <algorithm>
#include <vector>
#include <array>
using std::max; using std::min; using std::fabs;
// rounding mode is FE_UPWARD throughout; an interval [l,h] is stored as (-l,h)
struct I { double n, h; I():n(0),h(0){} I(double a):n(-a),h(a){} I(double nl,double hh,int):n(nl),h(hh){} double lo()const{return -n;} };
static inline I mk(double l,double h){ return I(-l,h,0); }
static inline I operator+(I a,I b){ return I(a.n+b.n,a.h+b.h,0); }
static inline I operator-(I a){ return I(a.h,a.n,0); }
static inline I operator-(I a,I b){ return I(a.n+b.h,a.h+b.n,0); }
static inline I operator*(I a,I b){ double al=-a.n,bl=-b.n;
  double hi=max(max(al*bl,al*b.h),max(a.h*bl,a.h*b.h));
  double ni=max(max(a.n*bl,a.n*b.h),max((-a.h)*bl,(-a.h)*b.h));
  if(!std::isfinite(al*bl+al*b.h+a.h*bl+a.h*b.h)) return I(NAN,NAN,0);   // never lose a NaN or an overflow
  return I(ni,hi,0); }
static inline I inv(I a){ if(!(a.lo()>0||a.h<0)) return I(NAN,NAN,0); return I((-1.0)/a.h,1.0/a.lo(),0); }  // -(1/h) rounded up, 1/l rounded up
static inline I operator/(I a,I b){ return a*inv(b); }
static inline double mag(I a){ return max(fabs(a.n),fabs(a.h)); }
static inline double mid(I a){ return 0.5*a.h-0.5*a.n; }
static inline I sym(double m){ return I(m,m,0); }
static inline I hull(I a,I b){ return I(max(a.n,b.n),max(a.h,b.h),0); }
static inline bool in(I a,I b){ return a.n<b.n && a.h<b.h; }
static inline bool nan_(I a){ return !(a.n==a.n&&a.h==a.h); }
static I expi(I a){                                   // exp(a), |a|<=4: exp(a/32)^32
  if(!(mag(a)<=4)) return I(NAN,NAN,0);
  auto f=[](double t){ I w=I(t)*I(0.03125), s(1.0); for(int k=9;k>=1;k--) s=s*w/I((double)k)+I(1.0);
    s=s+sym(1e-15); for(int i=0;i<5;i++) s=s*s; return s; };          // tail (1/8)^10/10! * 1.2 < 1e-15
  return mk(f(a.lo()).lo(), f(a.h).h); }
const int K=10;
typedef std::array<I,3> V; typedef std::array<std::array<I,3>,3> M3;
static I FIF, SIX(6.0), FOUR(4.0), TWO(2.0);
struct Ser{ I x[K+2],y[K+2],z[K+2],U[K+2],W[K+2]; };
static void ser(const V&p,Ser&s,int n){ s.x[0]=p[0];s.y[0]=p[1];s.z[0]=p[2];s.U[0]=p[1]-FOUR;s.W[0]=SIX-p[2]*FIF;
  for(int k=0;k<n;k++){ I a(0.0),b(0.0); for(int i=0;i<=k;i++){a=a+s.x[i]*s.U[k-i];b=b+s.y[i]*s.W[k-i];}
    I d=inv(I(k+1.0)); s.x[k+1]=a*d; s.y[k+1]=b*d; s.z[k+1]=(FOUR*s.x[k]+SIX*s.y[k]-TWO*s.z[k])*d; s.U[k+1]=s.y[k+1]; s.W[k+1]=-(s.z[k+1]*FIF);} }
static void jac(const V&p,I h,M3&J){ Ser s; ser(p,s,K); I hp[K+2]; hp[0]=I(1.0); for(int k=1;k<=K;k++) hp[k]=hp[k-1]*h;
  for(int c=0;c<3;c++){ I x[K+1],y[K+1],z[K+1],W[K+1]; x[0]=c==0?p[0]:I(0.0); y[0]=c==1?p[1]:I(0.0); z[0]=I(c==2?1.0:0.0); W[0]=-(z[0]*FIF);
    I ru(c==0?1.0:0.0), rv(c==1?1.0:0.0), rz=z[0];
    for(int k=0;k<K;k++){ I a(0.0),b(0.0); for(int i=0;i<=k;i++){a=a+x[i]*s.U[k-i]+s.x[i]*y[k-i]; b=b+y[i]*s.W[k-i]+s.y[i]*W[k-i];}
      I d=inv(I(k+1.0)); ru=ru+y[k]*d*hp[k+1]; rv=rv+W[k]*d*hp[k+1];
      x[k+1]=a*d;y[k+1]=b*d;z[k+1]=(FOUR*x[k]+SIX*y[k]-TWO*z[k])*d;W[k+1]=-(z[k+1]*FIF); rz=rz+z[k+1]*hp[k+1]; }
    J[0][c]=ru;J[1][c]=rv;J[2][c]=rz; } }
static bool rough(const V&X,I T,V&N){ auto G=[&](const V&B){ return V{X[0]*expi(T*(B[1]-FOUR)),X[1]*expi(T*(SIX-B[2]*FIF)),X[2]+T*(FOUR*B[0]+SIX*B[1]-TWO*B[2])}; };
  N=G(X); for(int it=0;it<12;it++){ V B; for(int i=0;i<3;i++){ I a=hull(N[i],X[i]); double w=0.1*(a.h+a.n)+1e-12*fabs(a.h); B[i]=I(a.n+w,a.h+w,0);} 
    N=G(B); if(in(N[0],B[0])&&in(N[1],B[1])&&in(N[2],B[2])&&B[0].lo()>0&&B[1].lo()>0){ N=G(N); return !nan_(N[0])&&!nan_(N[1])&&!nan_(N[2]); } }
  return false; }
struct Set{ double c[3],A[3][2],Q[3][3],r[3]; };       // x=c0 e^{d0}, y=c1 e^{d1}, z=c2+d2, d=A xi+Q rho, |xi|<=1, |rho|<=r
static V box(const Set&s){ V d; for(int i=0;i<3;i++){ double m=0; for(int j=0;j<2;j++) m+=fabs(s.A[i][j]); for(int j=0;j<3;j++) m+=fabs(s.Q[i][j])*s.r[j]; d[i]=sym(m);} 
  return V{I(s.c[0])*expi(d[0]),I(s.c[1])*expi(d[1]),I(s.c[2])+d[2]}; }
static double ldev(I q){ double e=mag(q-I(1.0)); return e<=0.5?2*e:NAN; }
static bool step(Set&s,const V&X,const V&Y,double hd){ I h(hd); V p{I(s.c[0]),I(s.c[1]),I(s.c[2])}; Ser a,b; ser(p,a,K); ser(Y,b,K+1);
  I du(0.0),dv(0.0),dz(0.0),hp(1.0); for(int k=1;k<=K+1;k++){ hp=hp*h; const Ser&t=k<=K?a:b; I ik=inv(I((double)k)); du=du+t.U[k-1]*ik*hp; dv=dv+t.W[k-1]*ik*hp; dz=dz+t.z[k]*hp; }
  // note: for k=K+1 the coefficients are taken over the whole rough enclosure (Lagrange remainder)
  V q{p[0]*expi(du),p[1]*expi(dv),p[2]+dz}; Set n; double e[3]; for(int i=0;i<3;i++) n.c[i]=mid(q[i]);
  e[0]=ldev(q[0]/I(n.c[0])); e[1]=ldev(q[1]/I(n.c[1])); e[2]=mag(q[2]-I(n.c[2])); M3 J; jac(X,h,J);
  for(int i=0;i<3;i++) for(int j=0;j<2;j++){ I m(0.0); for(int k=0;k<3;k++) m=m+J[i][k]*I(s.A[k][j]); n.A[i][j]=mid(m); e[i]+=mag(m-I(n.A[i][j])); }
  M3 Z; for(int i=0;i<3;i++) for(int j=0;j<3;j++){ I m(0.0); for(int k=0;k<3;k++) m=m+J[i][k]*I(s.Q[k][j]); Z[i][j]=m; }
  // approximate Gram-Schmidt on the weighted columns, largest first
  double B[3][3],l[3]; int o[3]={0,1,2}; for(int j=0;j<3;j++){ l[j]=0; for(int i=0;i<3;i++){B[i][j]=mid(Z[i][j]);l[j]+=B[i][j]*B[i][j];} l[j]*=s.r[j]*s.r[j]; }
  std::sort(o,o+3,[&](int a,int b){return l[a]>l[b];});
  for(int j=0;j<3;j++){ double v[3]; for(int i=0;i<3;i++) v[i]=B[i][o[j]]; for(int t=0;t<2;t++) for(int k=0;k<j;k++){ double d=0; for(int i=0;i<3;i++) d+=v[i]*n.Q[i][k]; for(int i=0;i<3;i++) v[i]-=d*n.Q[i][k]; }
    double m=std::sqrt(v[0]*v[0]+v[1]*v[1]+v[2]*v[2]); if(!(m>1e-200)) return false; for(int i=0;i<3;i++) n.Q[i][j]=v[i]/m; }
  M3 C; auto q_=[&](int i,int j){return I(n.Q[i%3][j%3]);}; for(int i=0;i<3;i++) for(int j=0;j<3;j++) C[i][j]=q_(i+1,j+1)*q_(i+2,j+2)-q_(i+1,j+2)*q_(i+2,j+1);
  I det=q_(0,0)*C[0][0]+q_(0,1)*C[0][1]+q_(0,2)*C[0][2]; I id=inv(det);
  for(int i=0;i<3;i++){ double m=0; for(int k=0;k<3;k++) m+=mag(C[k][i]*id)*e[k];
    for(int j=0;j<3;j++){ I t(0.0); for(int k=0;k<3;k++) t=t+C[k][i]*id*Z[k][j]; m+=mag(t)*s.r[j]; } n.r[i]=m; if(!(m<1e6)) return false; }
  s=n; return true; }
struct H{ I a,b,al,be,de; };
static bool ret(const H&N,I xe,double t0,double t1,const H*tg,int nt,I&qx,I*w,double&tau){
  Set s{}; double x0=xe.lo(),x1=xe.h, xm=min(max(std::sqrt(x0*x1),x0),x1), rx=max(std::log(x1/xm),std::log(xm/x0))+1e-13; I E1=expi(I(rx))*I(xm),E0=expi(I(-rx))*I(xm);
  if(!(E1.lo()>=x1&&E0.h<=x0)) return false; double tm=0.5*(t0+t1), tr=max(t1-tm,tm-t0); // rounded up (tm is any float in between)
  I tmI(tm); double tr2=max(mag(I(t1)-tmI),mag(tmI-I(t0))); tr=max(tr,tr2); I zc=N.al+N.be*I(xm)+N.de*tmI;
  s.c[0]=xm;s.c[1]=4;s.c[2]=mid(zc); I a1=N.be*mk(E0.lo(),E1.h)*I(rx),a2=N.de*I(tr); s.A[0][0]=rx;s.A[2][0]=mid(a1);s.A[2][1]=mid(a2);
  for(int i=0;i<3;i++) s.Q[i][i]=1; s.r[2]=mag(a1-I(s.A[2][0]))+mag(a2-I(s.A[2][1]))+mag(zc-I(s.c[2]));
  int ph=0; double T=0; // 0 start,1 above,2 crossing down,3 below,4 crossing up
  for(int it=0;it<2000;it++){ V X=box(s); if(nan_(X[0])||nan_(X[1])||nan_(X[2])) return false;
    double rate=max(max(fabs(X[1].h-4),fabs(6-X[2].h/5)),max(fabs(6-X[2].lo()/5),4.0)), h=min(0.05,0.55/rate); bool last=false;
    if(ph>=3){ double v=6-s.c[2]/5; if(v>0){ double L=std::log(4/s.c[1]),d=L/v,zd=4*s.c[0]+6*s.c[1]-2*s.c[2]; if(d<0.2){ for(int k=0;k<3;k++) d=L/max(v-0.1*zd*d,0.05); } if(d<=h){h=max(d,1e-6);last=true;} } }
    V Y; int tr_=0; while(!rough(X,mk(0,h),Y)){ h*=0.5; last=false; if(++tr_>5) return false; }
    if(!step(s,X,Y,h)) return false; T+=h; V X1=box(s); double yh=min(X1[1].h,Y[1].h); I dv=SIX-Y[2]*FIF; bool inc=dv.lo()>0,dec=dv.h<0;
    if(ph==0){ if(!inc) return false; ph=1; }
    else if(ph==1){ if(Y[1].lo()>4){} else if(dec) ph= yh<4?3:2; else return false; }
    else if(ph==2){ if(!dec) return false; if(yh<4) ph=3; }
    else if(ph==3){ if(Y[1].h<4){} else if(inc) ph=4; else return false; }
    else if(!inc) return false;
    if(last&&ph>=3){ V&F=X1; double gap=mag(F[1]-FOUR), eta=1.5*gap/fabs((F[1]*(SIX-F[2]*FIF)).lo())+1e-12; V G; if(!rough(F,sym(eta),G)) return false;
      I gy=G[1]*(SIX-G[2]*FIF), gz=FOUR*G[0]+SIX*G[1]-TWO*G[2]; if(!(gy.lo()>0&&(I(gy.lo())*I(eta)).lo()>gap)) return false;
      I ex=sym(eta)*(G[1]-FOUR); qx=F[0]*expi(ex); tau=T+eta; I rho=gz/gy; double r0=mid(rho); I dev=(FOUR-F[1])*(rho-I(r0));
      for(int j=0;j<nt;j++){ const H&M=tg[j]; I g[3]={-(M.be*F[0]),-(F[1]*I(r0)),I(1.0)}; double m=0;
        for(int k=0;k<2;k++){ I t(0.0); for(int i=0;i<3;i++) t=t+g[i]*I(s.A[i][k]); m+=mag(t);} for(int k=0;k<3;k++){ I t(0.0); for(int i=0;i<3;i++) t=t+g[i]*I(s.Q[i][k]); m+=mag(t)*s.r[k]; }
        w[j]=I(s.c[2])+(FOUR-I(s.c[1]))*I(r0)-M.be*I(s.c[0])-M.al+sym(m)+dev-M.be*ex*G[0]; } return true; } }
  return false; }
static bool left(I x,const H&M){return x.h<M.a.lo();} static bool right(I x,const H&M){return x.lo()>M.b.h;}
static I rat(double p,double q){ return I(p)/I(q); }
static bool inner(const H&N,double x0,double x1,double t0,double t1,const H*tg,int nt,int dep,long&cnt,double&tm){
  I x,w[2]; double tau; cnt++; bool ok=ret(N,mk(x0,x1),t0,t1,tg,nt,x,w,tau);
  if(ok) for(int j=0;j<nt;j++) ok=ok&&(left(x,tg[j])||right(x,tg[j])||mag(w[j])<tg[j].de.lo());
  if(ok){ tm=max(tm,tau); return true; } if(dep>16) return false;
  double du=std::log(x1/x0), dz=(t1-t0)*mid(N.de);     // bisect the longer side
  if(2*du>dz){ double m=std::sqrt(x0*x1); return inner(N,x0,m,t0,t1,tg,nt,dep+1,cnt,tm)&&inner(N,m,x1,t0,t1,tg,nt,dep+1,cnt,tm); }
  double m=0.5*(t0+t1); return inner(N,x0,x1,t0,m,tg,nt,dep+1,cnt,tm)&&inner(N,x0,x1,m,t1,tg,nt,dep+1,cnt,tm); }
static bool edge(const H&N,I e,double t0,double t1,const H*tg,int nt,int sg,int dep,long&cnt,double&tm){ I x,w[2]; double tau; cnt++;
  bool ok=ret(N,e,t0,t1,tg,0,x,w,tau); if(ok) for(int j=0;j<nt;j++) ok=ok&&(sg<0?left(x,tg[j]):right(x,tg[j])); if(ok){tm=max(tm,tau);return true;}
  if(dep>16) return false; double m=0.5*(t0+t1); return edge(N,e,t0,m,tg,nt,sg,dep+1,cnt,tm)&&edge(N,e,m,t1,tg,nt,sg,dep+1,cnt,tm); }
int main(){ fesetround(FE_UPWARD); FIF=rat(1,5);
  // N = { a<=x<=b, |z-(alpha+beta x)|<=delta } on y=4;  same data as answer.json
  H N[2]={ {rat(1,8000),rat(23,500),rat(9,2),rat(25,1),rat(13,10)}, {rat(23,100),rat(59,20),rat(29,5),rat(6,1),rat(18,5)} };
  bool all=true; double tm=0; int nt[2]={2,1};           // N0 covers N0,N1;  N1 covers N0
  for(int i=0;i<2;i++){ long c=0; int sl=i==0?1:-1; bool e=edge(N[i],N[i].a,-1,1,N,nt[i],sl,0,c,tm)&&edge(N[i],N[i].b,-1,1,N,nt[i],-sl,0,c,tm);
    printf("N%d edges: %s (%ld pieces)\n",i,e?"verified":"FAILED",c); fflush(stdout);
    const int nx=i==0?200:128, nz=i==0?40:160; std::vector<double> g(nx+1); double lo=N[i].a.lo(),hi=N[i].b.h; for(int k=0;k<=nx;k++) g[k]=lo*std::pow(hi/lo,(double)k/nx); g[0]=lo;g[nx]=hi;
    long cnt=0; int bad=0; double tmx=0;
    #pragma omp parallel for schedule(dynamic) reduction(+:cnt,bad) reduction(max:tmx)
    for(int k=0;k<nx;k++){ fesetround(FE_UPWARD); for(int j=0;j<nz;j++){ long q=0; double t=0; double t0=j*2.0/nz-1, t1=(j+1)*2.0/nz-1; if(j==0)t0=-1; if(j==nz-1)t1=1; if(!inner(N[i],g[k],g[k+1],t0,t1,N,nt[i],0,q,t)) bad++; cnt+=q; tmx=max(tmx,t);} }
    tm=max(tm,tmx); printf("N%d interior: %s (%ld pieces)\n",i,bad?"FAILED":"verified",cnt); fflush(stdout); all=all&&e&&!bad; }
  printf("max return time <= %.6f\n%s\n",tm,all?"ALL COVERING RELATIONS VERIFIED":"NOT VERIFIED"); return !all; }
