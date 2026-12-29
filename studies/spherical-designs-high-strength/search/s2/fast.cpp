// Approximate harmonics for search only. Real basis for the indicated azimuthal subspace.
#include <cmath>
#include <vector>
using namespace std;
extern "C" void basis(int t,int h,int kind,int n,double *xyz,double *out){
  int width=3*n;
  vector<double> c(width),s(width),z(n),r(n),b(2*n);
  for(int i=0;i<n;i++){
    z[i]=xyz[3*i+2]; r[i]=hypot(xyz[3*i],xyz[3*i+1]);
    b[i]=xyz[3*i]/r[i]; b[i+n]=xyz[3*i+1]/r[i];
    c[i]=1;
  }
  vector<double> p(n),q(n),d(n),e(n);
  for(int m=0;m<=t;m++){
    if(m){
      double a=m==1?sqrt(3.):sqrt(1.+0.5/m);
      for(int i=0;i<n;i++){
        double x=c[i],y=s[i];
        c[i]=a*(x*xyz[3*i]-y*xyz[3*i+1]);
        s[i]=a*(y*xyz[3*i]+x*xyz[3*i+1]);
      }
    }
    if(m%h)continue;
    for(int i=0;i<n;i++)p[i]=q[i]=d[i]=0,e[i]=1;
    // q,e current derivative and polynomial, d,p previous derivative and polynomial
    for(int l=m;l<=t;l++){
      if(l && (kind!=0 || !(l%2))){
        for(int j=0;j<=1;j++){
          if((j && !m)||(kind==1 && j!=(l%2))) continue;
          for(int i=0;i<n;i++){
            double u=j?s[i]:c[i],v=j?c[i]:-s[i];
            out[i]=e[i]*u;
            out[i+n]=(q[i]+(m*z[i]/r[i])*e[i])*u;
            out[i+2*n]=e[i]*(m/r[i])*v;
          }
          out+=width;
        }
      }
      double A=sqrt((2.*l+1)*(2*l+3)/((l+1.-m)*(l+1+m)));
      double B=l==m?0:sqrt((2.*l+3)*(l-m)*(l+m)/((2*l-1)*(l+1.-m)*(l+1+m)));
      for(int i=0;i<n;i++){
        double v=A*z[i]*e[i]-B*p[i],w=A*(z[i]*q[i]-r[i]*e[i])-B*d[i];
        p[i]=e[i];e[i]=v;d[i]=q[i];q[i]=w;
      }
    }
  }
}
