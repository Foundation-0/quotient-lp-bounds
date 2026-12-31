// High-precision moment sums used to refine numerical candidates.
#include <gmpxx.h>
#include <iostream>
#include <vector>
using namespace std;
using Real=mpf_class;
int main(){
  mpf_set_default_prec(256);
  int t,h,n;
  cin>>t>>h>>n;
  vector<Real> re((t+1)*(t+1)),im(re.size());
  for(int j=0;j<n;j++){
    Real a,b;
    cin>>a>>b;
    Real inv=2/(1+a*a+b*b),x=a*inv,y=b*inv,z=inv-1,u=1,v=0;
    for(int m=0;m<=t;m++){
      if(m%h==0){
        Real r=1,s=0,p;
        for(int l=m;l<=t;l++){
          int i=l*(t+1)+m;
          re[i]+=r*u; im[i]+=r*v;
          p=((2*l+1)*z*r-(l+m)*(l-m)*s/(l?l:1))/(l+1);
          s.swap(r);r.swap(p);
        }
      }
      Real w=(x*u-y*v)*(2*m+1)/(m+1);
      v=(y*u+x*v)*(2*m+1)/(m+1);
      w.swap(u);
    }
  }
  cout.precision(64);
  for(int l=1;l<=t;l++)for(int m=0;m<=l;m+=h){
    int i=l*(t+1)+m;
    cout<<l<<' '<<m<<' '<<re[i]<<' '<<im[i]<<'\n';
  }
}
