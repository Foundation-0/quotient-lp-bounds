// Adapted from the earlier low-dimensional search for these dimension ranges.
// Sparse, scaled contact residual. Numerical search only. After the earlier
// hinge method. Keep the initial residual at extended precision and update
// the norm by rationalizing the difference of two square roots.
#include <math.h>
#include <stdlib.h>
#include <string.h>
typedef struct {int i, j; double constant;} Contact;
static Contact *pairs;
static int count;

int prepare(int n, int d, const double *x, double target, double step, double band) {
    free(pairs);
    pairs = malloc((size_t)n*(n-1)/2*sizeof(Contact));
    if (!pairs) return -1;
    count = 0;
    long double norm[n];
    for (int i=0;i<n;i++) {
        long double a=0;
        for (int k=0;k<d;k++) a+=(long double)x[i*d+k]*x[i*d+k];
        norm[i]=sqrtl(a);
        for (int j=0;j<i;j++) {
            long double c=0;
            for (int k=0;k<d;k++) c+=(long double)x[i*d+k]*x[j*d+k];
            c-=target*norm[i]*norm[j];
            if (c > -band) pairs[count++] = (Contact){i,j,(double)(c/step)};
        }
    }
    return count;
}

static inline __attribute__((always_inline))
double loss(int n,int d,const double *restrict x,const double *restrict z,
            double *restrict g,double target,double step) {
    double r[n],delta[n],sum[n];
    memset(g,0,n*d*sizeof(double));
    memset(sum,0,n*sizeof(double));
    for (int i=0;i<n;i++) {
        double q=0;
        for (int k=i*d;k<(i+1)*d;k++) q+=z[k]*(2*x[k]+step*z[k]);
        r[i]=sqrt(1+step*q);
        delta[i]=q/(1+r[i]);
    }
    double f=0;
    for (int l=0;l<count;l++) {
        int i=pairs[l].i, j=pairs[l].j;
        int a=d*i, b=d*j;
        double change=0;
        for (int k=0;k<d;k++)
            change+=z[a+k]*(x[b+k]+step*z[b+k])+z[b+k]*x[a+k];
        double w=pairs[l].constant+change-target*(delta[i]*r[j]+delta[j]);
        if (w<=0) continue;
        f+=w*w;
        for (int k=0;k<d;k++) {
            g[a+k]+=w*(x[b+k]+step*z[b+k]);
            g[b+k]+=w*(x[a+k]+step*z[a+k]);
        }
        sum[i]+=w*r[j]; sum[j]+=w*r[i];
    }
    for (int i=0;i<n;i++) {
        double c=target*sum[i]/r[i];
        for (int k=i*d;k<(i+1)*d;k++) g[k]-=c*(x[k]+step*z[k]);
    }
    return 0.5*f;
}

double objective(int n, int d, const double *x,const double *z,double *g,double t,double h) {
#define SPECIALIZE(D) case D: return loss(n,D,x,z,g,t,h)
    switch (d) {
        SPECIALIZE(5);
        SPECIALIZE(6);
        SPECIALIZE(7);
        SPECIALIZE(8);
        SPECIALIZE(9);
        SPECIALIZE(10);
        SPECIALIZE(11);
        SPECIALIZE(12);
        SPECIALIZE(33);
        SPECIALIZE(34);
        SPECIALIZE(35);
        SPECIALIZE(36);
        SPECIALIZE(37);
        SPECIALIZE(38);
        SPECIALIZE(39);
        SPECIALIZE(40);
        SPECIALIZE(41);
        SPECIALIZE(42);
        SPECIALIZE(43);
        SPECIALIZE(44);
        SPECIALIZE(45);
        SPECIALIZE(46);
        SPECIALIZE(47);
        SPECIALIZE(48);
        default: abort();
    }
}
