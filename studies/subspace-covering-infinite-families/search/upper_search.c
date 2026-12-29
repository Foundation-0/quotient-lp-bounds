/* Adaptation of prior search/cover.c. CPU only. Direct and quotient Hamming-space covering search.
   Build and command lines in upper.md. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <limits.h>

enum { NMAX=65536, MMAX=1024, VMAX=5000 };
static int q,n,r,N,M,V,full,dim;
static uint64_t state;

static unsigned choice(unsigned nchoices) {
    state ^= state >> 12;
    state ^= state << 25;
    state ^= state >> 27;
    return (unsigned)(((state * UINT64_C(2685821657736338717) >> 32) * nchoices) >> 32);
}
static int power(int x,int y) {
    int a=1;
    while(y-- > 0) a*=x;
    return a;
}
static void check(int ok, const char *message) {
    if(!ok) { fprintf(stderr,"error: %s\n", message); exit(2); }
}

/* This version uses arbitrary columns of an identity-augmented syndrome map. */
static int columns[10], best_centers[MMAX], best;
static int plus(int a,int b);
static int project(int x) {
    int v=x%N;
    for(int i=0,t=x/N;i<dim;i++,t/=q) for(int j=0;j<t%q;j++) v=plus(v,columns[i]);
    return v;
}
static int plus(int a,int b) {
    if(q==2) return a^b;
    int c=0;
    for(int p=1;a||b;a/=3,b/=3,p*=3) c+=p*((a%3+b%3)%3);
    return c;
}
static int wt(int x) {
    int w=0;
    for(;x;x/=q) w+=x%q!=0;
    return w;
}
static int mask[NMAX];
static unsigned short *ball;
#define BALL(x) (ball + (size_t)(x)*V)
static void prepare(void) {
    static unsigned char seen[NMAX];
    for(int x=0;x<full;x++) if(wt(x)<=r) {
        int z=project(x);
        if(!seen[z]) { mask[V++]=z; seen[z]=1; }
    }
    check(V<=VMAX,"ball too large");
    ball=malloc(sizeof *ball * N * V);
    check(ball!=NULL,"allocation failed");
    for(int x=0;x<N;x++) for(int j=0;j<V;j++) BALL(x)[j]=(unsigned short)plus(x,mask[j]);
}

/* Record the best trial even on failure, with its exact miss count. */
static void output(void) {
    printf("{\"q\":%d,\"n\":%d,\"R\":%d,\"columns\":[",q,n,r);
    for(int j=0;j<dim;j++) printf("%s%d",j?",":"",columns[j]);
    printf("],\"centers\":[");
    for(int j=0;j<M;j++) printf("%s%d",j?",":"",best_centers[j]);
    printf("],\"misses\":%d}\n",best*power(q,dim));
}
/* Weighted local search. loss[c] is the sum of weights on points covered
   only by c. The XOR of all covering centers identifies the sole center
   when the multiplicity drops to one. */
static int chosen[MMAX], hits[NMAX], owner[NMAX], holes[NMAX], pos[NMAX], H;
static int loss[NMAX], weight[NMAX], live[NMAX], tabu[NMAX], gain[NMAX];
static void add(int c) {
    live[c]=1;
    for(int i=0;i<V;i++) {
        int x=BALL(c)[i];
        if(hits[x]==0) {
            int last=holes[--H];
            holes[pos[x]]=last; pos[last]=pos[x];
            loss[c]+=weight[x];
            for(int j=0;j<V;j++) gain[BALL(x)[j]]-=weight[x];
        } else if(hits[x]==1) loss[owner[x]]-=weight[x];
        hits[x]++; owner[x]^=c;
    }
}
static void drop(int c) {
    live[c]=0;
    loss[c]=0;
    for(int i=0;i<V;i++) {
        int x=BALL(c)[i];
        hits[x]--; owner[x]^=c;
        if(hits[x]==0) {
            pos[x]=H; holes[H++]=x;
            for(int j=0;j<V;j++) gain[BALL(x)[j]]+=weight[x];
        } else if(hits[x]==1) loss[owner[x]]+=weight[x];
    }
}
static int search(int steps, int restart) {
    H=N;
    int base=16;
    for(int i=0;i<N;i++) {
        hits[i]=owner[i]=live[i]=tabu[i]=loss[i]=0;
        weight[i]=base; gain[i]=base*V; holes[i]=pos[i]=i;
    }
    for(int i=0;i<M;i++) {
        int c;
        do c=(int)choice(N); while(live[c]);
        chosen[i]=c; add(c);
    }
    int since=0, low=N;
    for(int step=1;step<=steps;step++) {
        if(H<best) {
            best=H; for(int b=0;b<M;b++) best_centers[b]=chosen[b];
            fprintf(stderr,"restart=%d step=%d uncovered=%d\n",restart,step,best);
        }
        if(H==0) return 1;
        if(H<low) low=H,since=0;
        since++;
        int noise=(since%30000>=27000);
        int h=holes[choice(H)], a=-1, top=INT_MIN;
        for(int j=0;j<V;j++) {
            int c=BALL(h)[j];
            int v=gain[c]+(int)choice(noise?32:10)-(tabu[c]>step?100000:0);
            if(v>top) top=v,a=c;
        }
        add(a);
        int id=-1;
        top=INT_MIN;
        for(int i=0;i<M;i++) {
            int c=chosen[i];
            int v=(int)choice(noise?32:10)-loss[c]-(tabu[c]>step?100000:0);
            if(v>top) top=v,id=i;
        }
        int d=chosen[id];
        drop(d); chosen[id]=a;
        tabu[d]=step+2+choice(5);
        tabu[a]=step+1+choice(M/12+1);
        if(step%8==0) {
            for(int i=0;i<H;i++) {
                int x=holes[i];
                ++weight[x];
                for(int j=0;j<V;j++) ++gain[BALL(x)[j]];
            }
        }
    }
    return 0;
}
static int arg(const char *s, int min, int max) {
    char *end;
    long t=strtol(s,&end,10);
    check(*s&&!*end&&t>=min&&t<=max,"invalid parameter");
    return (int)t;
}
int main(int argc,char **argv) {
    check(argc>=9,"cover q n R kernel_dim center_count seed steps restarts [columns]");
    q=arg(argv[1],2,3); n=arg(argv[2],1,q==2?20:10); r=arg(argv[3],1,4);
    dim=arg(argv[4],0,10); check(dim<n&&argc==9+dim,"bad dimension");
    full=power(q,n); N=power(q,n-dim); check(N<=NMAX,"space too large");
    for(int j=0;j<dim;j++) columns[j]=arg(argv[9+j],0,N-1);
    M=arg(argv[5],1,MMAX); check(M<=N,"too many centers");
    state=arg(argv[6],1,1000000000);
    int steps=arg(argv[7],1,1000000), restarts=arg(argv[8],1,1000000);
    prepare();
    best=NMAX;
    for(int rep=0;rep<restarts;rep++) if(search(steps,rep)) break;
    output(); free(ball);
    return 0;
}
