/* CPU only. Direct and quotient Hamming-space covering search.
   Build and command lines in covering.md. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <limits.h>

enum { NMAX=65536, MMAX=1024, VMAX=2048 };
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

/* Project using the kernels listed in covering.md. */
static int plus(int a,int b);
static int project(int x) {
    if(!dim) return x;
    if(q==3) {
        if(dim==1) {
            int t=full/3;
            return plus(x%t, (2*(x/t)%3)*((t-1)/2));
        }
        const int basis[4]={115,299,789,2192};
        for(int i=3;i>=0;i--) {
            int v=x/power(3,4+i);
            if(v!=0) x=plus(x,basis[i]);
            if(v==1) x=plus(x,basis[i]);
        }
        return x;
    }
    if(dim==1) return (x&(N-1))^((x&N)?63:0);
    if(dim==2) return (x&4095)^((x&4096)?6:0)^((x&8192)?7:0);
    int s=(x >> 7) << 3;
    for(int i=0;i<7;i++) if((x>>i)&1) s^=i+1;
    return s;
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
static int error[NMAX], mask[NMAX], nerr;
static unsigned short *ball;
#define BALL(x) (ball + (size_t)(x)*V)
static void prepare(void) {
    static unsigned char seen[NMAX];
    for(int x=0;x<full;x++) if(wt(x)<=r) {
        check(nerr<NMAX,"too many errors");
        error[nerr++]=x;
        int z=project(x);
        if(!seen[z]) { mask[V++]=z; seen[z]=1; }
    }
    check(V<=VMAX,"ball too large");
    ball=malloc(sizeof *ball * N * V);
    check(ball!=NULL,"allocation failed");
    for(int x=0;x<N;x++) for(int j=0;j<V;j++) BALL(x)[j]=(unsigned short)plus(x,mask[j]);
}

/* Verify the expanded code, walking all ambient errors. One bit per word. */
static void output(const int *centers, const char *method) {
    static int in[NMAX];
    int total=0, *words=malloc(sizeof(int)*M*power(q,dim));
    uint64_t *covered=calloc((full+63)/64,sizeof *covered);
    check(covered&&words,"allocation failed");
    for(int i=0;i<M;i++) check(!in[centers[i]]++,"duplicate center");
    for(int x=0;x<full;x++) if(in[project(x)]) {
        check(total<M*power(q,dim),"oversized fiber");
        words[total++]=x;
        for(int j=0;j<nerr;j++) {
            int u=plus(x,error[j]);
            covered[u>>6] |= UINT64_C(1) << (u&63);
        }
    }
    check(total==M*power(q,dim),"expansion failed");
    for(int u=0;u<full;u+=64) {
        uint64_t expected=full-u>=64?UINT64_MAX:(UINT64_C(1)<<(full-u))-1;
        check(covered[u>>6]==expected,"uncovered word");
    }
    printf("{\"q\":%d,\"n\":%d,\"R\":%d,\"size\":%d,\"method\":\"%s\",\"words\":[",q,n,r,total,method);
    for(int i=0;i<total;i++) printf("%s%d",i?",":"",words[i]);
    puts("]}");
    free(covered); free(words);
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
static int best=NMAX, initial[MMAX], count;
static int search(int steps, int restart) {
    H=N;
    int base=16;
    for(int i=0;i<N;i++) {
        hits[i]=owner[i]=live[i]=tabu[i]=loss[i]=0;
        weight[i]=base; gain[i]=base*V; holes[i]=pos[i]=i;
    }
    for(int i=0;i<M;i++) {
        int c;
        if(i<count) {
            int j=i+choice(count-i);
            c=initial[j]; initial[j]=initial[i]; initial[i]=c;
            check(c>=0&&c<N&&!live[c],"bad starting code");
        } else {
            do c=(int)choice(N); while(live[c]);
        }
        chosen[i]=c; add(c);
    }
    int since=0, low=N;
    for(int step=1;step<=steps;step++) {
        if(H<best) {
            best=H;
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
    return H==0;
}
static int arg(const char *s, int min, int max) {
    char *end;
    long t=strtol(s,&end,10);
    check(*s&&!*end&&t>=min&&t<=max,"invalid parameter");
    return (int)t;
}
int main(int argc,char **argv) {
    check(argc==10,"cover q n R kernel_dim center_count seed steps restarts use_stdin");
    q=arg(argv[1],2,3); n=arg(argv[2],1,q==2?20:10); r=arg(argv[3],1,4);
    dim=arg(argv[4],0,4);
    check(!dim||(dim==4&&n>=7&&q==2)||(dim==4&&q==3&&n==8)||(dim==1&&(q==3||n>=7))||(dim==2&&q==2&&n==14),"invalid quotient");
    full=power(q,n); N=power(q,n-dim); check(N<=NMAX,"space too large");
    M=arg(argv[5],1,MMAX); check(M<=N,"too many centers");
    state=arg(argv[6],1,1000000000);
    int steps=arg(argv[7],1,1000000), restarts=arg(argv[8],1,1000000);
    if(arg(argv[9],0,1)) {
        int x;
        while(scanf("%d",&x)==1) {
            check(count<MMAX&&x>=0&&x<N,"invalid initial center");
            initial[count++]=x;
        }
    }
    prepare();
    for(int rep=0;rep<restarts;rep++) if(search(steps,rep)) {
        output(chosen,dim?"weighted coset tabu":"weighted tabu");
        free(ball);
        return 0;
    }
    fprintf(stderr,"no cover found, best uncovered=%d\n",best);
    free(ball);
    return 1;
}
