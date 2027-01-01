/* Exhaust nonzero pairs of binary circulants A,B, modulo block exchange
 * and independent cyclic shifts. HX=[A B], HZ=[B^t A^t]. All X and Z
 * logical distances coincide by simultaneously reversing and swapping blocks.
 *
 * For every retained pair we check the exact rank and both weight and row
 * membership of zero-syndrome supports. No purity assumption.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

typedef uint32_t u;
enum { M=15 };
static u mask, null_checks[2*M], syndrome[2*M], logical;
static int m, max_weight;

static u rol(u x){
    return ((x<<1)&mask)|(x>>(m-1));
}
static u reverse(u x){
    u y=x&1;
    for(int i=1;i<m;i++) y|=((x>>i)&1)<<(m-i);
    return y;
}
static int canonical(u x){
    u y=rol(x);
    while(x!=y){
        if(y<x) return 0;
        y=rol(y);
    }
    return 1;
}
static int rank_pair(u a,u b){
    int rank=0;
    for(int j=0;j<2*m;j++) null_checks[j]=syndrome[j]=0;
    u bz=reverse(b), az=reverse(a);
    for(int i=0;i<m;i++){
        u x=bz|(az<<m), h=a|(b<<m);
        for(u v=h;v;v&=v-1) syndrome[__builtin_ctz(v)]|=1u<<i;
        while(x){
            int k=__builtin_ctz(x);
            if(!null_checks[k]) {null_checks[k]=x; rank++; break;}
            x^=null_checks[k];
        }
        a=rol(a); b=rol(b); bz=rol(bz); az=rol(az);
    }
    return rank;
}
static int has_logical(int start,int left,u syn,u w){
    if(!left){
        if(syn) return 0;
        u v=w;
        while(v){
            int k=__builtin_ctz(v);
            if(!null_checks[k]) {logical=w; return 1;}
            v^=null_checks[k];
        }
        return 0;
    }
    for(int i=start;i<=2*m-left;i++)
        if(has_logical(i+1,left-1,syn^syndrome[i],w|(1u<<i))) return 1;
    return 0;
}
int main(int argc,char **argv){
    if(argc!=4) return 1;
    m=atoi(argv[1]);
    int k=atoi(argv[2]);
    max_weight=atoi(argv[3]);
    if(m<2 || m>M || k<=0 || k>=2*m || max_weight<1 || max_weight>2*m) return 1;
    mask=(1u<<m)-1;
    u count=0, unknown=0, last_a=0,last_b=0,last_w=0;
    int best=0;
    for(u a=1;a<=mask;a++) if(canonical(a))
        for(u b=1;b<=a;b++) if(canonical(b)){
            if(2*(m-rank_pair(a,b))!=k) continue;
            count++;
            int wt=1;
            while(wt<=max_weight && !has_logical(0,wt,0,0)) wt++;
            if(wt>max_weight) { unknown++; continue; }
            if(wt>best) {best=wt;last_a=a;last_b=b;last_w=logical;}
        }
    printf("%d %d %u %u %d %u %u %u\n",2*m,k,count,unknown,best,last_a,last_b,last_w);
}
