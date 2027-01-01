/* Binary syndrome orbits. All randomness is in construction, never certification.
 * The module T is the direct sum of companion matrices of the given polynomials.
 * A site has two independent columns x,z. We seek zero sum of their bivectors.
 */
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
enum { R = 20, N = 110, F = 20 };
typedef uint32_t u;
static u seed = 17794792u;
static u draw(void){
    seed ^= seed << 13;
    seed ^= seed >> 17;
    seed ^= seed << 5;
    return seed;
}

static int r, n, norb, degree[F], nf;
static u poly[F], T[1<<R], synd[3*N], fixed[R], seen[1<<R];
static int period[N], fx;
static u advance(u x){
    u out=0;
    for(int i=0,t=0;i<nf;t+=degree[i++]){
        const u d=degree[i], high=1u<<d, a=((x>>t)&(high-1))<<1;
        out|=(a ^ ((a&high) ? poly[i] : 0))<<t;
    }
    return out;
}
static int init(void){
    r=n=fx=0;
    for (int i=0;i<nf;i++) {
        if(poly[i]<3 || !(poly[i]&1u)) return 0;
        degree[i]=31-__builtin_clz(poly[i]);
        r+=degree[i];
    }
    if (r>R) return 0;
    for(u i=0; i < (1u<<r); i++) {
        T[i]=advance(i);
        /* The first fixed vector at each new leading bit extends a basis. */
        if(T[i]==i && i && (!fx || __builtin_clz(i)<__builtin_clz(fixed[fx-1]))) fixed[fx++]=i;
    }
    for(int j=0;j<norb;j++) {
        n+=period[j];
        if(period[j]==1) { if(fx<2) return 0; continue; }
        for(int i=0;i<r;i++){
            u x=1u<<i, y=x;
            for(int p=0;p<period[j];p++) y=T[y];
            if(x!=y) return 0;
        }
    }
    return n>r && n<=N;
}
static int full_rank(void){
    u b[R]={0};
    int rank=0;
    for(int t=0;t<3*n;t++) {
        u s=synd[t];
        while(s){
            int i=__builtin_ctz(s);
            if(b[i]) s^=b[i];
            else { b[i]=s; rank++; break; }
        }
    }
    return rank==r;
}
static int sample(void){
    u gram[R]={0};
    int q=0;
    for(int j=0;j<norb;j++){
        int m=period[j];
        u x=draw()&((1u<<r)-1), z=draw()&((1u<<r)-1);
        if(m==1){
            x=z=0;
            for(int l=0;l<fx;l++){
                if(draw()&1) x^=fixed[l];
                if(draw()&1) z^=fixed[l];
            }
        }
        if(!x || !z || x==z) return 0;
        for(int t=0;t<m;t++){
            synd[q++]=x;
            synd[q++]=z;
            synd[q++]=x^z;
            for(u a=x;a;a&=a-1) gram[__builtin_ctz(a)]^=z;
            for(u a=z;a;a&=a-1) gram[__builtin_ctz(a)]^=x;
            x=T[x]; z=T[z];
        }
    }
    for(int i=0;i<r;i++) if(gram[i]) return 0;
    return 1;
}
static int pure4(u epoch, int d){
    for(int i=0;i<3*n;i++) {
        if(seen[synd[i]]==epoch) return 0;
        seen[synd[i]]=epoch;
    }
    for(int i=0;i<3*n;i++) {
        for(int j=0;j<3*(i/3);j++){
            u v=synd[i]^synd[j];
            if(seen[v]==epoch) return 0;
            if(d==5) seen[v]=epoch;
        }
    }
    return full_rank();
}
int main(int argc,char **argv){
    if(argc<6) return 1;
    int d=atoi(argv[1]); u trials=strtoul(argv[2],NULL,0);
    seed=strtoul(argv[3],NULL,0);
    if(d<4 || d>5 || trials>1000000000u || !seed) return 1;
    for(char *s=strtok(argv[4],",");s;s=strtok(NULL,",")){
        if(nf>=F) return 1;
        poly[nf++]=strtoul(s,NULL,0);
    }
    for(int j=5;j<argc;j++){
        if(norb>=N || atoi(argv[j])<1 || atoi(argv[j])>N) return 1;
        period[norb++]=atoi(argv[j]);
    }
    if(!init()) return 1;
    u count=0;
    for(u step=1;step<=trials;step++){
        if(!sample()) continue;
        count++;
        if(!pure4(step,d)) continue;
        printf("%d %d %u %u\n",n,n-r,step,count);
        for(int i=0;i<r;i++){
            for(int j=0;j<3*n;j+=3) putchar("IXZY"[((synd[j]>>i)&1)+2*((synd[j+1]>>i)&1)]);
            putchar('\n');
        }
        return 0;
    }
    printf("%d %d %u %u\n",n,n-r,trials,count);
    return 0;
}
