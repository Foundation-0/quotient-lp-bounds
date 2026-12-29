/* Systematic three-block GF(4) QC / QT search. GF(4) elements
 * (x,z) = x + w z use low and high m-bit lanes, respectively.
 * Multiplication by w acts as (z,x+z).
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

typedef uint32_t u;
enum { MAX_M=11 };
static int m;
static u mask, state=47931;
static u seen[1<<(2*MAX_M)];
static u point[MAX_M*9];

static u draw(void) {
    state ^= state << 13;
    state ^= state >> 17;
    state ^= state << 5;
    return state & ((1u<<(2*m))-1);
}
static u omega(u a) {
    return a>>m | (((a^(a>>m)) & mask)<<m);
}
static u shift(u a, int twist) {
    u wrap=(a>>(m-1)) & (1u|(1u<<m));
    if(twist) wrap=omega(wrap);
    return wrap | ((a&(mask>>1 | ((mask>>1)<<m)))<<1);
}
/* Hermitian dot with conjugation in the second argument. */
static u dot(u a,u b) {
    u x=a&mask, z=a>>m, y=b&mask, t=b>>m;
    return __builtin_parity((x&(y^t))^(z&t)) | (__builtin_parity((x&t)^(z&y))<<1);
}
static int test(u a,u b,int twist,int target,u epoch) {
    if((dot(a,a)^dot(b,b))!=1) return 0;
    u aa=a, bb=b;
    for(int j=1;j<m;j++){
        aa=shift(aa,twist);
        bb=shift(bb,twist);
        if(dot(a,aa)!=dot(b,bb)) return 0;
    }
    for(int j=0;j<m;j++){
        point[3*j]=1u<<j;
        point[3*(m+j)]=0;
        point[3*(2*m+j)]=0;
    }
    aa=a;bb=b;
    for(int i=0;i<m;i++){
        for(int j=0;j<m;j++){
            u lane=1u|(1u<<m);
            point[3*(m+j)]|=((aa>>j)&lane)<<i;
            point[3*(2*m+j)]|=((bb>>j)&lane)<<i;
        }
        aa=shift(aa,twist);
        bb=shift(bb,twist);
    }
    seen[0]=epoch;
    for(int i=0;i<9*m;i++){
        if(i%3) point[i]=omega(point[i-1]);
        u x=point[i];
        if(seen[x]==epoch) return 1;
        seen[x]=epoch;
    }
    for(int i=0;i<9*m;i++){
        for(int j=0;j<i-i%3;j++){
            u h=point[i]^point[j];
            if(seen[h]==epoch) return 1;
            seen[h]=epoch;
        }
    }
    if(target==5) return 2;
    /* Projective normalization and block rotation suffice for d=6.
     * A nonzero dependency of weight 5 yields a triple matching a pair,
     * even if the normalized first site lies in the middle of its support.
     */
    if(target==6){
        for(int i=0;i<9*m;i+=3*m)
            for(int j=0;j<9*m;j++){
                if(i/3==j/3) continue;
                for(int k=0;k<j-j%3;k++){
                    if(i/3==k/3) continue;
                    if(seen[point[i]^point[j]^point[k]]==epoch) return 1;
                }
            }
    } else {
        for(int i=0;i<9*m;i++)
            for(int j=0;j<i-i%3;j++)
                for(int k=0;k<j-j%3;k++){
                    u x=point[i]^point[j]^point[k];
                    if(seen[x]==epoch) return 1;
                    seen[x]=epoch;
                }
    }
    return 2;
}
int main(int argc,char **argv){
    if(argc!=5) return 1;
    m=atoi(argv[1]);
    int twist=atoi(argv[2]), target=atoi(argv[3]);
    u trials=strtoul(argv[4],NULL,0);
    if(m<3 || m>MAX_M || twist<0 || twist>1 || target<5 || target>7 || trials>1000000000u) return 1;
    mask=(1u<<m)-1;
    u orthogonal=0;
    for(u i=1;i<=trials;i++){
        u a=draw();
        u b=draw();
        int t=test(a,b,twist,target,i);
        orthogonal+=(t!=0);
        if(t!=2) continue;
        printf("%d %d %d %d %u %u %u %u\n",3*m,m,target,twist,i,orthogonal,a,b);
        for(int z=0;z<2;z++){
            for(int j=0;j<m;j++){
                for(int l=0;l<9*m;l+=3){
                    u v=point[l+z];
                    putchar("IXZY"[((v>>j)&1)+2*((v>>(j+m))&1)]);
                }
                putchar('\n');
            }
        }
        return 0;
    }
    printf("%d %d %d %d %u %u - -\n",3*m,m,target,twist,trials,orthogonal);
}
