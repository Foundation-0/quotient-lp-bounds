/* Reproduce the seven additional H matrices in upper_algebra.py.
   Objective = number of missing syndromes. Every operation is integral. */
#include <stdint.h>
#include <stdlib.h>
#include <stdio.h>
#include <string.h>

static unsigned state;
static int pick(int n) {
    state ^= state << 13; state ^= state >> 17; state ^= state << 5;
    return (int)(((uint64_t)state*n)>>32);
}

static int r, n, q, R, N, H[32], covered[2187], neg[2187];
static uint16_t sum[2187][2187];

/* All cases have R>=2. The only R=4 case is binary. */
static int missing(void) {
    memset(covered,0,N*sizeof(int));
    int found=1;
    covered[0]=1;
    for(int i=0;i<n;i++) for(int a=0;a<q-1;a++) {
        int x=a ? neg[H[i]] : H[i];
        if(!covered[x]++) found++;
        for(int j=0;j<i;j++) for(int b=0;b<q-1;b++) {
            int y=sum[x][b ? neg[H[j]] : H[j]];
            if(!covered[y]++) found++;
            if(R>=3) for(int k=0;k<j;k++) for(int c=0;c<q-1;c++) {
                int u=sum[y][c ? neg[H[k]] : H[k]];
                if(!covered[u]++) found++;
                if(R>=4) for(int l=0;l<k;l++) {
                    int w=sum[u][H[l]];
                    if(!covered[w]++) found++;
                }
            }
        }
    }
    return N-found;
}

static void solve(void) {
    state=69;
    N=1;
    for(int i=0;i<r;i++) { H[i]=N; N*=q; }
    for(int x=0;x<N;x++) for(int y=0;y<N;y++) {
        sum[x][y]=0;
        if(q==2) sum[x][y]=x^y;
        else for(int u=1;u<N;u*=3) sum[x][y]+=((x/u)%3+(y/u)%3)%3*u;
        if(!sum[x][y]) neg[x]=y;
    }
    for(int t=0;t<100;t++) {
        for(int i=r;i<n;i++) H[i]=1+pick(N-1);
        int cost=missing();
        for(int it=0;it<25000;it++) {
            int i=r+pick(n-r);
            int old=H[i];
            H[i]=1+pick(N-1);
            int w=missing();
            if(!w) {
                printf("%d %d %d %d",q,n,R,r);
                for(int j=r;j<n;j++) printf(" %d",H[j]);
                puts("");
                return;
            }
            if(w<=cost || (w<=cost+N/200+1 && pick(50)<1) || pick(500)==0) cost=w;
            else H[i]=old;
        }
    }
    exit(1);
}

int main(void) {
    const int cases[][4]={
        {2,14,3,8}, {2,18,3,9}, {2,16,4,10}, {2,26,2,8},
        {3,8,3,5}, {3,11,3,6}, {3,14,3,7}
    };
    for(size_t i=0;i<sizeof cases/sizeof cases[0];i++) {
        q=cases[i][0]; n=cases[i][1]; R=cases[i][2]; r=cases[i][3];
        solve();
    }
    return 0;
}
