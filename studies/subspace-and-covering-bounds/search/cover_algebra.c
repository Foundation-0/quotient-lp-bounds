/* Explicit algebraic constructions and exhaustive expanded-code check.
   Run in the study root after building cover_2_14_2.json. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

enum { LIMIT=1<<20, MAXWORDS=65536 };
static int words[MAXWORDS], size;
static unsigned char chosen[LIMIT];
static uint64_t covered[LIMIT/64];
static void require(int ok,const char *reason) {
    if(!ok) {fprintf(stderr,"error: %s\n",reason); exit(1);}
}
static void add_word(int x) {
    require(x>=0&&x<LIMIT&&size<MAXWORDS,"code too large");
    if(!chosen[x]) {chosen[x]=1; words[size++]=x;}
}
static int ternary(int a,int b) {
    int out=0;
    for(int p=1;a||b;p*=3,a/=3,b/=3) out+=p*((a%3+b%3)%3);
    return out;
}
static void write_code(int q,int n,int r,int expected,const char *method) {
    int N=1, errors[8192], count=0;
    for(int j=0;j<n;j++) N*=q;
    require(N<=LIMIT&&size==expected,"wrong code size");
    memset(covered,0,sizeof covered);
    for(int v=0;v<N;v++) {
        int w=0;
        for(int t=v;t;t/=q) w+=t%q!=0;
        if(w<=r) {
            require(count<8192,"ball too large");
            errors[count++]=v;
        }
    }
    for(int i=0;i<size;i++) {
        require(words[i]<N,"invalid word");
        for(int j=0;j<count;j++) {
            int u=q==2?(words[i]^errors[j]):ternary(words[i],errors[j]);
            covered[u>>6]|=UINT64_C(1)<<(u&63);
        }
    }
    for(int u=0;u<N;u+=64) {
        uint64_t expected=N-u>=64?UINT64_MAX:(UINT64_C(1)<<(N-u))-1;
        require(covered[u>>6]==expected,"uncovered word");
    }
    char name[100];
    snprintf(name,sizeof name,"witnesses/cover_%d_%d_%d.json",q,n,r);
    FILE *fp=fopen(name,"w");
    require(fp!=NULL,"cannot create witness");
    fprintf(fp,"{\"q\":%d,\"n\":%d,\"R\":%d,\"size\":%d,\"method\":\"%s\",\"words\":[",q,n,r,size,method);
    int first=1;
    for(int u=0;u<N;u++) if(chosen[u]) {fprintf(fp,"%s%d",first?"":",",u);first=0;}
    fputs("]}\n",fp);
    require(!ferror(fp)&&!fclose(fp),"write error");
    fprintf(stderr,"%s  size=%d covered=%d\n",name,size,N);
    memset(chosen,0,sizeof chosen); size=0;
}

/* Östergård and Weakley, Section 4. */
static void orbit(int extra) {
    static const int pairs[4][2]={{2,8},{3,9},{4,5},{6,10}};
    add_word(0); add_word(19);
    for(int j=0;j<size;j++) {
        int x=words[j];
        add_word(((x<<1)&8191)|(x>>12));
        x^=261;
        for(int i=0;i<4;i++) {
            int a=pairs[i][0], b=pairs[i][1];
            if(((x>>a)^(x>>b))&1) x^=(1<<a)|(1<<b);
        }
        add_word(x);
    }
    require(size==704,"unexpected orbit");
    if(extra) for(int j=0;j<704;j++) add_word(words[j]|8192);
    write_code(2,13+extra,1,704<<extra,"Ostergard-Weakley orbits");
}
static int syndrome(int x,int n) {
    int s=0;
    for(int j=0;j<n;j++) if((x>>j)&1) s^=j+1;
    return s;
}
static void hamming(int extra) {
    for(int x=0;x<(32768<<extra);x++) if(!syndrome(x,15)) add_word(x);
    write_code(2,15+extra,1,2048<<extra,"Hamming-15 with free suffix");
}
static void linear19(void) {
    /* 19 columns found by local search minimizing absent syndromes. */
    const int col[]={3,18,53,80,122,43,111,13,99,64,70,95,52,114,25,82,10,46,14};
    for(int x=0;x<524288;x++) {
        int s=0;
        for(int i=0;i<19;i++) if((x>>i)&1) s^=col[i];
        if(!s) add_word(x);
    }
    write_code(2,19,2,4096,"binary linear parity check");
}

/* A cyclic Witt design together with two edge-colored cliques.
   An (x,s) pair represents every (x,y) with syndrome(y)=s. */
static void antipodes(int x,int s) {
    for(int y=0;y<128;y++) if(syndrome(y,7)==s) {
        add_word((x<<7)|y);
        add_word(((x^2047)<<7)|y);
    }
}
static void witt18(void) {
    const int orbits[6]={47,115,155,213,233,331};
    for(int i=0;i<6;i++) {
        int x=orbits[i];
        for(int j=0;j<11;j++) {
            antipodes(x,0);
            x=((x<<1)&2047)|(x>>10);
        }
    }
    const int edges[10][3]={{0,1,0},{0,2,0},{3,4,0},{0,3,1},{1,3,1},
                           {2,4,1},{0,4,2},{1,2,2},{2,3,2},{1,4,3}};
    for(int j=0;j<10;j++) antipodes((1<<edges[j][0])|(1<<edges[j][1]),edges[j][2]);
    for(int t=0;t<5;t++) {
        antipodes((1<<(t+5))|(1<<10),3+t);
        for(int j=1;j<=2;j++) antipodes((1<<(5+(t+j)%5))|(1<<(5+(t+5-j)%5)),3+t);
    }
    write_code(2,18,2,2912,"Witt design and Hamming cosets");
}

/* Amalgamate the first bit of B with the first bit of the Hamming code. */
static void amalgamate(void) {
    FILE *fp=fopen("witnesses/cover_2_14_2.json","r");
    require(fp!=NULL,"missing length-14 code");
    int t;
    do t=getc(fp); while(t!=EOF&&t!='[');
    require(t=='[',"missing array");
    for(int i=0;i<248;i++) {
        int b;
        require(fscanf(fp,"%d",&b)==1&&b>=0&&b<16384,"bad word in B");
        require(getc(fp)==(i<247?',':']'),"wrong B length");
        for(int x=b&1;x<128;x+=2) if(!syndrome(x,7)) add_word((b<<6)|(x>>1));
    }
    fclose(fp);
    write_code(2,20,3,1984,"Hamming-7 amalgamated direct sum");
}
static void ternary_product(void) {
    for(int x=0;x<6561;x++) {
        int y=x,good=1;
        for(int i=0;i<2;i++) {
            int a=y%3,b=y/3%3,c=y/9%3,d=y/27%3;
            if((a+c+d)%3||(b+c+2*d)%3) good=0;
            y/=81;
        }
        if(good) add_word(x);
    }
    write_code(3,8,2,81,"two ternary Hamming codes");
}
static void golay(void) {
    /* Coefficients of a degree-five factor of x^11 - 1 over F3. */
    const int g[6]={2,2,1,2,0,1};
    for(int m=0;m<729;m++) {
        int coeff[11]={0}, y=m;
        for(int j=0;j<6;j++,y/=3) for(int k=0;k<6;k++) coeff[j+k]+=y%3*g[k];
        int x=0;
        for(int j=10;j>=0;j--) x=3*x+coeff[j]%3;
        add_word(x);
    }
    write_code(3,11,2,729,"ternary Golay");
}
/* Closed-quadruple switches in the 16 by 16 Walsh matrix.
   Delete the constant column and add all complements. */
static void switched(int extra) {
    const int updates[][5]={{0,1,12,13,20485},{3,5,9,15,480},{4,6,8,10,24582}};
    int row[16]={0};
    for(int i=0;i<16;i++) for(int j=1;j<=15;j++) {
        int bit=0;
        for(int t=i&j;t;t>>=1) bit^=t&1;
        row[i]|=bit<<(j-1);
    }
    for(int i=0;i<3;i++) for(int j=0;j<4;j++) row[updates[i][j]]^=updates[i][4];
    for(int i=0;i<16;i++) for(int k=0;k<=extra;k++) {
        add_word(row[i]|(k<<15));
        add_word((row[i]^32767)|(k<<15));
    }
    write_code(2,15+extra,4,32<<extra,"switched Walsh rows and complements");
}
static void binary13(void) {
    const int col[]={2,26,10,62,51,53,14,31,16,11,24,41,42};
    for(int x=0;x<8192;x++) {
        int s=0;
        for(int i=0;i<13;i++) if((x>>i)&1) s^=col[i];
        if(!s) add_word(x);
    }
    write_code(2,13,2,128,"binary linear parity check");
    const int b[]={168,197,317,478,592,691,806,843,1050,1143,1281,1506,1644,1679,1940,2041};
    for(int j=0;j<16;j++) add_word(b[j]|((b[j]&1)*6144));
    write_code(2,13,4,16,"tripled coordinate in length-11 tabu code");
}

/* Di Pasquale and Ostergard's generators act on (coordinate,symbol).
   Search all unions of the resulting orbits that might improve the best. */
static int id[19683], cost[49], incumbent;
static uint64_t adjacent[49], answer;
static void branch(uint64_t needed,uint64_t allowed,uint64_t selected,int used) {
    if(used>=incumbent) return;
    if(!needed) {incumbent=used; answer=selected; return;}
    int min=50, volume=0;
    uint64_t options=0;
    for(int i=0;i<49;i++) if((needed>>i)&1) {
        uint64_t bits=allowed&adjacent[i];
        if(!bits) return;
        int count=0;
        for(uint64_t z=bits;z;z&=z-1) count++;
        if(count<min) min=count,options=bits;
        volume+=cost[i];
    }
    if(volume>19*(incumbent-used-1)) return;
    for(int i=48;i>=0;i--) if((options>>i)&1) {
        uint64_t bit=UINT64_C(1)<<i;
        allowed^=bit;
        branch(needed&~adjacent[i],allowed,selected|bit,used+cost[i]);
    }
}
static void football9(void) {
    const int generators[2][27]={
        {0,1,2,13,12,14,17,15,16,21,23,22,19,18,20,10,11,9,25,24,26,6,8,7,4,3,5},
        {11,10,9,21,22,23,18,20,19,26,24,25,6,7,8,4,3,5,14,13,12,15,17,16,2,1,0}};
    const int power[]={1,3,9,27,81,243,729,2187,6561};
    int queue[19683], n=0;
    for(int i=0;i<19683;i++) id[i]=-1;
    for(int x=0;x<19683;x++) if(id[x]<0) {
        int tail=1;
        queue[0]=x; id[x]=n;
        for(int head=0;head<tail;head++) for(int j=0;j<2;j++) {
            int z=0;
            for(int i=0;i<9;i++) {
                int v=generators[j][3*i+queue[head]/power[i]%3];
                z+=(v%3)*power[v/3];
            }
            if(id[z]<0) {id[z]=n; queue[tail++]=z;}
        }
        require(n<49,"invalid orbit");
        cost[n++]=tail;
    }
    require(n==49,"wrong number of orbits");
    for(int x=0;x<19683;x++) for(int i=0;i<9;i++) for(int t=0;t<3;t++) {
        int y=x+(t-x/power[i]%3)*power[i];
        adjacent[id[x]]|=UINT64_C(1)<<id[y];
    }
    uint64_t all=(UINT64_C(1)<<49)-1;
    incumbent=1270;
    branch(all,all,0,0);
    for(int x=0;x<19683;x++) if((answer>>id[x])&1) add_word(x);
    write_code(3,9,1,1269,"Di Pasquale-Ostergard orbit search");
}
int main(void) {
    football9(); binary13(); switched(0); switched(1);
    orbit(0); orbit(1);
    for(int i=0;i<=2;i++) hamming(i);
    witt18(); linear19(); amalgamate(); ternary_product(); golay();
    return 0;
}
