/* Walk the 27-dimensional binary puncture code for n=65 in Gray order.
 * Input and output 65-bit masks use an unsigned low word and a final bit.
 */
#include <stdint.h>
#include <inttypes.h>
#include <stdio.h>
#if defined(__AVX512VPOPCNTDQ__) && defined(__AVX512F__)
#include <immintrin.h>
#endif
static unsigned hit[66];
static void record(unsigned w,unsigned i,uint64_t x,unsigned y) {
    if (i && !hit[w]++) printf("%u %u %" PRIu64 " %u\n",w,i,x,y);
}
int main(void) {
    uint64_t lo[27], x=0;
    unsigned hi[27], y=0;
    for (int i=0; i<27; ++i) {
        if (scanf("%" SCNu64 " %u", &lo[i], &hi[i]) != 2 || hi[i]>1) return 1;
    }
#if defined(__AVX512VPOPCNTDQ__) && defined(__AVX512F__)
    /* The Gray map is linear. The eight masks starting at i=8t are
       the XORs of Gray(8t) with the eight fixed masks Gray(0)..Gray(7). */
    uint64_t xl[8]={0}, yl[8]={0}, wt[8];
    for(unsigned l=1;l<8;l++){
        unsigned j=__builtin_ctz(l);
        xl[l]=xl[l-1]^lo[j]; yl[l]=yl[l-1]^hi[j];
    }
    __m512i a=_mm512_loadu_si512(xl), b=_mm512_loadu_si512(yl);
    for(unsigned i=0; i<(1u<<27); i+=8){
        if(i){
            unsigned j=__builtin_ctz(i);
            x^=lo[j]^lo[2]; y^=hi[j]^hi[2];
        }
        __m512i v=_mm512_xor_si512(a,_mm512_set1_epi64(x));
        __m512i h=_mm512_xor_si512(b,_mm512_set1_epi64(y));
        _mm512_storeu_si512(wt,_mm512_add_epi64(_mm512_popcnt_epi64(v),h));
        for(unsigned l=0;l<8;l++) record(wt[l],i+l,x^xl[l],y^yl[l]);
    }
#else
    for(unsigned i=1; i<(1u<<27); ++i){
        unsigned j=__builtin_ctz(i);
        x^=lo[j]; y^=hi[j];
        record(__builtin_popcountll(x)+y,i,x,y);
    }
#endif
}
