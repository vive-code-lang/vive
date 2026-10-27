/* Compare the regular Golomb mapping with the FFmpeg n8.1.1 integer rules. */
#undef NDEBUG
#include <assert.h>
#include <inttypes.h>
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include "jpegls_golomb_vive.h"

static unsigned params, mappings;

static unsigned native_k(unsigned count, unsigned sum, unsigned run)
{
    unsigned k=0;
    uint64_t target=(uint64_t)sum+(run ? count/2 : 0);
    while (((uint64_t)count<<k)<target) ++k;
    return k;
}

static void check_k(unsigned count, unsigned sum, unsigned run)
{
    uint64_t k=UINT64_MAX;
    assert(vive_jls_golomb_k(count,sum,run,&k));
    assert(k==native_k(count,sum,run));
    ++params;
}

static void mapping(int residual, unsigned range, int n, int b, int near, unsigned k)
{
    const int flip=!near && !k && 2*(int64_t)b<=-n;
    int e=residual;
    if (e<0) e+=range;
    int expected;
    if (e >= (int)((range+1)/2)) {
        e-=range;
        expected=-2*e-1-flip;
    } else expected=2*e+flip;
    uint64_t normalized=71, code=73, decoded=79;
    assert(vive_jls_regular_encode((uint64_t)(int64_t)residual,range,n,(uint64_t)(int64_t)b,
                                   near,k,&normalized,&code));
    assert((int64_t)normalized==e && code==(uint64_t)expected);
    assert(vive_jls_regular_decode(code,n,(uint64_t)(int64_t)b,near,k,&decoded));
    assert((int64_t)decoded==e);
    ++mappings;
}

int main(void)
{
    for (unsigned n=1;n<=257;n++)
        for (unsigned sum=0;sum<65537;sum+=61)
            for (unsigned run=0;run<=1;run++)
                check_k(n,sum,run);
    for (unsigned b=0;b<31;b++) {
        unsigned v=1u<<b;
        for (unsigned n=1;n<=257;n+=16)
            for (unsigned d=0;d<3;d++)
                check_k(n,v-1+d,0);
    }
    for (unsigned range=2;range<=256;range+=2)
        for (int b=-33;b<=2;b+=7)
            for (int e=1-(int)range;e<(int)range;e++)
                for (unsigned k=0;k<3;k++)
                    mapping(e,range,16,b,k==2,k);
    for (int e=-65535;e<=65535;e++) {
        mapping(e,65536,16,-8,0,0);
        mapping(e,65536,16,-7,0,0);
        mapping(e,65536,16,-33,1,1);
    }
    uint64_t k=71,e=73,code=79;
    assert(!vive_jls_golomb_k(0,1,0,&k) && k==71);
    assert(!vive_jls_golomb_k(2,INT_MAX,1,&k) && k==71);
    assert(!vive_jls_golomb_k(1,1,2,&k) && k==71);
    assert(!vive_jls_regular_encode(UINT64_MAX,0,1,0,0,0,&e,&code) && e==73 && code==79);
    assert(vive_jls_regular_decode(UINT64_MAX,16,0,0,0,&e) && (int64_t)e==0);
    assert(vive_jls_regular_decode(UINT64_MAX,16,(uint64_t)(int64_t)-8,0,0,&e) && (int64_t)e==-1);
    printf("%u parameter states, %u regular mappings\n",params,mappings);
}

