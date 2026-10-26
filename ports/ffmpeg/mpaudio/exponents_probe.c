/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

enum { WORDS=576, BYTES=2*WORDS };
bool vive_mp3_exponents(const uint8_t *,size_t,uint8_t *,size_t,uint64_t,uint64_t,uint64_t,
                        uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t *);
void ref_exponents(const uint8_t *,int16_t *,unsigned,unsigned,unsigned,int,unsigned,unsigned,unsigned,unsigned,unsigned);

static uint8_t factors[40], out[BYTES+3];
static unsigned comparisons;

static void compare(unsigned rate,unsigned block,unsigned mixed,int gain,unsigned scale,unsigned pre,
                    unsigned g0,unsigned g1,unsigned g2) {
    int16_t expected[WORDS+2];
    for (unsigned profile=0;profile<3;++profile) {
        for (unsigned i=0;i<40;++i)
            factors[i]=(uint8_t)(profile==0 ? 0 : profile==1 ? (3*i+1)%16 : 255-5*i);
        for (unsigned i=0;i<WORDS+2;++i) expected[i]=INT16_MIN;
        ref_exponents(factors,expected+1,rate,block,mixed,gain,scale,pre,g0,g1,g2);
        assert(expected[0]==INT16_MIN && expected[WORDS+1]==INT16_MIN);
        for (unsigned big=0;big<2;++big) {
            memset(out,0xa5,sizeof out);
            uint64_t written=UINT64_MAX;
            assert(vive_mp3_exponents(factors,40,out+1,BYTES+1,rate,block,mixed,(uint64_t)gain,scale,pre,
                                      g0,g1,g2,big,&written));
            assert(written==BYTES && out[0]==0xa5 && out[BYTES+1]==0xa5 && out[BYTES+2]==0xa5);
            for (unsigned i=0;i<WORDS;++i) {
                uint16_t exp=(uint16_t)expected[i+1];
                assert(exp!=(uint16_t)INT16_MIN && out[1+2*i+big]==(uint8_t)exp &&
                       out[1+2*i+1-big]==(uint8_t)(exp>>8));
            }
            ++comparisons;
        }
    }
}

static unsigned refusals(void) {
    memset(out,0xa5,sizeof out);
    uint8_t initial[sizeof out]; memcpy(initial,out,sizeof out);
    uint64_t written=UINT64_C(0xc7305201);
    unsigned count=0;
#define REFUSE(src,size,cap,rate,block,mixed,gain,scale,pre,g0,g1,g2,big) do { \
    assert(!vive_mp3_exponents(src,size,out+1,cap,rate,block,mixed,gain,scale,pre,g0,g1,g2,big,&written)); \
    assert(written==UINT64_C(0xc7305201) && !memcmp(initial,out,sizeof out)); ++count; \
} while(0)
    REFUSE(factors,39,BYTES,8,2,1,12,1,1,2,5,7,0);
    REFUSE(factors,40,BYTES-1,8,2,1,12,1,1,2,5,7,0);
    REFUSE(factors,40,BYTES,9,2,1,12,1,1,2,5,7,0);
    REFUSE(factors,40,BYTES,0,4,1,12,1,1,2,5,7,0);
    REFUSE(factors,40,BYTES,0,2,2,12,1,1,2,5,7,0);
    REFUSE(factors,40,BYTES,0,2,1,(uint64_t)-3,1,1,2,5,7,0);
    REFUSE(factors,40,BYTES,0,2,1,256,1,1,2,5,7,0);
    REFUSE(factors,40,BYTES,0,2,1,0,2,1,2,5,7,0);
    REFUSE(factors,40,BYTES,0,2,1,0,1,2,2,5,7,0);
    REFUSE(factors,40,BYTES,0,2,1,0,1,1,8,5,7,0);
    REFUSE(factors,40,BYTES,0,2,1,0,1,1,2,8,7,0);
    REFUSE(factors,40,BYTES,0,2,1,0,1,1,2,5,8,0);
    REFUSE(factors,40,BYTES,0,2,1,0,1,1,2,5,7,2);
    REFUSE(out+2,40,BYTES,0,2,1,0,1,1,2,5,7,0);
    return count;
}

int main(void) {
    int gains[]={-2,-1,0,210,253,255};
    unsigned sub[][3]={{0,0,0},{1,4,7},{7,0,3}};
    for (unsigned r=0;r<9;++r)
        for (unsigned b=0;b<4;++b)
            for (unsigned m=0;m<2;++m)
                for (unsigned s=0;s<2;++s)
                    for (unsigned p=0;p<2;++p)
                        for(unsigned g=0;g<sizeof gains/sizeof *gains;++g)
                            for(unsigned i=0;i<3;++i)
                                compare(r,b,m,gains[g],s,p,sub[i][0],sub[i][1],sub[i][2]);
    printf("{\"complete_granules\":%u,\"words_per_granule\":576,\"atomic_refusals\":%u}\n",
           comparisons,refusals());
    return 0;
}
