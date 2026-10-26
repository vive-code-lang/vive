/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

typedef bool Scale(const uint8_t *,size_t,const uint8_t *,size_t,uint8_t *,size_t,
                   uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,
                   uint64_t,uint64_t,uint64_t *,uint64_t *);
Scale vive_mp3_scalefactors;
bool vive_mp3_scalefactor_bits(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t *);
void ref_scalefactors(const uint8_t *, unsigned, const uint8_t *, uint8_t *, unsigned, unsigned,
                      unsigned, unsigned, unsigned, unsigned, unsigned, unsigned, unsigned *, unsigned *);

enum { BYTES=80, PAD=64 };
static uint8_t data[BYTES+PAD], previous[40], initial[42];
static unsigned mpeg1, lsf_cases, budget_refusals, extent_refusals, previous_refusals;
static const uint64_t sentinel = UINT64_C(0x8ac54923);

static void compare(unsigned pos,unsigned lsf,unsigned sf,unsigned block,unsigned mixed,unsigned scfsi,
                    unsigned intensity,unsigned initial_pre) {
    uint8_t expected[42], actual[42];
    memcpy(expected,initial,sizeof initial);
    unsigned end, pre;
    ref_scalefactors(data,BYTES,previous,expected+1,pos,lsf,sf,block,mixed,scfsi,intensity,initial_pre,&end,&pre);
    bool copy = !lsf && block != 2 && scfsi;
    uint64_t cursor=sentinel, flag=sentinel;
#define DECODE(src_size,prev_size,dst_size,start,budget) \
    vive_mp3_scalefactors(data,src_size,copy ? previous : NULL,prev_size,actual+1,dst_size, \
                          start,budget,lsf,sf,block,mixed,scfsi,intensity,initial_pre,&cursor,&flag)
    memcpy(actual,initial,sizeof initial);
    unsigned cost = end - pos;
    uint64_t required=sentinel;
    assert(vive_mp3_scalefactor_bits(lsf,sf,block,mixed,scfsi,intensity,&required) && required==cost);
    assert(DECODE(BYTES,copy ? 40 : 0,40,pos,cost));
    assert(cursor==end && flag==pre && !memcmp(actual,expected,sizeof actual));
    /* The Huffman remainder can continue in the next reservoir view. */
    memcpy(actual,initial,sizeof initial);
    assert(DECODE((end+7)/8,copy ? 40 : 0,40,pos,4095));
    assert(cursor==end && flag==pre && !memcmp(actual,expected,sizeof actual));
    if (lsf) ++lsf_cases; else ++mpeg1;
    memcpy(actual,initial,sizeof initial); cursor=flag=sentinel;
#define REFUSE(expr) do { assert(!(expr) && cursor==sentinel && flag==sentinel); \
                          assert(!memcmp(actual,initial,sizeof actual)); } while(0)
    if (cost) {
        REFUSE(DECODE(BYTES,copy ? 40 : 0,40,pos,cost-1));
        ++budget_refusals;
    }
    if (end) {
        REFUSE(DECODE((end-1)/8,copy ? 40 : 0,40,pos,4095));
        ++extent_refusals;
    }
    if (copy) {
        REFUSE(DECODE(BYTES,39,40,pos,cost));
        ++previous_refusals;
    }
#undef DECODE
#undef REFUSE
}

static unsigned invalid(void) {
    uint8_t actual[42];
    uint64_t cursor=sentinel, flag=sentinel;
    memcpy(actual,initial,sizeof initial);
    unsigned refusals=0;
#define DENY(src_size,prev,prev_size,dst_size,pos,part,lsf,sf,block,mixed,scfsi,intens,pre) do { \
    assert(!vive_mp3_scalefactors(data,src_size,prev,prev_size,actual+1,dst_size, \
                pos,part,lsf,sf,block,mixed,scfsi,intens,pre,&cursor,&flag)); \
    assert(cursor==sentinel && flag==sentinel && !memcmp(actual,initial,sizeof actual)); ++refusals; \
} while(0)
    DENY(BYTES,NULL,0,39,0,4095,0,1,0,0,0,0,0);
    DENY(BYTES,NULL,0,40,0,4096,0,1,0,0,0,0,0);
    DENY(BYTES,NULL,0,40,0,4095,2,1,0,0,0,0,0);
    DENY(BYTES,NULL,0,40,0,4095,0,16,0,0,0,0,0);
    DENY(BYTES,NULL,0,40,0,4095,1,512,0,0,0,0,0);
    DENY(BYTES,NULL,0,40,0,4095,0,1,4,0,0,0,0);
    DENY(BYTES,NULL,0,40,0,4095,0,1,2,2,0,0,0);
    DENY(BYTES,NULL,0,40,0,4095,0,1,0,0,16,0,0);
    DENY(BYTES,NULL,0,40,0,4095,1,1,0,0,0,2,0);
    DENY(BYTES,NULL,0,40,0,4095,0,1,0,0,0,0,2);
    DENY(BYTES,NULL,0,40,UINT64_MAX,4095,0,15,0,0,0,0,0);
    DENY(BYTES,actual+1,40,40,0,4095,0,1,0,0,15,0,0);
    assert(!vive_mp3_scalefactor_bits(1,512,0,0,0,0,&cursor) && cursor==sentinel);
    ++refusals;
    return refusals;
}

int main(void) {
    uint32_t random=9639;
    for (unsigned i=0; i<BYTES; ++i) {
        random = random * UINT32_C(1664525) + UINT32_C(1013904223);
        data[i]=(uint8_t)(random >> 24);
    }
    for (unsigned i=0;i<40;++i) previous[i]=(uint8_t)(1+i);
    memset(initial,0xd9,sizeof initial);
    for (unsigned offset=0;offset<8;++offset)
        for (unsigned block=0;block<4;++block)
            for (unsigned mix=0;mix<2;++mix) {
                for (unsigned sf=0;sf<16;++sf)
                    for (unsigned scfsi=0;scfsi<16;++scfsi)
                        for (unsigned pre=0;pre<2;++pre)
                            compare(16+offset,0,sf,block,mix,scfsi,0,pre);
                for (unsigned sf=0;sf<512;++sf)
                    for (unsigned intensity=0;intensity<2;++intensity)
                        compare(16+offset,1,sf,block,mix,0,intensity,0);
            }
    printf("{\"mpeg1\":%u,\"lsf\":%u,\"one_bit_short_part\":%u,\"one_byte_short_source\":%u,"
           "\"short_previous\":%u,\"metadata_or_alias_refusals\":%u}\n",
            mpeg1,lsf_cases,budget_refusals,extent_refusals,previous_refusals,invalid());
    return 0;
}
