/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

enum { WORDS = 576, BYTES = 4 * WORDS, SCRATCH = 792 };
bool vive_mp3_reorder(uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_mp3_antialias_fixed(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *);
void ref_reorder_fixed(void *, unsigned, unsigned, unsigned);
void ref_reorder_float(void *, unsigned, unsigned, unsigned);
void ref_antialias(void *, unsigned, unsigned);

static void signal_words(uint32_t *p, unsigned seed, unsigned profile) {
    const uint32_t rails[] = {0, 1, UINT32_MAX, 0x80000000, 0x7fffffff,
                              0x7f800000, 0xff800000, 0x7fc00001, 0x7fa00023, 0x80000001};
    for (unsigned i = 0; i < WORDS; ++i) {
        seed = seed * UINT32_C(1664525) + UINT32_C(1013904223);
        p[i] = profile == 0 ? seed : profile == 1 ? rails[i % 10] :
               (i % 18 < 9 ? 0x80000000 + i % 3 : 0x7fffffff - i % 3);
    }
}

static void pack(uint8_t *dst, const uint32_t *p, unsigned big) {
    for (unsigned i = 0; i < WORDS; ++i)
        for (unsigned j = 0; j < 4; ++j)
            dst[4*i+j] = (uint8_t)(p[i] >> (8*(big ? 3-j : j)));
}

static void compare(unsigned rate, unsigned block, unsigned mixed, unsigned profile) {
    uint32_t source[WORDS], oracle[WORDS];
    uint8_t actual[BYTES+3], scratch[SCRATCH+3], expected[BYTES];
    uint64_t count = UINT64_MAX;
    signal_words(source, 1+rate*23+block*2+mixed, profile);
    memset(actual, 0xc3, sizeof actual);
    memcpy(actual+1, source, BYTES);
    memset(scratch, 0x5a, sizeof scratch);
    assert(vive_mp3_reorder(actual+1,BYTES+1,scratch+1,SCRATCH+1,rate,block,mixed,&count));
    assert(count == (block == 2 ? (mixed ? 10 : 13) : 0));
    memcpy(oracle, source, BYTES);
    ref_reorder_fixed(oracle,rate,block,mixed);
    assert(!memcmp(actual+1,oracle,BYTES));
    memcpy(oracle, source, BYTES);
    ref_reorder_float(oracle,rate,block,mixed);
    assert(!memcmp(actual+1,oracle,BYTES));
    assert(actual[0]==0xc3 && actual[BYTES+1]==0xc3 && actual[BYTES+2]==0xc3);
    assert(scratch[0]==0x5a && scratch[SCRATCH+1]==0x5a && scratch[SCRATCH+2]==0x5a);
    if (block == 2 && mixed)
        assert(!memcmp(actual+1,source,(rate==8 ? 72 : 36)*4));

    memcpy(oracle, source, BYTES);
    ref_antialias(oracle,block,mixed);
    for (unsigned big=0; big<2; ++big) {
        pack(actual+1,source,big);
        pack(expected,oracle,big);
        assert(vive_mp3_antialias_fixed(actual+1,BYTES+1,block,mixed,big,&count));
        assert(count == (block==2 ? mixed : 31));
        assert(!memcmp(actual+1,expected,BYTES));
        assert(actual[0]==0xc3 && actual[BYTES+1]==0xc3 && actual[BYTES+2]==0xc3);
    }
}

static unsigned refusals(void) {
    uint8_t hybrid[BYTES], scratch[SCRATCH], initial[BYTES], blank[SCRATCH];
    const uint64_t sentinel = UINT64_C(0xac20a52c);
    uint64_t count = sentinel;
    memset(hybrid,0xad,sizeof hybrid); memcpy(initial,hybrid,sizeof hybrid);
    memset(scratch,0x7b,sizeof scratch); memcpy(blank,scratch,sizeof scratch);
    unsigned refused = 0;
#define REFUSE(call) do { \
        assert(!(call) && count == sentinel); \
        assert(!memcmp(hybrid,initial,BYTES) && !memcmp(scratch,blank,SCRATCH)); \
        ++refused; \
    } while (0)
    REFUSE(vive_mp3_reorder(hybrid,BYTES-1,scratch,SCRATCH,0,2,0,&count));
    REFUSE(vive_mp3_reorder(hybrid,BYTES,scratch,SCRATCH-1,8,2,1,&count));
    REFUSE(vive_mp3_reorder(hybrid,BYTES,scratch,SCRATCH,9,2,0,&count));
    REFUSE(vive_mp3_reorder(hybrid,BYTES,scratch,SCRATCH,0,4,0,&count));
    REFUSE(vive_mp3_reorder(hybrid,BYTES,scratch,SCRATCH,0,2,2,&count));
    REFUSE(vive_mp3_reorder(hybrid,BYTES,hybrid+4,SCRATCH,0,2,0,&count));
    REFUSE(vive_mp3_antialias_fixed(hybrid,BYTES-1,0,0,0,&count));
    REFUSE(vive_mp3_antialias_fixed(hybrid,BYTES,4,0,0,&count));
    REFUSE(vive_mp3_antialias_fixed(hybrid,BYTES,2,2,0,&count));
    REFUSE(vive_mp3_antialias_fixed(hybrid,BYTES,0,0,2,&count));
    return refused;
}

int main(void) {
    unsigned cases = 0;
    for (unsigned rate=0; rate<9; ++rate)
        for (unsigned block=0; block<4; ++block)
            for (unsigned mixed=0; mixed<2; ++mixed)
                for (unsigned profile=0; profile<3; ++profile) {
                    compare(rate,block,mixed,profile);
                    ++cases;
                }
    printf("{\"reorder_fixed\":%u,\"reorder_float\":%u,\"antialias_le\":%u,"
           "\"antialias_be\":%u,\"atomic_refusals\":%u}\n",cases,cases,cases,cases,refusals());
    return 0;
}
