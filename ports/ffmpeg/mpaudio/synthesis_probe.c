/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* Independent oracle: the pinned libavcodec's actual portable DCT and
   synthesis filter. The public fixed-decoder probe below calls checked
   synthesis at the registered decoder's normal subband-to-PCM boundary. */
#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/dct32.h"
#include "libavcodec/mpegaudiodsp.h"
#include "libavutil/avconfig.h"
#include "libavutil/intreadwrite.h"

#include "synthesis.h"

#ifdef SYNTH_CODEC
static unsigned calls;
void checked_synth_fixed(MPADSPContext *s, int32_t *history, int *offset, int32_t *window,
                         int *dither, int16_t *pcm, ptrdiff_t stride, int32_t *subband)
{
    (void)s;
    assert(window == ff_mpa_synth_window_fixed);
    uint8_t tmp[128];
    uint64_t next, residual;
    assert(vive_mp3_synth_fixed((const uint8_t *)subband, 128, (uint8_t *)history, 4096,
                                tmp, sizeof(tmp), (uint8_t *)pcm, 62*stride+2, *offset, (uint32_t)*dither,
                                stride, AV_HAVE_BIGENDIAN, &next, &residual));
    *offset = (int)next;
    *dither = (int)residual;
    ++calls;
}
void check_source_begin(void) { calls = 0; }
void check_source_end(void) { fprintf(stderr,"CALLS %u\n", calls); }
#else
static uint32_t rng = 0x87123b46;
static uint32_t random_word(void) {
    rng ^= rng << 13;
    rng ^= rng >> 17;
    rng ^= rng << 5;
    return rng;
}

static int32_t sample_word(unsigned profile, unsigned block, unsigned index) {
    switch (profile) {
    case 0: return 0;
    case 1: return index == block%32 ? (block&1 ? 1 : -1) * (1<<23) : 0;
    case 2: return (index+block)&1 ? INT32_MAX : INT32_MIN;
    case 3: return (int32_t)(random_word() & 0xffffff) - (1 << 23);
    default: return (int32_t)random_word();
    }
}

static void put32(uint8_t *p, int32_t x, int big) {
    if (big) AV_WB32(p,(uint32_t)x);
    else AV_WL32(p,(uint32_t)x);
}
static void pack(uint8_t *dst, const int32_t *values, int size, int big) {
    for (int i=0;i<size;++i) put32(dst+4*i,values[i],big);
}
static void match(const uint8_t *p, const int32_t *values, int size, int big, const char *label) {
    for (int i=0;i<size;++i) {
        uint32_t value = big ? AV_RB32(p+4*i) : AV_RL32(p+4*i);
        if (value != (uint32_t)values[i]) {
            fprintf(stderr,"%s index=%d expected=0x%08x actual=0x%08x\n",label,i,(uint32_t)values[i],value);
            abort();
        }
    }
}

static unsigned dct_cases(void) {
    unsigned count=0;
    for (unsigned profile=0;profile<5;++profile) for (unsigned block=0;block<96;++block) {
        int32_t band[32], expected[32];
        for (unsigned i=0;i<32;++i) band[i]=sample_word(profile,block,i);
        ff_dct32_fixed(expected,band);
        for (int big=0;big<=1;++big) {
            uint8_t input[130], tmp[130], got[130];
            memset(input,0xa5,sizeof(input)); memset(tmp,0xa5,sizeof(tmp)); memset(got,0xa5,sizeof(got));
            pack(input+1,band,32,big);
            uint64_t written=0;
            assert(vive_mp3_dct32_fixed(input+1,128,got+1,128,tmp+1,128,big,&written) && written==32);
            match(got+1,expected,32,big,"DCT32");
            match(input+1,band,32,big,"input");
            assert(input[0]==0xa5 && input[129]==0xa5 && tmp[0]==0xa5 && tmp[129]==0xa5 &&
                   got[0]==0xa5 && got[129]==0xa5);
            ++count;
        }
    }
    return count;
}

static unsigned slots(unsigned *clipped) {
    MPADSPContext dsp = {.dct32_fixed=ff_dct32_fixed,.apply_window_fixed=ff_mpadsp_apply_window_fixed};
    unsigned count=0;
    ff_mpa_synth_init_fixed();
    for (int big=0;big<2;++big) for (int stride=1;stride<=2;++stride)
    for (unsigned profile=0;profile<5;++profile) for (int initial=0;initial<512;initial+=32) {
        int32_t state[1024];
        for (unsigned i=0;i<1024;++i) state[i]=profile>=3 ? sample_word(profile,i,i) : 0;
        int ref_offset=initial, ref_dither=profile==4 ? (int32_t)random_word() : 0;
        uint64_t offset=ref_offset, dither=(uint32_t)ref_dither;
        uint8_t history[4098]; memset(history,0xa5,sizeof(history)); pack(history+1,state,1024,big);
        for (unsigned block=0;block<35;++block) {
            int32_t band[32]; int16_t expected[64];
            uint8_t packed[130], got[130], tmp[130];
            for (unsigned i=0;i<32;++i) band[i]=sample_word(profile,block,i);
            memset(expected,0xa5,sizeof(expected)); memset(got,0xa5,sizeof(got));
            memset(packed,0xa5,sizeof(packed)); memset(tmp,0xa5,sizeof(tmp));
            pack(packed+1,band,32,big);
            ff_mpa_synth_filter_fixed(&dsp,state,&ref_offset,ff_mpa_synth_window_fixed,&ref_dither,expected,stride,band);
            uint64_t next,residual;
            assert(vive_mp3_synth_fixed(packed+1,128,history+1,4096,tmp+1,128,got+1,62*stride+2,
                                        offset,dither,stride,big,&next,&residual));
            match(history+1,state,1024,big,"synthesis history");
            match(packed+1,band,32,big,"subband");
            for (unsigned i=0;i<64;++i) {
                uint16_t value = big ? AV_RB16(got+1+2*i) : AV_RL16(got+1+2*i);
                if (value != (uint16_t)expected[i]) {
                    fprintf(stderr,"PCM profile=%u slot=%u word=%u expected=%d actual=%d\n",profile,block,i,
                            expected[i],(int16_t)value); abort();
                }
                *clipped += expected[i]==INT16_MIN || expected[i]==INT16_MAX;
            }
            assert(next==(uint32_t)ref_offset && residual==(uint32_t)ref_dither);
            assert(history[0]==0xa5 && history[4097]==0xa5 && packed[0]==0xa5 && packed[129]==0xa5 &&
                   got[0]==0xa5 && got[129]==0xa5 && tmp[0]==0xa5 && tmp[129]==0xa5);
            offset=next; dither=residual; ++count;
        }
    }
    return count;
}

static unsigned refusals(void) {
    uint8_t band[128],history[4096],tmp[128],pcm[126];
    memset(band,0xa5,sizeof(band)); memset(history,0xa5,sizeof(history));
    memset(tmp,0xa5,sizeof(tmp)); memset(pcm,0xa5,sizeof(pcm));
    const unsigned invalid[][8] = {
        {127,4096,128,126,0,0,2,0},{128,4095,128,126,0,0,2,0},
        {128,4096,127,126,0,0,2,0},{128,4096,128,125,0,0,2,0},
        {128,4096,128,126,1,0,2,0},{128,4096,128,126,512,0,2,0},
        {128,4096,128,126,0,0,0,0},{128,4096,128,126,0,0,3,0},
        {128,4096,128,126,0,0,2,2}
    };
    for (unsigned i=0;i<sizeof(invalid)/sizeof(*invalid);++i) {
        const unsigned *a=invalid[i]; uint64_t next=66,dither=99;
        assert(!vive_mp3_synth_fixed(band,a[0],history,a[1],tmp,a[2],pcm,a[3],a[4],a[5],a[6],a[7],&next,&dither));
        assert(next==66 && dither==99);
    }
    uint64_t next=66,dither=99;
    assert(!vive_mp3_synth_fixed(band,128,history,4096,tmp,128,pcm,126,0,UINT64_C(1)<<32,2,0,&next,&dither));
    assert(next==66 && dither==99);
    for (unsigned i=0;i<sizeof(history);++i) assert(history[i]==0xa5);
    for (unsigned i=0;i<sizeof(tmp);++i) assert(band[i]==0xa5 && tmp[i]==0xa5);
    for (unsigned i=0;i<sizeof(pcm);++i) assert(pcm[i]==0xa5);
    return sizeof(invalid)/sizeof(*invalid)+1;
}

int main(void) {
    unsigned clipped=0, dct=dct_cases(), slot=slots(&clipped);
    printf("{\"dct_cases\":%u,\"stateful_slots\":%u,\"saturated_pcm_words\":%u,\"refusals\":%u}\n",
           dct,slot,clipped,refusals());
    return 0;
}
#endif
