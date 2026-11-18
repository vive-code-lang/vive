/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <inttypes.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "config.h"
#include "libavutil/cpu.h"
#include "libavcodec/mpegaudiodsp.h"
#include "../fenv/controls.h"
#include "probe_order.h"

bool vive_mp3_imdct_host(uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                         const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t,
                         uint64_t, uint64_t, uint64_t, uint64_t *);
void reference_granule(MPADSPContext *, float *, float *, float *, unsigned, unsigned);
typedef float Plane[576];

static uint32_t word(float x)
{
    uint32_t u;
    memcpy(&u, &x, 4);
    return u;
}

static uint32_t value(unsigned shape, unsigned i, uint32_t r)
{
    switch (shape) {
    case 0: return (r & 0x807fffff) | ((108 + r % 34) << 23);
    case 1: return r & 0x807fffff;
    case 2: return r & 0x80000000;
    case 3: return i % 37 == 0 ? 0x7fc12345 : (r & 0x807fffff) | 0x3f000000;
    case 4: return i % 29 == 0 ? 0x7f813579 : (r & 0x807fffff) | 0x3f000000;
    case 5: return (r & 0x807fffff) | 0x7e800000;
    case 6: return i % 29 == 0 ? 0xff800000 : (r & 0x807fffff) | 0x3f000000;
    case 8: return i % 18 == 0 ? 0x7fc12345 : i % 18 == 6 ? 0xffc13579 : 0x3f800000;
    case 9: return i % 18 == 0 ? 0xff811234 : i % 18 == 6 ? 0x7fc70123 : 0x3f800000;
    default: return 0;
    }
}

/* Distinct source payloads reveal the operand order in each butterfly.
 * Index 18 places the payload in the prior overlap instead of the spectrum. */
static int payload_pairs(MPADSPContext *dsp, int packed, int fused)
{
    uint8_t scratch[144];
    int rows = 0;
    mpa_test_controls(0, 0);
    for (int start = 0; start < 3; ++start) {
        if (start == 2 && !packed) continue;
        int block = start == 1 ? 2 : 0;
        for (int first = 0; first < 19; ++first) {
            for (int other = first; other < 19; ++other) {
                _Alignas(32) Plane src = {0}, input, saved = {0}, state, out, actual;
                for (int i = 0; i < 18; ++i) {
                    src[i] = (i + 1) * 0.0625f;
                    saved[4 * i] = 0.25f;
                }
                if (start == 2) src[71] = 1.0f;
                int ids[] = { first, other };
                for (int v = 0; v < 2; ++v) {
                    uint32_t id = ids[v];
                    uint32_t bits = 0x7fc01000u | id | ((id & 1) << 31);
                    if (id == 18)
                        for (int i = 0; i < 18; ++i) memcpy(saved+4*i,&bits,4);
                    else
                        memcpy(src+id,&bits,4);
                }
                memcpy(input,src,sizeof(Plane));
                memcpy(state,saved,sizeof(Plane));
                mpa_test_clear();
                reference_granule(dsp,src,saved,out,block,0);
                unsigned flags = mpa_test_status();
                mpa_test_clear();
                uint64_t active;
                bool ok = vive_mp3_imdct_host((uint8_t *)input,sizeof(Plane),(uint8_t *)state,
                         sizeof(Plane),(uint8_t *)actual,sizeof(Plane),(const uint8_t *)ff_mdct_win_float,
                         sizeof(ff_mdct_win_float),scratch,sizeof(scratch),block,0,HAVE_BIGENDIAN,
                         packed,probe_scalar_order(fused),&active);
                if (!ok || flags != mpa_test_status() || memcmp(src,input,sizeof(Plane)) ||
                    memcmp(saved,state,sizeof(Plane)) || memcmp(out,actual,sizeof(Plane))) {
                    fprintf(stderr,"NaN payloads differ: packed=%d shape=%d bins=%d,%d\n",
                            packed,start,first,other);
                    return 1;
                }
                ++rows;
            }
        }
    }
    printf("packed=%d NaN-pair granules=%d\n",packed,rows);
    return 0;
}

static int run(int cpu, int fused)
{
    av_force_cpu_flags(cpu);
    MPADSPContext dsp;
    ff_mpadsp_init(&dsp);
    int packed = probe_order(&dsp);
    const int bands[] = {2, 3, 4, 5, 13, 32};
    unsigned frames = 0, errors = 0;
    for (unsigned mode = 0; mode < 4; ++mode) {
        for (unsigned denorm = 0; denorm < 4; ++denorm) {
            for (unsigned shape = 0; shape < 10; ++shape) {
                _Alignas(32) Plane history = {0}, saved = {0};
                uint32_t seed = 0x71b43a2e;
                unsigned shape_errors = 0;
                for (int block = 0; block < 4; ++block) {
                    for (int mixed = 0; mixed < 2; ++mixed) {
                        for (unsigned n = 0; n < sizeof(bands)/sizeof(*bands); ++n) {
                            _Alignas(32) Plane input = {0}, hybrid, out, samples;
                            int band = bands[n];
                            for (int i = 0; i < band * 18; ++i) {
                                seed = seed * UINT32_C(1664525) + UINT32_C(1013904223);
                                uint32_t v = value(shape,i,seed);
                                memcpy(input+i,&v,4);
                            }
                            unsigned expected_active = 2;
                            for (int i = 36; i < 576; ++i)
                                if (word(input[i])) expected_active = i / 18 + 1;
                            memcpy(hybrid,input,sizeof(Plane));
                            mpa_test_controls(mode,denorm);
                            mpa_test_clear();
                            feraiseexcept(FE_DIVBYZERO);
                            reference_granule(&dsp,input,history,out,block,mixed);
                            unsigned status = mpa_test_status();
                            mpa_test_controls(mode,denorm);
                            mpa_test_clear();
                            feraiseexcept(FE_DIVBYZERO);
                            uint64_t active = UINT64_MAX;
                            uint8_t scratch[144];
                            if (!vive_mp3_imdct_host((uint8_t *)hybrid,sizeof(Plane),(uint8_t *)saved,sizeof(Plane),
                                    (uint8_t *)samples,sizeof(Plane),(const uint8_t *)ff_mdct_win_float,sizeof(ff_mdct_win_float),
                                    scratch,sizeof(scratch),block,mixed,HAVE_BIGENDIAN,packed,probe_scalar_order(fused),&active) || active != expected_active) {
                                fprintf(stderr,"ambient refused cpu=%d mode=%u denorm=%u\n",cpu,mode,denorm);
                                return 1;
                            }
                            unsigned actual = mpa_test_status();
                            float *ref[] = {input, history, out};
                            float *got[] = {hybrid, saved, samples};
                            const char *names[] = {"hybrid","history","samples"};
                            int diff = status != actual;
                            const char *plane = "flags";
                            int index = -1;
                            uint32_t x = 0, y = 0;
                            for (int i = 0; i < 3 && index < 0; ++i) {
                                if (!memcmp(ref[i], got[i], sizeof(Plane))) continue;
                                for (int j = 0; j < 576; ++j) {
                                    x = word(ref[i][j]); y = word(got[i][j]);
                                    if (x != y) { index = j; plane = names[i]; diff = 1; break; }
                                }
                            }
                            if (diff) {
                                if (!shape_errors)
                                    fprintf(stderr,"cpu=%d packed=%d mode=%u denorm=%u shape=%u block=%d mixed=%d bands=%d %s[%d] %08x %08x flags=%x %x\n",
                                         cpu,packed,mode,denorm,shape,block,mixed,band,plane,index,x,y,status,actual);
                                ++shape_errors;
                                memcpy(saved,history,sizeof(Plane));
                            }
                            ++frames;
                        }
                    }
                }
                errors += shape_errors;
            }
        }
    }
    mpa_test_controls(0,0);
    printf("cpu=%d packed=%d frames=%u differences=%u\n",cpu,packed,frames,errors);
    return errors != 0 || payload_pairs(&dsp,packed,fused);
}

int main(int argc, char **argv)
{
    if (argc < 2) return 2;
    int failed = run(0,atoi(argv[1]));
#if ARCH_X86
    av_force_cpu_flags(-1);
    int flags = av_get_cpu_flags();
    const int cpus[] = { AV_CPU_FLAG_SSE | AV_CPU_FLAG_SSE2,
                         AV_CPU_FLAG_SSE | AV_CPU_FLAG_SSE2 | AV_CPU_FLAG_SSE3,
                         AV_CPU_FLAG_SSE | AV_CPU_FLAG_SSE2 | AV_CPU_FLAG_SSE3 | AV_CPU_FLAG_SSSE3,
                         -1 };
    for (unsigned i = 0; i < sizeof(cpus)/sizeof(*cpus); ++i)
        if (cpus[i] < 0 || (cpus[i] & flags) == cpus[i])
            failed |= run(cpus[i],atoi(argv[1]));
#endif
    return failed;
}
