/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "controls.h"
#include "libavutil/cpu.h"
#include "dct32_adapter.h"
#include <mp3_window_order.h>
#include "vive_mpa_scalar_order.h"

bool vive_mp3_dct32_host(const uint8_t *,size_t,uint8_t *,size_t,uint8_t *,size_t,uint64_t,uint64_t *);
bool vive_mp3_float_window_host(const uint8_t *,size_t,const uint8_t *,size_t,const uint8_t *,size_t,
                                uint8_t *,size_t,uint64_t,uint64_t,uint64_t *);

static uint32_t word(float x) { uint32_t u; memcpy(&u,&x,sizeof(u)); return u; }

static void fill(float *samples, unsigned n, uint32_t *seed, int shape)
{
    for (unsigned i=0;i<n;i++) {
        *seed = *seed * 1664525u + 1013904223u;
        uint32_t x = *seed;
        switch (shape%12) {
        case 0: x &= 0x80000000u; break;
        case 1: x &= 0x807fffffu; break;
        case 2: x = (x & 0x807fffffu) | ((1+(x%3))<<23); break;
        case 3: x = (x & 0x807fffffu) | ((250+(x%5))<<23); break;
        case 4: x = (i%47==0) ? 0x7f800000u : 0; break;
        case 5: x = (i%47==0) ? 0xff80137au : 0; break;
        case 6: x = (i%47==0) ? 0x7fc0137au : 0; break;
        case 9: x = (x & 0x807fffffu) | 0x7f800001u; break;
        case 10: x = i%7 == 0 ? (x & 0x807fffffu) | 0x7f800001u : 0xff800000u; break;
        case 11: x = i%5 ? x & 0x807fffffu : (x & 0x80000000u) | 0x7f800000u; break;
        default:x = (x&0x807fffffu) | ((62+(x%123))<<23);
        }
        memcpy(samples+i,&x,sizeof(x));
    }
}


static int compare_raw_padding;
static unsigned raw_padding_status;

static unsigned diff(const char *stage, unsigned errors, int profile, int rounding, int denormals,
                     int shape, const float *stock, unsigned stride, const float *checked,
                     unsigned ref_status, unsigned got_status)
{
    unsigned i=0;
    while (i<32 && word(stock[i*stride])==word(checked[i])) i++;
    if (i == 32) {
        if (ref_status == got_status) return errors;
        /* The raw contiguous SSE callback reads sumc[16] in a discarded
           lane. The Python driver repeats these calls with that word zeroed. */
        if (compare_raw_padding && stage[0] == 'W' && (profile & 7) == 1) {
            raw_padding_status++;
            return errors;
        }
    }
    if (errors<12) {
        printf("%s profile=%d rounding=%d denorm=%d shape=%d idx=%u stock=%08x checked=%08x flags=%x/%x\n",
               stage,profile,rounding,denormals,shape,i,i<32?word(stock[i*stride]):0,
               i<32?word(checked[i]):0,ref_status,got_status);
    }
    return errors+1;
}

int main(int argc, char **argv)
{
    compare_raw_padding = argc == 2 && !strcmp(argv[1], "--raw-sse-padding");
    int cpu=av_get_cpu_flags();
    int flags[]={0,
#if defined(__x86_64__)
      cpu & (AV_CPU_FLAG_MMX|AV_CPU_FLAG_MMXEXT|AV_CPU_FLAG_SSE|AV_CPU_FLAG_SSE2),
#endif
      cpu};
    unsigned dct_errors=0, window_errors=0, transforms=0, windows=0;
    ff_mpa_synth_init_float();
    for (unsigned implementation=0;implementation<sizeof(flags)/sizeof(flags[0]);implementation++) {
        MPADSPContext dsp;
        av_force_cpu_flags(flags[implementation]); ff_mpadsp_init(&dsp);
        int dct=mp3_dct32_profile(&dsp), scalar=dsp.apply_window_float==ff_mpadsp_apply_window_float;
        if (dct == 0) dct = VIVE_MPA_SCALAR_DCT_PROFILE;
        if (dct<0) return 2;
#if defined(__aarch64__)
        const int environments = 16; /* FZ, FIZ, DN and alternate handling */
#else
        const int environments = 4;  /* FTZ and DAZ */
#endif
        for (int mode=0;mode<4;mode++) for (int denorm=0;denorm<environments;denorm++) {
            mpa_test_controls(mode,denorm);
            uint32_t seed=0x593b21ac;
            for (int row=0;row<96;row++) {
                _Alignas(32) float input[32],actual[32],scratch[32],expect[64],history[1024],original[1024];
                uint64_t n=0;
                fill(input,32,&seed,row);
                mpa_test_clear(); dsp.dct32_float(expect,input); unsigned ref=mpa_test_status();
                mpa_test_clear();
                if (!vive_mp3_dct32_host((uint8_t *)input,128,(uint8_t *)actual,128,(uint8_t *)scratch,128,dct,&n) || n!=32) return 3;
                dct_errors=diff("DCT",dct_errors,dct,mode,denorm,row,expect,1,actual,ref,mpa_test_status());
                transforms++;
                fill(history,1024,&seed,row+1);
                int at=(row%16)*32;
                for (int stride=1;stride<=2;stride++) {
                    int dither=row%4==0 ? -33554433 : (row%4==1 ? 33554433 : 0);
                    int state=dither,path=mp3_window_order(scalar,stride);
                    if (path<0) return 2;
                    memcpy(original,history,sizeof(history)); memcpy(original+at,input,sizeof(input));
                    mpa_test_clear(); dsp.apply_window_float(original+at,ff_mpa_synth_window_float,&state,expect,stride);
                    ref=mpa_test_status();
                    mpa_test_clear();
                    if (!vive_mp3_float_window_host((uint8_t *)(history+at),2048,(uint8_t *)input,128,
                        (uint8_t *)ff_mpa_synth_window_float,3072,(uint8_t *)actual,128,path,(uint32_t)dither,&n) || n!=32) return 3;
                    window_errors=diff("WINDOW",window_errors,path,mode,denorm,row,expect,stride,actual,ref,mpa_test_status());
                    windows++;
                }
            }
        }
    }
    fesetenv(FE_DFL_ENV);av_force_cpu_flags(-1);
    printf("transforms=%u window_slots=%u dct_mismatches=%u window_mismatches=%u raw_padding_status=%u\n",
           transforms, windows, dct_errors, window_errors, raw_padding_status);
    return !!(dct_errors+window_errors);
}
