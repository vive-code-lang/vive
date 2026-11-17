/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <stdint.h>
#include <string.h>
#include "config.h"
#include "libavutil/cpu.h"
#include "libavcodec/vvc/dec.h"
#include "libavcodec/vvc/dsp.h"
#include "vvc_lmcs_adapter.h"
#include "stock_lmcs.inc"

static uint32_t state = 2762;
static unsigned next(void)
{
    state = state*1664525+1013904223;
    return state >> 12;
}

int main(void)
{
    H266RawSPS sps;
    H266RawAPS a;
    VVCLMCS ref,out;
    int valid=0,refused=0;
    av_force_cpu_flags(0);
    for (int k=0;k<1024;k++) {
        memset(&a,0,sizeof(a));
        memset(&sps,0,sizeof(sps));
        int bits=8+2*(k%3);
        if (!(k%43)) bits=14;
        sps.sps_bitdepth_minus8=bits-8;
        const int unit=1<<(bits-4);
        a.lmcs_min_bin_idx=k%4;
        a.lmcs_delta_max_bin_idx=(k/4)%5;
        for(int i=0;i<16;i++) {
            a.lmcs_delta_sign_cw_flag[i]=(k%3)?next()&1:1;
            a.lmcs_delta_abs_cw[i]=(k%3)?next()%(unit/4+1):0;
        }
        a.lmcs_delta_sign_crs_flag=k&1;
        a.lmcs_delta_abs_crs=(k%5)?next()%4:unit/2;
        memset(&ref,0xba,sizeof(ref)); memcpy(&out,&ref,sizeof(out));
        const H266RawAPS *arg=k%37?&a:NULL;
        const int want=lmcs_derive_lut(&ref,arg,&sps), got=ff_vive_lmcs_derive(&out,arg,&sps);
        if (want!=got || memcmp(&ref,&out,sizeof(ref))) {
            fprintf(stderr,"table state differs case=%d bits=%d stock=%d checked=%d\n",k,bits,want,got);
            return 1;
        }
        if (want<0) {refused++;continue;}
        valid++;
        VVCDSPContext dsp;
        ff_vvc_dsp_init(&dsp,bits);
        uint16_t a0[19*8],b0[19*8];
        for(int pos=0;pos<19*8;pos++) a0[pos]=(bits>8) ? next() & ((1u<<bits)-1) : next();
        memcpy(b0,a0,sizeof(a0));
        const int shift=bits>8, pitch=19<<shift, h=7, w=13;
        const int reverse=k&1, origin=reverse?(h-1)*pitch:0, stride=reverse?-pitch:pitch;
        dsp.lmcs.filter((uint8_t *)a0+origin,stride,w,h,&ref.inv_lut);
        ff_vive_lmcs_pixels((uint8_t *)b0+origin,stride,w,h,&out.inv_lut,bits);
        if (memcmp(a0,b0,sizeof(a0))) {fprintf(stderr,"pixel case %d\n",k);return 1;}
    }
    printf("1024 LMCS states matched (%d LUT/plane comparisons, %d error/partial-state comparisons)\n",valid,refused);
}
