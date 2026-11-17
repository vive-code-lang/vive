/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AAC_NOISE_PROFILE_H
#define VIVE_AAC_NOISE_PROFILE_H
#include <fenv.h>
#include "libavutil/intfloat.h"
#include "vive_aac_noise_profile.h"
#include "libavutil/thread.h"
#if HAVE_SSE_EXTERNAL
float ff_scalarproduct_float_sse(const float *,const float *,int);
#endif
#if HAVE_FMA3_EXTERNAL
float ff_scalarproduct_float_fma3(const float *,const float *,int);
#endif
#if ARCH_AARCH64 && HAVE_NEON
float ff_scalarproduct_float_neon(const float *,const float *,int);
#endif

/* The scalar product is compiled in a different object from the AAC decoder.
 * GCC may multiply a packed vector and then add each lane in order, even when
 * the AAC caller contracts scalar expressions. Observe that actual function
 * at the AAC band widths that distinguish its split and fused sums. */
static AVOnce noise_scalar_once=AV_ONCE_INIT;
static int noise_scalar_profile=-1;
static void noise_scalar_init(void)
{
    static const float first[]={0x1.d502c2p29f,-0x1.22083ep30f,0x1.a63ce2p29f,-0x1.366984p30f};
    float data[16];
    fenv_t saved;
    if(feholdexcept(&saved))return;
    if(!fesetround(FE_TONEAREST)){
        int split=1,fused=1;
        for(int i=0;i<16;i++)data[i]=first[i%4];
        for(int n=4,i=0;n<=16;n*=2,i++){
            uint32_t raw=av_float2int(ff_scalarproduct_float_c(data,data,n));
            split&=raw==0x5e88bcccU+i*0x800000U;
            fused&=raw==0x5e88bccbU+i*0x800000U;
        }
        if (split) noise_scalar_profile=0;
        else if (fused) noise_scalar_profile=4;
    }
    fesetenv(&saved);
}

int avpriv_vive_aac_noise_profile(const AVFloatDSPContext *dsp)
{
    if(dsp->scalarproduct_float==ff_scalarproduct_float_c){
        ff_thread_once(&noise_scalar_once,noise_scalar_init);
        return noise_scalar_profile;
    }
#if HAVE_SSE_EXTERNAL
    if(dsp->scalarproduct_float==ff_scalarproduct_float_sse)return 1;
#endif
#if HAVE_FMA3_EXTERNAL
    if(dsp->scalarproduct_float==ff_scalarproduct_float_fma3)return 3;
#endif
#if ARCH_AARCH64 && HAVE_NEON
    if(dsp->scalarproduct_float==ff_scalarproduct_float_neon)return 2;
#endif
    return -1;
}
#endif
