/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "config.h"
#include "libavutil/cpu.h"
#include "libavutil/softfloat.h"
#include "libavutil/intfloat.h"
#include "libavutil/avassert.h"
#include "libavcodec/sbrdsp.h"
#include "vive_aac_sbrdsp.h"
#include <stdio.h>
#include <string.h>

typedef INTFLOAT Complex[2];
static unsigned seed = 0x6456452;
static unsigned next(void)
{
    seed ^= seed << 13; seed ^= seed >> 17; return seed ^= seed << 5;
}

static INTFLOAT make_sample(unsigned kind, int index)
{
    switch (kind) {
    case 0: return 0;
    case 1: return index == 19 ? -32768 : 0;
    case 2: return (index & 1) ? 32767 : -32768;
    case 3: return (int32_t)(next() >> 16) - 0x8000;
    case 4: return (int32_t)next();
    default:
#if USE_FIXED
        return (next() & 1u) ? INT32_MAX : INT32_MIN;
#else
        return av_int2float((next() & 0x807fffffu) | (((next() % 60) + 96) << 23));
#endif
    }
}

static int compare(int flags, unsigned mode)
{
    SBRDSPContext dsp;
    av_force_cpu_flags(flags);
    AAC_RENAME(ff_sbrdsp_init)(&dsp);
    _Alignas(32) Complex x[256];
    for (int i = 0; i < 720; i++) {
        int n = 2 + (next() % 128) * 2;
        for (int j = 0; j < 256; j++)
            for (int k = 0; k < 2; k++)
                x[j][k] = make_sample(i % 6, 2*j+k);
#if USE_FIXED
        SoftFloat a = dsp.sum_square(x, n);
        uint64_t m = 0, exp = 0;
        av_assert0(vive_aac_sbrdsp_sum_fixed((const uint8_t *)x, n*sizeof(*x), HAVE_BIGENDIAN, &m, &exp));
        if (a.mant != (int32_t)m || a.exp != (int32_t)exp) {
            fprintf(stderr, "fixed sum vector %d n=%d: stock (%d,%d), Surface (%d,%d)\n",
                    i,n,a.mant,a.exp,(int32_t)m,(int32_t)exp);
            return 1;
        }
        _Alignas(32) SoftFloat wanted[3][2][2], got[3][2][2];
#else
        uint32_t a = av_float2int(dsp.sum_square(x,n));
        uint64_t bits = 0;
        av_assert0(vive_aac_sbrdsp_sum_float((const uint8_t *)x,n*sizeof(*x),mode,HAVE_BIGENDIAN,&bits));
        if (a != (uint32_t)bits) {
            fprintf(stderr,"float sum mode %u vector %d n=%d: stock %08x, Surface %08x\n",mode,i,n,a,(unsigned)bits);
            return 1;
        }
        _Alignas(32) float wanted[3][2][2], got[3][2][2];
#endif
        memset(wanted,0xa7,sizeof(wanted)); memcpy(got,wanted,sizeof(got));
        dsp.autocorrelate((const Complex *)x,wanted);
#if USE_FIXED
        av_assert0(vive_aac_sbrdsp_corr_fixed((const uint8_t *)x,40*sizeof(*x),(uint8_t *)got,sizeof(got),HAVE_BIGENDIAN));
#else
        av_assert0(vive_aac_sbrdsp_corr_float((const uint8_t *)x,40*sizeof(*x),(uint8_t *)got,sizeof(got),mode,HAVE_BIGENDIAN));
#endif
        if (memcmp(got,wanted,sizeof(got))) {
            for (size_t j = 0; j < sizeof(got)/sizeof(uint32_t); j++) {
                uint32_t expected, observed;
                memcpy(&expected,(uint8_t *)wanted+4*j,4);
                memcpy(&observed,(uint8_t *)got+4*j,4);
                if (expected != observed)
                    fprintf(stderr,"fixed=%d mode=%u vector=%d phi-word %zu: stock %08x, Surface %08x\n",
                            USE_FIXED,mode,i,j,expected,observed);
            }
            return 1;
        }
    }
    printf("fixed=%d mode=%u flags=%x: 720 sums and 720 covariance matrices bitwise equal\n",USE_FIXED,mode,flags);
    return 0;
}

int main(void)
{
    int flags = av_get_cpu_flags();
    if (compare(0,0)) return 1;
#if !USE_FIXED && ARCH_AARCH64 && HAVE_NEON
    if (flags & AV_CPU_FLAG_NEON) return compare(flags,1);
#elif !USE_FIXED && ARCH_X86 && HAVE_SSE
    if (flags & AV_CPU_FLAG_SSE) {
        if (compare(AV_CPU_FLAG_MMX | AV_CPU_FLAG_MMXEXT | AV_CPU_FLAG_SSE,2)) return 1;
        return compare(flags,2);
    }
#endif
    return 0;
}
