/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_MPA_IMDCT_PROBE_ORDER_H
#define VIVE_MPA_IMDCT_PROBE_ORDER_H
/* The isolated observer can also link the registered x86 callback classifier. */
#include "libavcodec/mpegaudiodsp.h"
#include "libavutil/cpu.h"

#if ARCH_X86 && defined(VIVE_TEST_IMDCT_ORDER)
int ff_vive_mpa_imdct36_order(const MPADSPContext *dsp);
#endif

static inline int probe_order(const MPADSPContext *dsp)
{
#if ARCH_X86 && defined(VIVE_TEST_IMDCT_ORDER)
    return ff_vive_mpa_imdct36_order(dsp);
#else
    if (dsp->imdct36_blocks_float == ff_imdct36_blocks_float)
        return 0;
#if ARCH_X86
    const int cpu = av_get_cpu_flags();
    if (cpu & AV_CPU_FLAG_AVX) return 3;
    if (cpu & (AV_CPU_FLAG_SSE3 | AV_CPU_FLAG_SSSE3)) return 1;
    return 2;
#else
    return -1;
#endif
#endif
}

static inline int probe_scalar_order(int contracted)
{
    return contracted | ((ARCH_AARCH64 != !!contracted) << 1);
}
#endif
