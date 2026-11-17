/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SWR_AVAILABLE_CPU_H
#define VIVE_SWR_AVAILABLE_CPU_H

#include <stdint.h>
#include "libavutil/cpu.h"
#if ARCH_X86 && HAVE_X86ASM
#include "libavutil/x86/cpu.h"
#elif ARCH_AARCH64
#include "libavutil/aarch64/cpu.h"
#elif ARCH_ARM
#include "libavutil/arm/cpu.h"
#endif

static inline unsigned swr_cpu_capabilities(void)
{
#if ARCH_X86 && HAVE_X86ASM
    const int flags = av_get_cpu_flags();
    return (!!EXTERNAL_SSE(flags)) | ((!!EXTERNAL_SSE2(flags)) << 1) |
           ((!!EXTERNAL_AVX_FAST(flags)) << 2) | ((!!EXTERNAL_FMA3_FAST(flags)) << 3) |
           ((!!EXTERNAL_FMA4(flags)) << 4);
#elif ARCH_AARCH64 || ARCH_ARM
    return have_neon(av_get_cpu_flags()) ? (ARCH_AARCH64 ? 64 : 32) : 0;
#else
    return 0;
#endif
}
#endif
