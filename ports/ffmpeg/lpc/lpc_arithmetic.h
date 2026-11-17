/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_LPC_ARITHMETIC_H
#define VIVE_LPC_ARITHMETIC_H
#include "config.h"
#ifndef VIVE_LPC_BUILD_MODE
#include "lpc_rounding.h"
#endif
#include "libavutil/cpu.h"
#if ARCH_X86
#include "libavutil/x86/cpu.h"
#elif ARCH_RISCV
#include "libavutil/riscv/cpu.h"
#endif

/* FLAC quantizes a sequence of floating reductions to integer coefficients.
 * Match the accumulation order selected by the configured libavcodec and
 * libavutil, including av_force_cpu_flags() from the public interface. */
static inline unsigned vive_lpc_scalar_mode(void)
{
#ifdef VIVE_LPC_BUILD_MODE
    return VIVE_LPC_BUILD_MODE;
#else
    /* Cross builds without a target runner determine this once at open. */
    return vive_lpc_build_mode();
#endif
}

static inline unsigned vive_lpc_arithmetic(unsigned max_order)
{
    unsigned mode = vive_lpc_scalar_mode();
#if ARCH_X86
    int flags = av_get_cpu_flags();
    if (INLINE_SSE2_SLOW(flags))
        mode |= 4;
    if (EXTERNAL_SSE2(flags)) {
        mode |= 1;
        mode &= ~32u;
        if (max_order >= 4)
            mode |= 64;
    }
    if (EXTERNAL_AVX2(flags))
        mode = (mode & ~3u) | 2;
    if (EXTERNAL_AVX_FAST(flags))
        mode &= ~32u;
    if (EXTERNAL_FMA3_FAST(flags))
        mode |= 32;
#elif ARCH_RISCV && HAVE_RVV && __riscv_xlen >= 64
    int flags = av_get_cpu_flags();
    if ((flags & AV_CPU_FLAG_RVV_F64) && (flags & AV_CPU_FLAG_RVB)) {
        unsigned width = ff_get_rv_vlenb();
        mode |= 3 | (width << 8);
        if (width > max_order)
            mode |= 16;
    }
#else
    (void)max_order;
#endif
    return mode;
}
#endif
