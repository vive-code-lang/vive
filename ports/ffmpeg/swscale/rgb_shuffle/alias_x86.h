/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SWS_RGB_ALIAS_X86_H
#define VIVE_SWS_RGB_ALIAS_X86_H
#if ARCH_X86
#include "libavutil/x86/cpu.h"
#endif

/* Capture the binding at rgb2rgb initialization. A later call to
 * av_force_cpu_flags does not replace installed rows. */
static inline int vive_rgb_x86_mmx(int flags)
{
#if ARCH_X86 && HAVE_INLINE_ASM
    return !!INLINE_MMXEXT(flags);
#else
    return 0;
#endif
}

static inline unsigned vive_rgb_x86_shuffle_vector(int flags)
{
#if ARCH_X86
#if ARCH_X86_64 && HAVE_AVX_EXTERNAL
    if (EXTERNAL_AVX512ICL(flags)) return 64;
    if (EXTERNAL_AVX2_FAST(flags)) return 32;
#endif
    if (EXTERNAL_SSSE3(flags)) return 16;
#endif
    return 0;
}
#endif
