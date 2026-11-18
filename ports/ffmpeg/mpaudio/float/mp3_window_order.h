/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_MP3_WINDOW_ORDER_H
#define VIVE_MP3_WINDOW_ORDER_H
#include "config.h"
#include <stdint.h>
#ifndef MP3_SPLIT_NEGATIVE_PREFIX
#define MP3_SPLIT_NEGATIVE_PREFIX 0
#endif

#ifndef MP3_GROUPED_WINDOW
#define MP3_GROUPED_WINDOW 0
#endif

/* AArch64 DN or alternate FP handling changes NaN selection. */
static inline int mp3_imdct_scalar_order(int contracted)
{
    int order = contracted | ((ARCH_AARCH64 != !!contracted) << 1);
#if ARCH_AARCH64
    uint64_t fpcr;
    __asm__ volatile("mrs %0, fpcr" : "=r"(fpcr));
    if (fpcr & (UINT64_C(1) << 25)) order |= 4;
    if (fpcr & 2) order |= 8;
#endif
    return order;
}

/* Match the arithmetic order of the selected FFmpeg window callback. */
static inline int mp3_window_order(int scalar, int stride)
{
    int alternate = 0;
#if ARCH_AARCH64 && HAVE_INLINE_ASM
    uint64_t fpcr;
    __asm__ volatile ("mrs %0, fpcr" : "=r"(fpcr));
    alternate = (fpcr & 2) ? 16 : 0;
#endif
    if (HAVE_BIGENDIAN)
        return -1;
    int grouped = 0;
#if ARCH_X86_64
    if (MP3_GROUPED_WINDOW < 0)
        return -1;
    grouped = MP3_GROUPED_WINDOW ? (32 | (scalar && stride == 1 ? 64 : 0)) : 0;
#endif
    if (scalar) {
        if (!MP3_KNOWN_SCALAR_ORDER)
            return -1;
        if (MP3_SCALAR_CONTRACTION)
            return (MP3_NEGATIVE_DOT ? 3 : 6) | alternate;
        return (MP3_NEGATIVE_DOT ? 5 : 0) | (MP3_SPLIT_NEGATIVE_PREFIX << 3) | alternate | grouped;
    }
#if ARCH_AARCH64
    return 4 | alternate;
#elif ARCH_X86_64
    return (stride == 1 ? 1 : 2) | (MP3_SPLIT_NEGATIVE_PREFIX << 3) | grouped;
#else
    return -1;
#endif
}
#endif
