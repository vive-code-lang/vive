/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_MP3_STEREO_ORDER_H
#define VIVE_MP3_STEREO_ORDER_H
#include <stdint.h>
#include "config.h"

#if ARCH_X86 && HAVE_SSE_EXTERNAL
void ff_butterflies_float_sse(float *restrict, float *restrict, int);
#endif

static inline uint64_t mp3_stereo_order(void (*butterfly)(float *restrict, float *restrict, int))
{
#if ARCH_X86 && HAVE_SSE_EXTERNAL
    /* The SSE add keeps its left accumulator. Only the full-block callback
       is replaced; the normalized bands still use the compiled scalar loop. */
    if (butterfly == ff_butterflies_float_sse)
        return MPA_STEREO_SCALAR_ORDER & UINT32_MAX;
#endif
    return MPA_STEREO_SCALAR_ORDER;
}
#endif
