/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_MPA_SYNTH_DISPATCH_H
#define VIVE_MPA_SYNTH_DISPATCH_H
#include "libavcodec/mpegaudiodsp.h"
#include "mp3_window_order.h"

#if ARCH_AARCH64 && HAVE_NEON
void ff_mpadsp_apply_window_fixed_neon(int32_t *, int32_t *, int *, int16_t *, ptrdiff_t);
void ff_mpadsp_apply_window_float_neon(float *, float *, int *, float *, ptrdiff_t);
#endif
#if ARCH_X86_64 && HAVE_6REGS && HAVE_SSE_INLINE
int ff_vive_mpa_window_is_sse(const MPADSPContext *);
#endif

static inline int vive_mpa_float_window_order(const MPADSPContext *dsp, ptrdiff_t stride)
{
    if (dsp->apply_window_float == ff_mpadsp_apply_window_float)
        return mp3_window_order(1, stride == 1);
#if ARCH_AARCH64 && HAVE_NEON
    if (dsp->apply_window_float == ff_mpadsp_apply_window_float_neon)
        return mp3_window_order(0, stride == 1);
#elif ARCH_X86_64 && HAVE_6REGS && HAVE_SSE_INLINE
    if (ff_vive_mpa_window_is_sse(dsp))
        return mp3_window_order(0, stride == 1);
#endif
    return -1;
}
#endif
