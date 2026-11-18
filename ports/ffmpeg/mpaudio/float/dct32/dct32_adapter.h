/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_MPAUDIO_DCT32_H
#define VIVE_MPAUDIO_DCT32_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "config.h"
#if CONFIG_LIBVIVE_MPAUDIO
#include "vive_mpa_scalar_order.h"
#endif
#include "libavcodec/dct32.h"
#include "libavcodec/mpegaudiodsp.h"

bool vive_mp3_dct32_float(const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                         uint64_t, uint64_t *);

#if ARCH_X86 && HAVE_SSE2_EXTERNAL
void ff_dct32_float_sse2(float *, const float *);
#endif
#if ARCH_X86 && HAVE_AVX_EXTERNAL
void ff_dct32_float_avx(float *, const float *);
#endif

/* FFmpeg selects its DCT and its window independently. The actual DCT
   callback determines the coefficient set and reflected pair order. */
static inline int mp3_dct32_profile(const MPADSPContext *dsp)
{
    if (dsp->dct32_float == ff_dct32_float) {
#if CONFIG_LIBVIVE_MPAUDIO
        return VIVE_MPA_SCALAR_DCT_PROFILE;
#else
        return 0;
#endif
    }
#if ARCH_X86 && HAVE_SSE2_EXTERNAL
    if (dsp->dct32_float == ff_dct32_float_sse2)
        return 1;
#endif
#if ARCH_X86 && HAVE_AVX_EXTERNAL
    if (dsp->dct32_float == ff_dct32_float_avx)
        return 2;
#endif
    return -1;
}

static inline bool vive_mp3_dct32_block(const MPADSPContext *dsp, const float *src,
                                        float *out, float *scratch)
{
    int profile = mp3_dct32_profile(dsp);
    uint64_t written;
    return !HAVE_BIGENDIAN && profile >= 0 &&
           vive_mp3_dct32_float((const uint8_t *)src, 32 * sizeof(*src),
                                (uint8_t *)out, 32 * sizeof(*out),
                                (uint8_t *)scratch, 32 * sizeof(*scratch), profile, &written);
}
#endif
