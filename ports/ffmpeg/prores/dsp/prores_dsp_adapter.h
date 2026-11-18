/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifdef VIVE_PRORES_DSP_LOCAL
#include VIVE_PRORES_DSP_LOCAL
#else
#include "prores_dsp_vive.h"
#endif

/* The standalone DCT comparison includes proresdsp.c for this transform. */
static inline void prores_idct_10(int16_t *block, const int16_t *qmat)
{
    av_assert0(vive_prores_dsp_transform((uint8_t *)block, 128, (const uint8_t *)qmat,
                                         128, 10, HAVE_BIGENDIAN));
}

static bool prores_vive_put(uint16_t *out, ptrdiff_t linesize, int16_t *block,
                            const int16_t *qmat, unsigned depth, bool bayer)
{
    uint64_t first, pitch, span;
    if (!vive_prores_dsp_window(linesize, bayer, &first, &pitch, &span))
        return false;
    uint8_t *pixels = (uint8_t *)out - first;
    uint8_t *coefficients = (uint8_t *)block;
    if (!vive_prores_dsp_transform(coefficients, 128, (const uint8_t *)qmat, 128, depth, HAVE_BIGENDIAN))
        return false;
    uintptr_t dst = (uintptr_t)pixels, src = (uintptr_t)coefficients;
    if (dst <= src ? src - dst < span : dst - src < 128) {
        uintptr_t low = FFMIN(dst, src);
        size_t length = FFMAX(dst - low + span, src - low + 128);
        return vive_prores_dsp_write_alias((uint8_t *)low, length, src - low, dst - low + first,
                                           pitch, depth, bayer, HAVE_BIGENDIAN);
    }
    return vive_prores_dsp_write(coefficients, 128, pixels, span, first, pitch,
                                 depth, bayer, HAVE_BIGENDIAN);
}

static void prores_idct_put_10_c(uint16_t *out, ptrdiff_t linesize, int16_t *block, const int16_t *qmat)
{
    prores_vive_put(out, linesize, block, qmat, 10, false);
}

static void prores_idct_put_12_c(uint16_t *out, ptrdiff_t linesize, int16_t *block, const int16_t *qmat)
{
    prores_vive_put(out, linesize, block, qmat, 12, false);
}

static void prores_idct_put_bayer_12_c(uint16_t *out, ptrdiff_t linesize, int16_t *block, const int16_t *qmat)
{
    prores_vive_put(out, linesize, block, qmat, 12, true);
}
