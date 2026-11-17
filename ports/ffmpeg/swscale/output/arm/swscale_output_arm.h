/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_swscale_output_arm.h>

static void swso_high_neon(const int16_t *filter, int taps, const int16_t **rows,
                           uint8_t *dst, int width, int bits, int big)
{
    int vector_width = width & ~7;
    if (vector_width)
        swso_filter(filter, taps, rows, dst, vector_width, bits, big, 0, 1, NULL, 0);
    if (width != vector_width)
        av_assert0(vive_sws_arm_unsigned_tail((uintptr_t)rows, (const uint8_t *)filter, taps * sizeof(*filter),
                                              dst, (size_t)width * 2, vector_width, width, bits, big, HAVE_BIGENDIAN));
}

#define SWSO_HIGH_NEON(bits, big) \
static void swso_high_neon_##bits##_##big(const int16_t *f, int taps, const int16_t **s, \
                                          uint8_t *d, int w, const uint8_t *dither, int offset) \
{ swso_high_neon(f, taps, s, d, w, bits, big); }
#define SWSO_DEPTH(bits) SWSO_HIGH_NEON(bits, 0) SWSO_HIGH_NEON(bits, 1)
SWSO_DEPTH(9)
SWSO_DEPTH(10)
SWSO_DEPTH(12)
SWSO_DEPTH(14)
#undef SWSO_HIGH_NEON
#undef SWSO_DEPTH

static yuv2planarX_fn swso_high_neon_writer(enum AVPixelFormat format)
{
    const int big = !!isBE(format);
#define SWSO_SELECT(bits) case bits: return big ? swso_high_neon_##bits##_1 : swso_high_neon_##bits##_0
    switch (av_pix_fmt_desc_get(format)->comp[0].depth) {
    SWSO_SELECT(9);
    SWSO_SELECT(10);
    SWSO_SELECT(12);
    SWSO_SELECT(14);
    default: av_unreachable("invalid high-depth NEON format");
    }
#undef SWSO_SELECT
}
