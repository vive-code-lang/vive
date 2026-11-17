/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef SWSO_HIGH_RGB_CALLBACKS_H
#define SWSO_HIGH_RGB_CALLBACKS_H
#include <vive_swso_high_rgb.h>

/* Bind the six matrix members explicitly. Their placement in SwsInternal is
 * private to FFmpeg, while the Surface workers receive a contiguous view. */
static inline void swso_high_matrix(const SwsInternal *c, int32_t m[6])
{
    m[0] = c->yuv2rgb_y_offset;
    m[1] = c->yuv2rgb_y_coeff;
    m[2] = c->yuv2rgb_v2r_coeff;
    m[3] = c->yuv2rgb_v2g_coeff;
    m[4] = c->yuv2rgb_u2g_coeff;
    m[5] = c->yuv2rgb_u2b_coeff;
}

static inline void swso_high_packed(SwsInternal *c, const void *yr, const void *ur,
                                    const void *vr, const void *ar, const int16_t *yw,
                                    int yn, const int16_t *cw, int cn, uint16_t *dst,
                                    int width, int mode, int yp, int cp, int full,
                                    enum AVPixelFormat fmt, int words, int big)
{
    int32_t m[6];
    const size_t pixels = swso_row_pixels((uint8_t *)dst, full ? (size_t)width : FFALIGN(width, 2), words * 2);
    const int bgr = av_pix_fmt_desc_get(fmt)->comp[0].offset != 0;
    swso_high_matrix(c, m);
    av_assert0(vive_sws_out_high_packed((uintptr_t)yr, (uintptr_t)ur, (uintptr_t)vr, (uintptr_t)ar,
                                        (const uint8_t *)yw, yn * sizeof(*yw),
                                        (const uint8_t *)cw, cn * sizeof(*cw), (const uint8_t *)m, sizeof(m),
                                        (uint8_t *)dst, pixels * words * 2, pixels, mode, yp, cp, full,
                                        bgr, words, big, HAVE_BIGENDIAN));
}

static inline void swso_high_many(SwsInternal *c, const int16_t *yw, const int32_t **yr, int yn,
                                  const int16_t *cw, const int32_t **ur, const int32_t **vr, int cn,
                                  const int32_t **ar, uint16_t *dst, int width, int y,
                                  enum AVPixelFormat fmt, int has_alpha, int rgba, int big, int full)
{
    swso_high_packed(c, yr, ur, vr, has_alpha ? ar : NULL, yw, yn, cw, cn, dst, width,
                     0, 0, 0, full, fmt, rgba ? 4 : 3, big);
}

static inline void swso_high_two(SwsInternal *c, const int32_t *yr[2], const int32_t *ur[2],
                                 const int32_t *vr[2], const int32_t *ar[2], uint16_t *dst,
                                 int width, int yp, int cp, int y, enum AVPixelFormat fmt,
                                 int has_alpha, int rgba, int big, int full)
{
    swso_high_packed(c, yr, ur, vr, has_alpha ? ar : NULL, NULL, 0, NULL, 0, dst, width,
                     2, yp, cp, full, fmt, rgba ? 4 : 3, big);
}

static inline void swso_high_one(SwsInternal *c, const int32_t *yrow, const int32_t *ur[2],
                                 const int32_t *vr[2], const int32_t *arow, uint16_t *dst,
                                 int width, int cp, int y, enum AVPixelFormat fmt,
                                 int has_alpha, int rgba, int big, int full)
{
    const int32_t *yr[] = { yrow }, *ar[] = { arow };
    swso_high_packed(c, yr, ur, vr, has_alpha ? ar : NULL, NULL, 0, NULL, 0, dst, width,
                     1, 0, cp, full, fmt, rgba ? 4 : 3, big);
}

#define yuv2rgba64_X_c_template(...)      swso_high_many(__VA_ARGS__, 0)
#define yuv2rgba64_2_c_template(...)      swso_high_two(__VA_ARGS__, 0)
#define yuv2rgba64_1_c_template(...)      swso_high_one(__VA_ARGS__, 0)
#define yuv2rgba64_full_X_c_template(...) swso_high_many(__VA_ARGS__, 1)
#define yuv2rgba64_full_2_c_template(...) swso_high_two(__VA_ARGS__, 1)
#define yuv2rgba64_full_1_c_template(...) swso_high_one(__VA_ARGS__, 1)

static inline void swso_high_planar(SwsInternal *c, const int16_t *yw, const int16_t **yr,
                                    int yn, const int16_t *cw, const int16_t **ur,
                                    const int16_t **vr, int cn, const int16_t **ar,
                                    uint8_t **dst, int width, int y, int msb, int lanes)
{
    const AVPixFmtDescriptor *d = av_pix_fmt_desc_get(c->opts.dst_format);
    const int depth = d->comp[0].depth;
    const int bytes = depth == 8 ? 1 : depth == 32 ? 4 : 2;
    const size_t pixels = FFALIGN((size_t)width, lanes);
    const int alpha = (d->flags & AV_PIX_FMT_FLAG_ALPHA) && ar;
    int32_t m[6];
    swso_high_matrix(c, m);
    av_assert0(vive_sws_out_high_planar((uintptr_t)yr, (uintptr_t)ur, (uintptr_t)vr,
                                        alpha ? (uintptr_t)ar : 0, (const uint8_t *)yw, yn * sizeof(*yw),
                                        (const uint8_t *)cw, cn * sizeof(*cw), (const uint8_t *)m, sizeof(m),
                                        dst[0], swso_row_pixels(dst[0], pixels, bytes) * bytes,
                                        dst[1], swso_row_pixels(dst[1], pixels, bytes) * bytes,
                                        dst[2], swso_row_pixels(dst[2], pixels, bytes) * bytes,
                                        alpha ? dst[3] : NULL, alpha ? swso_row_pixels(dst[3], pixels, bytes) * bytes : 0,
                                        pixels, depth, msb ? 16 - depth : 0,
                                        !!(d->flags & AV_PIX_FMT_FLAG_BE), HAVE_BIGENDIAN,
                                        depth == 16 && lanes == 1));
}

#include <swso_high_gbr_bind.h>
#define SWSO_GBR_WRITER(storage, name, msb, lanes) \
    storage SWSO_GBR_FN(name) \
    { swso_high_planar(c, yw, yr, yn, cw, ur, vr, cn, ar, dst, width, y, msb, lanes); }

SWSO_GBR_WRITER(static, yuv2gbrp_full_X_c, 0, 1)
SWSO_GBR_WRITER(static, yuv2gbrpmsb_full_X_c, 1, 1)
SWSO_GBR_WRITER(static, yuv2gbrp16_full_X_c, 0, 1)
SWSO_GBR_WRITER(static, yuv2gbrpf32_full_X_c, 0, 1)
#if ARCH_X86_64
SWSO_GBR_WRITER(, ff_vive_sws_gbr4, 0, 4)
SWSO_GBR_WRITER(, ff_vive_sws_gbr8, 0, 8)
#endif
#undef SWSO_GBR_WRITER
#endif
