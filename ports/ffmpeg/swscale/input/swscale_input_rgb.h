/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_swscale_input.h>

/* The matrix table belongs to the FFmpeg scaling context. Each group of
 * three coefficients maps R/G/B to one working plane. */
static inline void swsi_matrix_samples(const uint8_t *red, const uint8_t *green, const uint8_t *blue,
                                       void *dst, int width, unsigned stride, unsigned bytes, int big,
                                       int skip, int depth, int pair, const void *table, int channel,
                                       int floating)
{
    const int32_t *coeff = (const int32_t *)table + channel * 3;
    size_t n = (size_t)width * (pair + 1);
    size_t extent = n ? (n - 1) * stride + bytes : 0;
    av_assert0(vive_sws_input_matrix(red, extent, green, extent, blue, extent,
                                    dst, (size_t)width * 2, width, stride, bytes, big, skip, depth,
                                    pair, (uint32_t)coeff[0], (uint32_t)coeff[1], (uint32_t)coeff[2],
                                    !!channel, floating, HAVE_FAST_FLOAT16, HAVE_BIGENDIAN));
}

static inline void swsi_rgb(const void *pixels, void *dst, int width, unsigned stride, unsigned bytes,
                            int bgr, int big, int pair, const void *table, int channel, int floating)
{
    const uint8_t *p = pixels;
    swsi_matrix_samples(p + (bgr ? 2 * bytes : 0), p + bytes, p + (bgr ? 0 : 2 * bytes),
                        dst, width, stride, bytes, big, 0, floating ? 16 : bytes * 8,
                        pair, table, channel, floating);
}

static inline void swsi_bits(const uint8_t *src, void *dst, int width, enum AVPixelFormat fmt,
                             int big, int pair, int shp, unsigned mr, unsigned mg, unsigned mb,
                             int sr, int sg, int sb, int gr, int gg, int gb, int scale,
                             const int32_t *table, int channel)
{
    const int32_t *coeff = table + channel * 3;
    int rgba = fmt == AV_PIX_FMT_RGBA || fmt == AV_PIX_FMT_BGRA || fmt == AV_PIX_FMT_ARGB || fmt == AV_PIX_FMT_ABGR;
    int rgb10 = fmt == AV_PIX_FMT_X2RGB10LE || fmt == AV_PIX_FMT_X2BGR10LE;
    int bytes = (rgba || rgb10) ? 4 : 2;
    int green_all = shp || fmt == AV_PIX_FMT_BGR565LE || fmt == AV_PIX_FMT_BGR565BE ||
                           fmt == AV_PIX_FMT_RGB565LE || fmt == AV_PIX_FMT_RGB565BE;
    av_assert0(vive_sws_input_packed_matrix(src, (size_t)width * bytes * (pair + 1),
                                           dst, (size_t)width * 2, width, bytes,
                                           rgba ? HAVE_BIGENDIAN : big, pair, green_all, shp,
                                           mr, mg, mb, sr, sg, sb, (uint32_t)coeff[0] << gr,
                                           (uint32_t)coeff[1] << gg, (uint32_t)coeff[2] << gb,
                                           scale, !!channel, HAVE_BIGENDIAN));
}

static inline void swsi_float(const void *src, void *dst, int width, unsigned stride,
                              unsigned bytes, int big)
{
    size_t extent = width ? ((size_t)width - 1) * stride + bytes : 0;
    av_assert0(vive_sws_input_float_lane(src, extent, dst, (size_t)width * 2,
                                         width, stride, bytes, big, HAVE_FAST_FLOAT16, HAVE_BIGENDIAN));
}
