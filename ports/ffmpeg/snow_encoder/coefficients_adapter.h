/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "coefficients_api.h"

static size_t snow_band_elements(int width, int height, int stride)
{
    return width && height ? (size_t)(height - 1) * stride + width : 0;
}

bool vsec_symbol(uint64_t ctx, uint64_t band, uint64_t state, uint64_t value, uint64_t exponent)
{
    SnowContext *s = (void *)(uintptr_t)ctx;
    SubBand *b = (void *)(uintptr_t)band;
    put_symbol2(&s->c, b->state[state], value, (int)exponent);
    return true;
}

bool vsec_bit(uint64_t ctx, uint64_t band, uint64_t state, uint64_t value)
{
    SnowContext *s = (void *)(uintptr_t)ctx;
    SubBand *b = (void *)(uintptr_t)band;
    put_rac(&s->c, &b->state[0][state], value);
    return true;
}

bool vsec_space(uint64_t ctx, uint64_t *available)
{
    SnowContext *s = (void *)(uintptr_t)ctx;
    *available = s->c.bytestream_end - s->c.bytestream;
    return true;
}

bool vsec_full(uint64_t ctx, uint64_t *status)
{
    SnowContext *s = (void *)(uintptr_t)ctx;
    av_log(s->avctx, AV_LOG_ERROR, "encoded frame too large\n");
    *status = (uint32_t)AVERROR(ENOMEM);
    return true;
}

static int encode_subband(SnowContext *s, SubBand *b, const IDWTELEM *src,
                          const IDWTELEM *parent, int stride, int orientation)
{
    int pw = parent ? b->parent->width : 0;
    int ph = parent ? b->parent->height : 0;
    size_t size = snow_band_elements(b->width, b->height, stride);
    size_t upper = snow_band_elements(pw, ph, 2 * stride);
    size_t runs = (size_t)b->width * b->height + 1;
    uint64_t rc;
    if (!vive_snow_encode_subband((const uint8_t *)src, size * sizeof(*src),
                                  (const uint8_t *)parent, upper * sizeof(*parent),
                                  (const uint8_t *)ff_quant3bA, 256,
                                  (uint8_t *)s->run_buffer, runs * sizeof(*s->run_buffer),
                                  (uintptr_t)s, (uintptr_t)b, b->width, b->height,
                                  stride, pw, ph, HAVE_BIGENDIAN, &rc))
        return AVERROR_BUG;
    return (int)rc;
}

static void quantize(SnowContext *s, SubBand *b, IDWTELEM *dst, DWTELEM *src, int stride, int bias)
{
    size_t n = snow_band_elements(b->width, b->height, stride);
    vive_snow_quantize_band((const uint8_t *)src, n * sizeof(*src), ff_qexp, QROOT,
                            (uint8_t *)dst, n * sizeof(*dst), b->width, b->height,
                            stride, s->qlog, b->qlog, bias, QEXPSHIFT, HAVE_BIGENDIAN);
}

static void dequantize(SnowContext *s, SubBand *b, IDWTELEM *src, int stride)
{
    size_t n = snow_band_elements(b->width, b->height, stride);
    vive_snow_dequantize_band(ff_qexp, QROOT, (uint8_t *)src, n * sizeof(*src),
                              b->width, b->height, stride, s->qlog, b->qlog,
                              s->qbias, QEXPSHIFT, HAVE_BIGENDIAN);
}

static inline void snow_adjust_band(SubBand *b, IDWTELEM *src, int stride, int undo, int median)
{
    size_t n = snow_band_elements(b->width, b->height, stride);
    vive_snow_correlate_band((uint8_t *)src, n * sizeof(*src), b->width,
                             b->height, stride, undo, median, HAVE_BIGENDIAN);
}

static void decorrelate(SnowContext *s, SubBand *b, IDWTELEM *src, int stride, int inverse, int median)
{
    snow_adjust_band(b, src, stride, 1, median);
}

static void correlate(SnowContext *s, SubBand *b, IDWTELEM *src, int stride, int inverse, int median)
{
    snow_adjust_band(b, src, stride, 0, median);
}

bool vsec_shape(uint64_t ctx, uint64_t plane, uint64_t level, uint64_t orientation,
                uint64_t *first, uint64_t *width, uint64_t *height, uint64_t *pitch)
{
    const SnowContext *s = (void *)(uintptr_t)ctx;
    const Plane *p = (void *)(uintptr_t)plane;
    const SubBand *b = &p->band[level][orientation];
    *first = b->ibuf - s->spatial_idwt_buffer;
    *width = b->width;
    *height = b->height;
    *pitch = b->stride;
    return true;
}

bool vsec_inverse(uint64_t ctx, uint8_t *plane, size_t bytes, uint64_t width, uint64_t height)
{
    SnowContext *s = (void *)(uintptr_t)ctx;
    ff_spatial_idwt((IDWTELEM *)plane, s->temp_idwt_buffer, width, height, width,
                    s->spatial_decomposition_type, s->spatial_decomposition_count);
    return true;
}

bool vsec_weight(uint64_t plane, uint64_t level, uint64_t orientation, uint64_t value)
{
    Plane *p = (void *)(uintptr_t)plane;
    p->band[level][orientation].qlog = (int)value;
    return true;
}

static void calculate_visual_weight(SnowContext *s, Plane *p)
{
    size_t n = (size_t)p->width * p->height * sizeof(*s->spatial_idwt_buffer);
    vive_snow_visual_weights((uint8_t *)s->spatial_idwt_buffer, n, (uintptr_t)s, (uintptr_t)p,
                             p->width, p->height, s->spatial_decomposition_count, HAVE_BIGENDIAN);
}
