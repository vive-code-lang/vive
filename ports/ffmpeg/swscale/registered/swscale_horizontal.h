/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_swscale.h>

static void vive_hscale(SwsInternal *c, int16_t *dst, int w, const uint8_t *src,
                        const int16_t *filter, const int32_t *pos, int taps, int src_w)
{
    const AVPixFmtDescriptor *fmt = av_pix_fmt_desc_get(c->opts.src_format);
    int bytes = c->srcBpc == 8 ? 1 : 2;
    int result = c->dstBpc <= 14 ? 15 : 19;
    av_assert0(vive_sws_horizontal(src, (size_t)src_w * bytes,
                                  (const uint8_t *)filter, (size_t)w * taps * sizeof(*filter),
                                  (const uint8_t *)pos, (size_t)w * sizeof(*pos),
                                  (uint8_t *)dst, (size_t)w * (result == 15 ? 2 : 4),
                                  w, taps, bytes, result, fmt->comp[0].depth,
                                  isAnyRGB(c->opts.src_format) || c->opts.src_format == AV_PIX_FMT_PAL8,
                                  !!(fmt->flags & AV_PIX_FMT_FLAG_FLOAT), AV_HAVE_BIGENDIAN));
}

static void vive_hscale_luma(SwsInternal *c, int16_t *dst, int w, const uint8_t *src,
                             const int16_t *filter, const int32_t *pos, int taps)
{
    vive_hscale(c, dst, w, src, filter, pos, taps, c->opts.src_w);
}

static void vive_hscale_chroma(SwsInternal *c, int16_t *dst, int w, const uint8_t *src,
                               const int16_t *filter, const int32_t *pos, int taps)
{
    vive_hscale(c, dst, w, src, filter, pos, taps, c->chrSrcW);
}
