/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SWSCALE_TABLES_ADAPTER_H
#define VIVE_SWSCALE_TABLES_ADAPTER_H
#include "vive_swscale_tables.h"

static bool ff_vive_yuv_pointer_table(uint8_t **slots, uint64_t base, uint64_t increment, uint64_t element)
{
    return vive_sws_yuv_table_offsets((uint8_t *)slots,
                                      (256 + 2 * YUVRGB_TABLE_HEADROOM) * sizeof(*slots),
                                      base, increment, element, YUVRGB_TABLE_HEADROOM,
                                      sizeof(*slots) == 8, HAVE_BIGENDIAN);
}

static int ff_vive_init_yuv_tables(SwsInternal *c, const int inv[4], int full, int brightness,
                                   int contrast, int saturation, int rgb, int non_native)
{
    uint64_t step, first, rv, bu, gu, gv, y_lane, r_lane, b_lane, gu_lane, gv_lane, offset_lane, scalar_offset;
    const unsigned bpp = c->dstFormatBpp;
    const unsigned room = YUVRGB_TABLE_LUMA_HEADROOM;

    if (!vive_sws_yuv_table_coefficients(inv[0], inv[1], inv[2], inv[3], full, brightness,
                                         contrast, saturation, room, &step, &first, &rv, &bu, &gu, &gv,
                                         &y_lane, &r_lane, &b_lane, &gu_lane, &gv_lane, &offset_lane, &scalar_offset))
        return AVERROR_BUG;
    c->uOffset = c->vOffset = UINT64_C(0x0400040004000400);
    c->yCoeff  = y_lane;  c->yuv2rgb_y_coeff   = (int16_t)y_lane;
    c->vrCoeff = r_lane;  c->yuv2rgb_v2r_coeff = (int16_t)r_lane;
    c->ubCoeff = b_lane;  c->yuv2rgb_u2b_coeff = (int16_t)b_lane;
    c->ugCoeff = gu_lane; c->yuv2rgb_u2g_coeff = (int16_t)gu_lane;
    c->vgCoeff = gv_lane; c->yuv2rgb_v2g_coeff = (int16_t)gv_lane;
    c->yOffset = offset_lane;
    c->yuv2rgb_y_offset = (int16_t)scalar_offset;

    uint64_t bytes, element, plane, origin;
    av_freep(&c->yuvTable);
    if (!vive_sws_yuv_table_layout(bpp, full, room, &bytes, &element, &plane, &origin)) {
        if (!isPlanar(c->opts.dst_format) || c->dstFormatBpp <= 24)
            av_log(c, AV_LOG_ERROR, "%ibpp not supported by yuv2rgb\n", c->dstFormatBpp);
        return AVERROR(EINVAL);
    }
    const size_t extra = ff_vive_rgb_lookup_extra(c);
    c->yuvTable = av_malloc(bytes + extra);
    if (!c->yuvTable)
        return AVERROR(ENOMEM);
    const bool alpha = CONFIG_SWSCALE_ALPHA && isALPHA(c->opts.src_format);
    const bool leading = c->opts.dst_format == AV_PIX_FMT_RGB32_1 || c->opts.dst_format == AV_PIX_FMT_BGR32_1;
    if (!vive_sws_yuv_table_values(c->yuvTable, bytes, bpp, rgb, leading, alpha,
                                   HAVE_BIGENDIAN ^ non_native, room, step, first))
        return AVERROR_BUG;

    /* Each native FFmpeg pointer table borrows the same live allocation.
     * Mono only publishes green. Green's V contribution is an int byte displacement. */
    const uint64_t red = (uintptr_t)c->yuvTable + origin;
    if (bpp != 1 &&
        (!ff_vive_yuv_pointer_table(c->table_rV, red, rv, element) ||
         !ff_vive_yuv_pointer_table(c->table_bU, red + 2 * plane, bu, element)))
        return AVERROR_BUG;
    if (!ff_vive_yuv_pointer_table(c->table_gU, red + plane, gu, element) ||
        !vive_sws_yuv_table_offsets((uint8_t *)c->table_gV, sizeof(c->table_gV), 0,
                                    gv, element, YUVRGB_TABLE_HEADROOM, 0, HAVE_BIGENDIAN))
        return AVERROR_BUG;
    if (extra && !ff_vive_prepare_yuv_lookup(c))
        return AVERROR_BUG;
    return 0;
}
#endif
