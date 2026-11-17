/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_swscale_pixel_tables.h>

static unsigned swst_component(const AVComponentDescriptor *d)
{
    return d->shift | (d->depth << 4);
}

/* Each byte gives the destination bit shift for R, G, B or A. */
static uint32_t swst_palette_order(enum AVPixelFormat format)
{
    switch (format) {
    case AV_PIX_FMT_BGR32:
#if !HAVE_BIGENDIAN
    case AV_PIX_FMT_RGB24:
#endif
        return 0x18100800;
    case AV_PIX_FMT_BGR32_1:
#if HAVE_BIGENDIAN
    case AV_PIX_FMT_BGR24:
#endif
        return 0x00181008;
    case AV_PIX_FMT_RGB32_1:
#if HAVE_BIGENDIAN
    case AV_PIX_FMT_RGB24:
#endif
        return 0x00081018;
    case AV_PIX_FMT_GBRP:
    case AV_PIX_FMT_GBRAP:
        return HAVE_BIGENDIAN ? 0x00101808 : 0x18080010;
    default:
        return 0x18000810;
    }
}

void ff_update_palette(SwsInternal *c, const uint32_t *palette)
{
    const AVPixFmtDescriptor *d = av_pix_fmt_desc_get(c->opts.src_format);
    unsigned fields = 0;
    if (d->flags & AV_PIX_FMT_FLAG_RGB)
        fields = swst_component(&d->comp[0]) | (swst_component(&d->comp[1]) << 8) |
                 (swst_component(&d->comp[2]) << 16);
    size_t bytes = (d->flags & AV_PIX_FMT_FLAG_PAL) ? AVPALETTE_SIZE : 0;
    av_assert0(vive_sws_table_palette((const uint8_t *)palette, bytes,
                                     (const uint8_t *)c->input_rgb2yuv_table, sizeof(c->input_rgb2yuv_table),
                                     (uint8_t *)c->pal_rgb, sizeof(c->pal_rgb),
                                     (uint8_t *)c->pal_yuv, sizeof(c->pal_yuv), fields,
                                     swst_palette_order(c->opts.dst_format), HAVE_BIGENDIAN));
}
