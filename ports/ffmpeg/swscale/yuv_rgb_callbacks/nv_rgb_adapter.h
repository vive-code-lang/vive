/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_swscale_nv_rgb.h"
#include "swscale_plane_span.h"

static int ff_vive_yuv_nv_rgb(SwsInternal *c, const uint8_t *const src[], const int ss[],
                              int slice_y, int rows, uint8_t *const dst[], const int ds[], int kind)
{
    if (kind != 1 || (c->opts.src_format != AV_PIX_FMT_NV12 && c->opts.src_format != AV_PIX_FMT_NV21))
        return 0;
    switch (c->opts.dst_format) {
    case AV_PIX_FMT_RGB24: case AV_PIX_FMT_BGR24:
    case AV_PIX_FMT_RGBA:  case AV_PIX_FMT_BGRA:
    case AV_PIX_FMT_ARGB:  case AV_PIX_FMT_ABGR: break;
    default: return 0;
    }
    if (!rows) return 1;
    const AVPixFmtDescriptor *rgb = av_pix_fmt_desc_get(c->opts.dst_format);
    const int width = c->opts.src_w;
    const int bpp = rgb->comp[0].step;
    const uint64_t alpha = bpp == 4 ? UINT64_C(255) << (8 * rgb->comp[3].offset) : 0;
    ViveYuvRegion region = {width, rows, (rows + 1) / 2, 0};
    int ordered = ff_vive_yuv_order(c, src, ss, slice_y, dst, ds, kind, region,
                                   ff_vive_rgb_layout(c), bpp, 0, 0,
                                   c->opts.src_format == AV_PIX_FMT_NV12 ? 1 : 2, 0);
    if (ordered >= 0) return ordered;
    VivePlaneSpan y = vive_plane_span(rows, ss[0], width);
    VivePlaneSpan uv = vive_plane_span((rows + 1) / 2, ss[1], width);
    VivePlaneSpan d = vive_plane_span(rows, ds[0], (size_t)width * bpp);
    uint8_t *out = dst[0] + (ptrdiff_t)slice_y * ds[0] + d.low;
    return vive_sws_nv_rgb(src[0] + y.low, y.len, src[1] + uv.low, uv.len, out, d.len,
                           width, rows, -y.low, -uv.low, -d.low, ss[0], ss[1], ds[0],
                           c->opts.src_format == AV_PIX_FMT_NV21, bpp, 8 * rgb->comp[0].offset,
                           8 * rgb->comp[1].offset, 8 * rgb->comp[2].offset, alpha,
                           c->yuv2rgb_y_coeff, c->yuv2rgb_v2r_coeff, c->yuv2rgb_u2b_coeff,
                           c->yuv2rgb_u2g_coeff, c->yuv2rgb_v2g_coeff, c->yuv2rgb_y_offset >> 6);
}
