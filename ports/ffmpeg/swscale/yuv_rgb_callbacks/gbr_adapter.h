/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_swscale_gbr.h"
#include "vive_swscale_yuv_rgb.h"
#include "swscale_plane_span.h"

static size_t ff_vive_gbr_table_bytes(const SwsInternal *c)
{
    return c->opts.dst_format == AV_PIX_FMT_GBRP &&
           (c->opts.src_format == AV_PIX_FMT_YUV420P ||
            c->opts.src_format == AV_PIX_FMT_YUVA420P ||
            c->opts.src_format == AV_PIX_FMT_YUV422P)
           ? 1024 + 2 * YUVRGB_TABLE_LUMA_HEADROOM : 0;
}

static int ff_vive_yuv_gbr(SwsInternal *c, const uint8_t *const src[], const int ss[],
                           int slice_y, uint8_t *const dst[], const int ds[], int kind, ViveYuvRegion rgn)
{
    const enum AVPixelFormat fmt = c->opts.src_format;
    const int nv = fmt == AV_PIX_FMT_NV12 || fmt == AV_PIX_FMT_NV21;
    const int sub = fmt == AV_PIX_FMT_YUV422P;
    const uint64_t width = rgn.width, height = rgn.height, chroma_rows = rgn.chroma;

    if (c->opts.dst_format != AV_PIX_FMT_GBRP || (!ff_vive_gbr_table_bytes(c) && !(nv && kind == 1)))
        return 0;
    if (!width || !height)
        return 1;
    const int step = nv ? 2 : 1;
    const int vs = nv ? ss[1] : ss[2];
    const uint8_t *up = src[1] + (fmt == AV_PIX_FMT_NV21);
    const uint8_t *vp = nv ? src[1] + (fmt == AV_PIX_FMT_NV12) : src[2];
    const size_t chroma_bytes = (width / 2 - 1) * step + 1;
    VivePlaneSpan y = vive_plane_span(height, ss[0], width);
    VivePlaneSpan u = vive_plane_span(chroma_rows, ss[1], chroma_bytes);
    VivePlaneSpan v = vive_plane_span(chroma_rows, vs, chroma_bytes);
    VivePlaneSpan g = vive_plane_span(height, ds[0], width);
    VivePlaneSpan b = vive_plane_span(height, ds[1], width);
    VivePlaneSpan r = vive_plane_span(height, ds[2], width);
    uint8_t *gp = dst[0] + (ptrdiff_t)slice_y * ds[0] + g.low;
    uint8_t *bp = dst[1] + (ptrdiff_t)slice_y * ds[1] + b.low;
    uint8_t *rp = dst[2] + (ptrdiff_t)slice_y * ds[2] + r.low;
    const int16_t cy = kind == 1 ? c->yuv2rgb_y_coeff : (int16_t)c->yCoeff;
    const int16_t rv = kind == 1 ? c->yuv2rgb_v2r_coeff : (int16_t)c->vrCoeff;
    const int16_t bu = kind == 1 ? c->yuv2rgb_u2b_coeff : (int16_t)c->ubCoeff;
    const int16_t gu = kind == 1 ? c->yuv2rgb_u2g_coeff : (int16_t)c->ugCoeff;
    const int16_t gv = kind == 1 ? c->yuv2rgb_v2g_coeff : (int16_t)c->vgCoeff;
    const int16_t offset = kind == 1 ? c->yuv2rgb_y_offset >> 6 : (int16_t)c->yOffset;
    ViveYuvAccess io = {0};
    vive_yuv_input(&io, 0, src[0], ss[0], height, width);
    vive_yuv_input(&io, 1, up, ss[1], chroma_rows, chroma_bytes);
    vive_yuv_input(&io, 2, vp, vs, chroma_rows, chroma_bytes);
    vive_yuv_output(&io, 0, gp - g.low, ds[0], height, width);
    vive_yuv_output(&io, 1, bp - b.low, ds[1], height, width);
    vive_yuv_output(&io, 2, rp - r.low, ds[2], height, width);
    if (vive_yuv_overlaps(&io)) {
        size_t size = kind == 0 ? ff_vive_gbr_table_bytes(c) : 0;
        const uint8_t *table = size ? c->yuvTable : NULL;
        return vive_sws_gbr_order((uintptr_t)&io, table, size, size ? table + size : NULL,
                                  size ? VIVE_YUV_LOOKUP_BYTES : 0, kind, sub, step, width, height,
                                  cy, rv, bu, gu, gv, offset);
    }
    if (kind == 0) {
        const uint8_t *table = c->yuvTable;
        size_t size = ff_vive_gbr_table_bytes(c);
        return vive_sws_gbr_lookup(src[0] + y.low, y.len, up + u.low, u.len, vp + v.low, v.len,
                                   table, size, table + size, VIVE_YUV_LOOKUP_BYTES,
                                   gp, g.len, bp, b.len, rp, r.len, sub, width, height,
                                   -y.low, -u.low, -v.low, -g.low, -b.low, -r.low,
                                   ss[0], ss[1], vs, ds[0], ds[1], ds[2]);
    }
    return vive_sws_gbr_direct(src[0] + y.low, y.len, up + u.low, u.len, vp + v.low, v.len,
                               gp, g.len, bp, b.len, rp, r.len, kind, sub, step, width, height,
                               -y.low, -u.low, -v.low, -g.low, -b.low, -r.low,
                               ss[0], ss[1], vs, ds[0], ds[1], ds[2], cy, rv, bu, gu, gv, offset);
}
