/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_swscale_yuv_rgb.h"
#include "swscale_avframe_span.h"
#include "libavutil/imgutils.h"

typedef struct ViveYuvRegion {
    uint64_t width, height, chroma;
    int row_phase;
} ViveYuvRegion;

enum { VIVE_YUV_LOOKUP_BYTES = 2 * 256 * sizeof(uint64_t) + 1 };

#include "ordered_io.h"
#include "gbr_adapter.h"
#include "dither_adapter.h"

static int ff_vive_rgb_layout(const SwsInternal *c)
{
    switch (c->opts.dst_format) {
    case AV_PIX_FMT_RGB24: return 0;
    case AV_PIX_FMT_BGR24: return 1;
    case AV_PIX_FMT_RGBA:  return 4;
    case AV_PIX_FMT_BGRA:  return 5;
    case AV_PIX_FMT_ARGB: return 6;
    case AV_PIX_FMT_ABGR: return 7;
    case AV_PIX_FMT_RGB48BE: case AV_PIX_FMT_RGB48LE: return 8;
    case AV_PIX_FMT_BGR48BE: case AV_PIX_FMT_BGR48LE: return 9;
    default: return -1;
    }
}

static size_t ff_vive_rgb_table_size(const SwsInternal *c)
{
    size_t dither = ff_vive_dither_table_bytes(c);
    if (dither) return dither;
    size_t gbr = ff_vive_gbr_table_bytes(c);
    if (gbr) return gbr;
    const size_t entries = 1024 + 2 * YUVRGB_TABLE_LUMA_HEADROOM;
    return entries * (c->dstFormatBpp == 32 ? 3 * sizeof(uint32_t) : 1);
}

static size_t ff_vive_rgb_lookup_extra(const SwsInternal *c)
{
    if (ff_vive_gbr_table_bytes(c) ||
        (c->opts.dst_format != AV_PIX_FMT_MONOBLACK && ff_vive_dither_table_bytes(c)))
        return VIVE_YUV_LOOKUP_BYTES;
    return (c->opts.src_format == AV_PIX_FMT_YUV420P || c->opts.src_format == AV_PIX_FMT_YUV422P ||
            c->opts.src_format == AV_PIX_FMT_YUVA420P) &&
           ff_vive_rgb_layout(c) >= 0 ? VIVE_YUV_LOOKUP_BYTES : 0;
}

static bool ff_vive_prepare_yuv_lookup(SwsInternal *c)
{
    const size_t ptrs = 256 * sizeof(void *);
    uint8_t *table = c->yuvTable;
    return vive_sws_prepare_yuv_lookup((const uint8_t *)(c->table_rV + YUVRGB_TABLE_HEADROOM), ptrs,
                                       (const uint8_t *)(c->table_gU + YUVRGB_TABLE_HEADROOM), ptrs,
                                       (const uint8_t *)(c->table_gV + YUVRGB_TABLE_HEADROOM), 256 * sizeof(int),
                                       (const uint8_t *)(c->table_bU + YUVRGB_TABLE_HEADROOM), ptrs,
                                       table + ff_vive_rgb_table_size(c), VIVE_YUV_LOOKUP_BYTES,
                                       (uintptr_t)table, sizeof(void *) == 8, HAVE_BIGENDIAN);
}

#include "packed_order.h"
#include "nv_rgb_adapter.h"

/* FFmpeg selected this writer and prepared the current color tables. Their
 * coefficients can change between two public calls on the same context. */
static int ff_vive_packed_disjoint(SwsInternal *c, const uint8_t *const src[], const int ss[],
                                   int slice_y, uint8_t *const dst[], const int ds[], int kind,
                                   ViveYuvRegion r, int layout, int bpp, int sub, int has_alpha, int leading)
{
    const uint64_t width = r.width, height = r.height, chroma_rows = r.chroma;
    VivePlaneSpan y = vive_plane_span(height, ss[0], width);
    VivePlaneSpan u = vive_plane_span(chroma_rows, ss[1], width / 2);
    VivePlaneSpan v = vive_plane_span(chroma_rows, ss[2], width / 2);
    VivePlaneSpan d = vive_plane_span(height, ds[0], (size_t)width * bpp);
    uint8_t *dest = dst[0] + (ptrdiff_t)slice_y * ds[0];
    const size_t table_size = ff_vive_rgb_table_size(c);
    const uint8_t *table = c->yuvTable;
    if (kind == 0 && !has_alpha) {
        return vive_sws_yuv_lookup(src[0] + y.low, y.len, src[1] + u.low, u.len, src[2] + v.low, v.len,
                                   table, table_size, table + table_size, VIVE_YUV_LOOKUP_BYTES,
                                   dest + d.low, d.len, layout, sub, width, height, -y.low, -u.low, -v.low, -d.low,
                                   ss[0], ss[1], ss[2], ds[0]);
    }
    int cy, rv, bu, gu, gv, bias;
    if (kind == 1) {
        cy = c->yuv2rgb_y_coeff; rv = c->yuv2rgb_v2r_coeff; bu = c->yuv2rgb_u2b_coeff;
        gu = c->yuv2rgb_u2g_coeff; gv = c->yuv2rgb_v2g_coeff;
        bias = c->yuv2rgb_y_offset >> 6;
    } else {
        cy = (int16_t)c->yCoeff; rv = (int16_t)c->vrCoeff; bu = (int16_t)c->ubCoeff;
        gu = (int16_t)c->ugCoeff; gv = (int16_t)c->vgCoeff; bias = (int16_t)c->yOffset;
    }
    if (kind >= 4)
        return vive_sws_yuv_mixed(src[0] + y.low, y.len, src[1] + u.low, u.len, src[2] + v.low, v.len,
                                  table, table_size, table + table_size, VIVE_YUV_LOOKUP_BYTES, dest + d.low, d.len,
                                  layout, leading, kind, width, height, -y.low, -u.low, -v.low, -d.low,
                                  ss[0], ss[1], ss[2], ds[0], cy, rv, bu, gu, gv, bias, bpp);
    if (has_alpha || leading) {
        VivePlaneSpan a = has_alpha ? vive_plane_span(height, ss[3], width) : (VivePlaneSpan){0};
        return vive_sws_yuv_alpha(src[0] + y.low, y.len, src[1] + u.low, u.len, src[2] + v.low, v.len,
                                  has_alpha ? src[3] + a.low : NULL, a.len, table, table_size,
                                  table + table_size, VIVE_YUV_LOOKUP_BYTES, dest + d.low, d.len,
                                  (layout & 1) ? 5 : 4, leading, kind, sub, width, height,
                                  -y.low, -u.low, -v.low, -a.low, -d.low, ss[0], ss[1], ss[2], ss[3], ds[0],
                                  cy, rv, bu, gu, gv, bias);
    }
    return vive_sws_direct_rgb(src[0] + y.low, y.len, src[1] + u.low, u.len,
                               src[2] + v.low, v.len, dest + d.low, d.len,
                               layout, kind, sub, width, height, -y.low, -u.low, -v.low, -d.low,
                               ss[0], ss[1], ss[2], ds[0], cy, rv, bu, gu, gv, bias, bpp);
}

static int ff_vive_yuv_region(SwsInternal *c, const uint8_t *const src[], const int ss[],
                              int slice_y, uint8_t *const dst[], const int ds[], int kind, ViveYuvRegion r)
{
    if (c->opts.dst_format == AV_PIX_FMT_GBRP)
        return ff_vive_yuv_gbr(c, src, ss, slice_y, dst, ds, kind, r);
    if (c->opts.src_format == AV_PIX_FMT_NV12 || c->opts.src_format == AV_PIX_FMT_NV21)
        return ff_vive_yuv_nv_rgb(c, src, ss, slice_y, r.height, dst, ds, kind);
    if (ff_vive_dither_table_bytes(c))
        return ff_vive_yuv_dither(c, src, ss, slice_y, dst, ds, kind, r);
    const int sub = c->opts.src_format == AV_PIX_FMT_YUV422P;
    int layout = ff_vive_rgb_layout(c);
    int bpp = layout < 2 ? 3 : layout < 8 ? 4 : 6;
    int has_alpha = CONFIG_SWSCALE_ALPHA && c->opts.src_format == AV_PIX_FMT_YUVA420P && bpp == 4;
    int leading = layout == 6 || layout == 7;
    const uint64_t width = r.width, height = r.height;
    if (!sub && c->opts.src_format != AV_PIX_FMT_YUV420P && c->opts.src_format != AV_PIX_FMT_YUVA420P)
        return 0;
    if (layout < 0) return 0;
    if (!height || !width)
        return 1;
    int ordered = ff_vive_yuv_order(c, src, ss, slice_y, dst, ds, kind, r, layout, bpp, sub, has_alpha, 0, 0);
    if (ordered >= 0) return ordered;
    if (ff_vive_packed_disjoint(c, src, ss, slice_y, dst, ds, kind, r, layout, bpp, sub, has_alpha, leading))
        return 1;
    return ff_vive_yuv_order(c, src, ss, slice_y, dst, ds, kind, r, layout, bpp, sub, has_alpha, 0, 1);
}

#include "bounds_adapter.h"
