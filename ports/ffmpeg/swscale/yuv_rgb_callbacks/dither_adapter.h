/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SWSCALE_DITHER_ADAPTER_H
#define VIVE_SWSCALE_DITHER_ADAPTER_H
#include "vive_swscale_dither.h"
#include "vive_swscale_yuv_rgb.h"
#include "swscale_plane_span.h"

bool vive_sws_yuv_dither_order(uint64_t job, const uint8_t *table, size_t table_bytes,
    const uint8_t *entries, size_t entry_bytes, uint64_t depth, uint64_t kind, uint64_t sub,
    uint64_t width, uint64_t height, uint64_t slice_y, uint64_t phase, uint64_t cy, uint64_t rv,
    uint64_t bu, uint64_t gu, uint64_t gv, uint64_t bias);
bool vive_sws_yuv_mono_order(uint64_t job, const uint8_t *table, size_t table_bytes,
    uint64_t neutral, uint64_t width, uint64_t height, uint64_t slice_y, uint64_t start,
    uint64_t stride, uint64_t extent);

/* The 4-bit byte formats use the same four-bit color entries as packed
 * nibbles, but each destination component occupies its own byte. */
static int ff_vive_dither_depth(const SwsInternal *c)
{
    switch (c->opts.dst_format) {
    case AV_PIX_FMT_MONOBLACK: return 1;
    case AV_PIX_FMT_RGB4: case AV_PIX_FMT_BGR4: return 4;
    case AV_PIX_FMT_RGB4_BYTE: case AV_PIX_FMT_BGR4_BYTE: return 132;
    case AV_PIX_FMT_RGB8: case AV_PIX_FMT_BGR8: return 8;
    case AV_PIX_FMT_RGB444LE: case AV_PIX_FMT_RGB444BE:
    case AV_PIX_FMT_BGR444LE: case AV_PIX_FMT_BGR444BE: return 12;
    case AV_PIX_FMT_RGB555LE: case AV_PIX_FMT_RGB555BE:
    case AV_PIX_FMT_BGR555LE: case AV_PIX_FMT_BGR555BE: return 15;
    case AV_PIX_FMT_RGB565LE: case AV_PIX_FMT_RGB565BE:
    case AV_PIX_FMT_BGR565LE: case AV_PIX_FMT_BGR565BE: return 16;
    default: return 0;
    }
}

static size_t ff_vive_dither_table_bytes(const SwsInternal *c)
{
    const int depth = ff_vive_dither_depth(c);
    const size_t plane = 1024 + 2 * YUVRGB_TABLE_LUMA_HEADROOM;
    if (!depth) return 0;
    if (depth == 1) return plane;
    return plane * (depth >= 12 && depth <= 16 ? 6 : 3);
}

static int ff_vive_yuv_dither(SwsInternal *c, const uint8_t *const src[], const int ss[],
                              int slice_y, uint8_t *const dst[], const int ds[], int kind, ViveYuvRegion r)
{
    const int depth = ff_vive_dither_depth(c);
    const int sub = c->opts.src_format == AV_PIX_FMT_YUV422P;
    if (!depth || (!sub && c->opts.src_format != AV_PIX_FMT_YUV420P && c->opts.src_format != AV_PIX_FMT_YUVA420P))
        return 0;
    if (kind != 0 && (kind != 3 || (c->opts.dst_format != AV_PIX_FMT_RGB565 && c->opts.dst_format != AV_PIX_FMT_RGB555)))
        return 0;
    if (!r.height) return 1;
    const int w = c->opts.dst_w;
    const size_t table_bytes = ff_vive_dither_table_bytes(c);
    const uint8_t *table = c->yuvTable;
    uint8_t *out = dst[0] + (ptrdiff_t)slice_y * ds[0];
    if (depth == 1) {
        const int height = r.height;
        VivePlaneSpan declared = vive_plane_span(height, ss[0], w);
        declared.len += 16;
        VivePlaneSpan wanted = vive_plane_span(height, ss[0], (w + 1) & ~1);
        VivePlaneSpan y = vive_frame_plane_span(ff_vive_sws_frame(c, 0), 0, src[0], declared, wanted);
        VivePlaneSpan d = vive_plane_span(height, ds[0], (w + 7) >> 3);
        const int neutral = 128 + YUVRGB_TABLE_HEADROOM;
        const uint8_t *green = c->table_gU[neutral] + c->table_gV[neutral];
        ViveYuvAccess io = {0};
        vive_yuv_input(&io, 0, src[0], ss[0], height, (w + 1) & ~1);
        io.input[0].first = (uintptr_t)src[0] + y.low;
        io.input[0].extent = y.len;
        vive_yuv_output(&io, 0, out, ds[0], height, (w + 7) >> 3);
        if (vive_yuv_overlaps(&io))
            return vive_sws_yuv_mono_order((uintptr_t)&io, table, table_bytes, green - table,
                                            w, height, slice_y, -y.low, ss[0], y.len);
        return vive_sws_yuv_mono(src[0] + y.low, y.len, table, table_bytes, out + d.low, d.len,
                                 w, height, slice_y, -y.low, -d.low, ss[0], ds[0], green - table);
    }
    const uint64_t width = r.width, height = r.height, chroma_rows = r.chroma;
    if (!width) return 1;
    size_t row_bytes = depth == 4 ? width / 2 : depth == 8 || depth == 132 ? width : width * 2;
    VivePlaneSpan y = vive_plane_span(height, ss[0], width);
    VivePlaneSpan u = vive_plane_span(chroma_rows, ss[1], width / 2);
    VivePlaneSpan v = vive_plane_span(chroma_rows, ss[2], width / 2);
    VivePlaneSpan d = vive_plane_span(height, ds[0], row_bytes);
    ViveYuvAccess io = {0};
    vive_yuv_input(&io, 0, src[0], ss[0], height, width);
    vive_yuv_input(&io, 1, src[1], ss[1], chroma_rows, width / 2);
    vive_yuv_input(&io, 2, src[2], ss[2], chroma_rows, width / 2);
    vive_yuv_output(&io, 0, out, ds[0], height, row_bytes);
    if (!vive_yuv_overlaps(&io)) {
        if (kind == 3)
            return vive_sws_yuv_dither16(src[0]+y.low,y.len, src[1]+u.low,u.len, src[2]+v.low,v.len,
                out+d.low,d.len, depth,sub,width,height,r.row_phase,-y.low,-u.low,-v.low,-d.low,
                ss[0],ss[1],ss[2],ds[0], (int16_t)c->yCoeff,(int16_t)c->vrCoeff,
                (int16_t)c->ubCoeff,(int16_t)c->ugCoeff,(int16_t)c->vgCoeff,(int16_t)c->yOffset);
        if (vive_sws_yuv_dither(src[0]+y.low,y.len, src[1]+u.low,u.len, src[2]+v.low,v.len,
                table,table_bytes,table+table_bytes,VIVE_YUV_LOOKUP_BYTES, out+d.low,d.len,
                depth,sub,width,height,slice_y,-y.low,-u.low,-v.low,-d.low, ss[0],ss[1],ss[2],ds[0]))
            return 1;
    }
    return vive_sws_yuv_dither_order((uintptr_t)&io, table, table_bytes, table + table_bytes,
        VIVE_YUV_LOOKUP_BYTES, depth, kind, sub, width, height, slice_y, r.row_phase,
        (int16_t)c->yCoeff, (int16_t)c->vrCoeff, (int16_t)c->ubCoeff, (int16_t)c->ugCoeff,
        (int16_t)c->vgCoeff, (int16_t)c->yOffset);
}

#endif
