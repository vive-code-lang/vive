/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_ER_PIXELS_ADAPTER_H
#define VIVE_FFMPEG_ER_PIXELS_ADAPTER_H
#include "pixels_api.h"

typedef struct ERPixelSpan {
    uint8_t *data;
    size_t size, origin;
} ERPixelSpan;

/* A descending plane also starts at logical row zero in FFmpeg. */
static ERPixelSpan er_pixel_span(uint8_t *first, size_t width_bytes, int height, ptrdiff_t pitch)
{
    if (!height || !width_bytes)
        return (ERPixelSpan){first, 0, 0};
    ptrdiff_t last = (height - 1) * pitch;
    ptrdiff_t low = FFMIN(last, 0);
    return (ERPixelSpan){first + low, FFMAX(last, 0) - low + width_bytes, -low};
}

static size_t er_map_count(int w, int h, ptrdiff_t stride, int luma)
{
    return w && h ? ((h - 1) >> luma) * stride + ((w - 1) >> luma) + 1 : 0;
}

static void put_dc(ERContext *s, uint8_t *y, uint8_t *cb, uint8_t *cr, int mb_x, int mb_y)
{
    uint8_t *const dest[] = {y, cb, cr};
    for (int p = 0; p < (cr ? 3 : 1); p++) {
        int luma = p == 0;
        int side = 8 << luma;
        ptrdiff_t dc_stride = luma ? s->b8_stride : s->mb_stride;
        ptrdiff_t pitch = s->cur_pic.f->linesize[p];
        ERPixelSpan dst = er_pixel_span(dest[p], side, side, pitch);
        size_t cells = er_map_count(s->mb_width << luma, s->mb_height << luma, dc_stride, 0);
        vive_er_put_dc_plane((const uint8_t *)s->dc_val[p], 2 * cells, dst.data, dst.size,
                             dst.origin, pitch, dc_stride, mb_x, mb_y, luma, HAVE_BIGENDIAN);
    }
}

static void filter181(int16_t *data, int w, int h, ptrdiff_t stride)
{
    ptrdiff_t pitch = stride * (ptrdiff_t)sizeof(*data);
    ERPixelSpan dc = er_pixel_span((uint8_t *)data, w * sizeof(*data), h, pitch);
    vive_er_filter181(dc.data, dc.size, dc.origin, pitch, w, h, HAVE_BIGENDIAN);
}

static void guess_dc(ERContext *s, int16_t *dc, int w, int h, ptrdiff_t stride, int luma)
{
    int16_t (*colors)[4] = av_malloc_array(stride, h * sizeof(*colors));
    uint32_t (*distances)[4] = av_malloc_array(stride, h * sizeof(*distances));
    if (!colors || !distances) {
        av_log(s->avctx, AV_LOG_ERROR, "guess_dc() is out of memory\n");
    } else {
        size_t cells = er_map_count(w, h, stride, 0);
        size_t mbs = er_map_count(w, h, s->mb_stride, luma);
        vive_er_guess_dc((uint8_t *)dc, cells * sizeof(*dc), s->error_status_table, mbs,
                         (const uint8_t *)s->cur_pic.mb_type, mbs * sizeof(*s->cur_pic.mb_type),
                         (uint8_t *)colors, cells * sizeof(*colors),
                         (uint8_t *)distances, cells * sizeof(*distances),
                         w, h, stride, s->mb_stride, luma, HAVE_BIGENDIAN);
    }
    av_freep(&colors);
    av_freep(&distances);
}

static void er_filter_boundary(ERContext *s, uint8_t *ptr, int w, int h,
                               ptrdiff_t stride, int luma, int vertical)
{
    ptrdiff_t step, mv_stride;
    set_mv_strides(s, &step, &mv_stride);
    ERPixelSpan plane = er_pixel_span(ptr, (size_t)w * 8, h * 8, stride);
    size_t mbs = er_map_count(w, h, s->mb_stride, luma);
    size_t mv_count = w && h && s->cur_pic.motion_val[0]
                    ? ((h - 1) * mv_stride + w - 1) * (step >> luma) + 1 : 0;
    vive_er_block_filter(plane.data, plane.size, s->error_status_table, mbs,
                         (const uint8_t *)s->cur_pic.mb_type, mbs * sizeof(*s->cur_pic.mb_type),
                         (const uint8_t *)s->cur_pic.motion_val[0],
                         mv_count * sizeof(*s->cur_pic.motion_val[0]),
                         plane.origin, stride, w, h, s->mb_stride, step, mv_stride,
                         luma, vertical, HAVE_BIGENDIAN);
}

static void h_block_filter(ERContext *s, uint8_t *dst, int w, int h, ptrdiff_t stride, int luma)
{
    er_filter_boundary(s, dst, w, h, stride, luma, 0);
}

static void v_block_filter(ERContext *s, uint8_t *dst, int w, int h, ptrdiff_t stride, int luma)
{
    er_filter_boundary(s, dst, w, h, stride, luma, 1);
}
#endif
