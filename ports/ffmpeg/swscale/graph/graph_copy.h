/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_GRAPH_COPY_H
#define VIVE_GRAPH_COPY_H
#include "libavutil/imgutils.h"
#include "graph_planes.h"
#include "swscale_avframe_span.h"

static size_t vive_graph_available_row(const SwsFrame *f, int plane, const uint8_t *row,
                                        int height, size_t visible, size_t desired)
{
    if (desired <= visible) return desired;
    int pitch = f->linesize[plane];
    if (f->avframe && f->avframe->linesize[plane])
        desired = FFMIN(desired, sws_graph_pitch(f->avframe->linesize[plane]));
    uintptr_t base = (uintptr_t)f->data[plane], p = (uintptr_t)row;
    uintptr_t end = base + FFMAX((ptrdiff_t)(height - 1) * pitch, 0) + visible;
    VivePlaneSpan guaranteed = {0, FFMIN(desired, end - p)};
    return vive_frame_plane_span(f->avframe, plane, row, guaranteed, (VivePlaneSpan){0, desired}).len;
}

static inline size_t vive_graph_plane_pitch(const SwsFrame *f, int p, int rows, size_t visible)
{
    size_t width = sws_graph_pitch(f->linesize[p]);
    if (f->avframe) width = FFMIN(width, sws_graph_pitch(f->avframe->linesize[p]));
    if (width <= visible) return width;
    VivePlaneSpan span = vive_plane_span(rows, f->linesize[p], width);
    uintptr_t start = (uintptr_t)f->data[p] + span.low;
    for (int n = 0; n < 4 && f->data[n]; n++) {
        if (n == p) continue;
        bool palette = n == 1 && (av_pix_fmt_desc_get(f->format)->flags & AV_PIX_FMT_FLAG_PAL);
        int bytes = palette ? AVPALETTE_SIZE : av_image_get_linesize(f->format, f->width, n);
        int h = palette ? 1 : AV_CEIL_RSHIFT(f->height, ff_fmt_vshift(f->format, n));
        VivePlaneSpan other = vive_plane_span(h, f->linesize[n], bytes);
        uintptr_t base = (uintptr_t)f->data[n] + other.low;
        if (base < start + span.len && start < base + other.len) return visible;
    }
    return width;
}

static inline void vive_graph_copy_rows(const SwsFrame *out, const SwsFrame *in, int dp, int sp,
                                        int first, int rows, int height, int visible, size_t requested)
{
    if (!rows) return;
    int ss = in->linesize[sp], ds = out->linesize[dp];
    const uint8_t *src = in->data[sp] + (ptrdiff_t)first * ss;
    uint8_t *dst = out->data[dp] + (ptrdiff_t)first * ds;
    if (src == dst && ss == ds) return;
    size_t width = FFMIN(requested, vive_graph_plane_pitch(in, sp, height, visible));
    width = FFMIN(width, vive_graph_plane_pitch(out, dp, height, visible));
    ptrdiff_t s = (ptrdiff_t)(rows - 1) * ss, d = (ptrdiff_t)(rows - 1) * ds;
    size_t head = FFMIN(vive_graph_available_row(in, sp, src, height, visible, width),
                        vive_graph_available_row(out, dp, dst, height, visible, width));
    size_t tail = FFMIN(vive_graph_available_row(in, sp, src + s, height, visible, width),
                        vive_graph_available_row(out, dp, dst + d, height, visible, width));
    if (head == width && tail == width) {
        sws_graph_transfer(src, ss, dst, ds, width, rows, 0);
    } else {
        ptrdiff_t lo = FFMIN(s, 0), out_lo = FFMIN(d, 0);
        size_t source = (s < 0 ? -s : s) + (s < 0 ? head : tail);
        size_t target = (d < 0 ? -d : d) + (d < 0 ? head : tail);
        av_assert0(vive_sws_graph_copy_span(src + lo, source, dst + out_lo, target,
                                            -lo, ss, -out_lo, ds, rows, head, width, tail));
    }
}
#endif
