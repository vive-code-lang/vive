/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SWSCALE_OUTPUT_ROWS_H
#define VIVE_SWSCALE_OUTPUT_ROWS_H
#include "libavutil/imgutils.h"

typedef struct SwsoPlane {
    uintptr_t first, end;
} SwsoPlane;

typedef struct SwsoOutput {
    SwsoPlane plane[4];
} SwsoOutput;

/* The public planar callback ABI has no context argument. Its writable
 * window is borrowed for the synchronous call to ff_swscale on this thread.
 * An independently invoked private callback already carries its full row. */
extern _Thread_local const SwsoOutput *ff_vive_sws_output_window;

static inline uint8_t *swso_power_store_origin(uint8_t *dst)
{
    uintptr_t row = (uintptr_t)dst, aligned = row & ~(uintptr_t)15;
    if (ff_vive_sws_output_window)
        for (int p = 0; p < 4; p++) {
            SwsoPlane range = ff_vive_sws_output_window->plane[p];
            if (row >= range.first && row < range.end && aligned < range.first)
                return dst;
        }
    return (uint8_t *)aligned;
}

static inline size_t swso_row_pixels(const uint8_t *dst, size_t requested, size_t bytes)
{
    const SwsoOutput *out = ff_vive_sws_output_window;
    const uintptr_t row = (uintptr_t)dst;
    if (out)
        for (int p = 0; p < 4; p++)
            if (row >= out->plane[p].first && row < out->plane[p].end)
                return FFMIN(requested, (out->plane[p].end - row) / bytes);
    return requested;
}

static inline void swso_output_rows(SwsoOutput *out, const SwsInternal *c, uint8_t *const planes[],
                                    const int stride[], int height)
{
    const AVFrame *frame = ff_vive_sws_frame(c, 1);
    const enum AVPixelFormat fmt = c->opts.dst_format;
    const AVPixFmtDescriptor *desc = av_pix_fmt_desc_get(fmt);
    for (int p = 0; p < av_pix_fmt_count_planes(fmt); p++) {
        if (!planes[p]) continue;
        const int sub = p == 1 || p == 2 ? desc->log2_chroma_h : 0;
        const int rows = AV_CEIL_RSHIFT(height, sub);
        const size_t active = av_image_get_linesize(fmt, c->opts.dst_w, p);
        uintptr_t first = (uintptr_t)planes[p];
        uintptr_t last = first + (uintptr_t)((ptrdiff_t)(rows - 1) * stride[p]);
        SwsoPlane range = { FFMIN(first, last), FFMAX(first, last) + active };
        AVBufferRef *ref = frame && frame->buf[0] ? av_frame_get_plane_buffer(frame, p) : NULL;
        if (ref && range.first >= (uintptr_t)ref->data && range.end <= (uintptr_t)ref->data + ref->size)
            range = (SwsoPlane){ (uintptr_t)ref->data, (uintptr_t)ref->data + ref->size };
        out->plane[p] = range;
    }
}
#endif
