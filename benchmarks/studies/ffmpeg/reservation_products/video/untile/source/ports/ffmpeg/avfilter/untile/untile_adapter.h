/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_untile.h"
#define VIVE_PLANE_ROWS vive_untile_rows_within
#include "vive_filter_view.h"

bool ff_vive_untile_acquire(uint64_t handle, uint64_t last, uint64_t *raw)
{
    AVFilterContext *ctx = (void *)(uintptr_t)handle;
    UntileContext *s = ctx->priv;
    AVFrame *frame;
    if (last) {
        frame = s->frame;
        s->frame = NULL;
    } else {
        frame = av_frame_clone(s->frame);
    }
    *raw = (uintptr_t)frame;
    return frame != NULL;
}

/* Line sizes depend only on pixel format and the two widths. Always project
 * bounds and pointer locations from the actual returned AVFrame. */
static void untile_widths(UntileContext *s, const AVFrame *frame, int width,
                          unsigned p, int *input, int *tile)
{
    if (s->widths_format != frame->format || s->widths_input != frame->width || s->widths_tile != width) {
        s->widths_known = 0;
        s->widths_format = frame->format;
        s->widths_input = frame->width;
        s->widths_tile = width;
    }
    if (!(s->widths_known & (1U << p))) {
        s->input_bytes[p] = av_image_get_linesize(frame->format, frame->width, p);
        s->tile_bytes[p] = av_image_get_linesize(frame->format, width, p);
        s->widths_known |= 1U << p;
    }
    *input = s->input_bytes[p];
    *tile = s->tile_bytes[p];
}

bool ff_vive_untile_plane(uint64_t handle, uint64_t raw, uint64_t p, uint64_t x, uint64_t y)
{
    AVFilterContext *ctx = (void *)(uintptr_t)handle;
    UntileContext *s = ctx->priv;
    const AVFilterLink *out = ctx->outputs[0];
    AVFrame *frame = (void *)(uintptr_t)raw;
    if (!frame->data[p])
        return p != 0;
    const int shift = p == 1 || p == 2 ? s->desc->log2_chroma_h : 0;
    const int rows = AV_CEIL_RSHIFT(frame->height, shift);
    int full_width, tile_width;
    untile_widths(s, frame, out->w, p, &full_width, &tile_width);
    VivePlaneView view;
    if (full_width < 0 || tile_width <= 0 ||
        !ff_vive_project_plane(&view, frame, p, full_width, rows, false))
        return false;
    const size_t pitch = view.stride < 0 ? -(int64_t)view.stride : view.stride;
    const size_t size = (view.rows - 1) * pitch + view.width;
    uint64_t offset;
    if (!vive_untile_window((uintptr_t)view.top - view.low, size, (int64_t)view.stride,
                            y, x * s->max_step[p], tile_width, AV_CEIL_RSHIFT(out->h, shift), &offset))
        return false;
    frame->data[p] = (uint8_t *)(view.low + offset);
    return true;
}

bool ff_vive_untile_release(uint64_t raw)
{
    AVFrame *frame = (void *)(uintptr_t)raw;
    av_frame_free(&frame);
    return true;
}

bool ff_vive_untile_submit(uint64_t handle, uint64_t raw, uint64_t next, uint64_t stamp,
                           uint64_t future, uint64_t *status)
{
    AVFilterContext *ctx = (void *)(uintptr_t)handle;
    UntileContext *s = ctx->priv;
    AVFilterLink *out = ctx->outputs[0];
    AVFrame *frame = (void *)(uintptr_t)raw;
    frame->width = out->w;
    frame->height = out->h;
    frame->pts = stamp;
    s->pts = future;
    s->current = next;
    *status = (int64_t)ff_filter_frame(out, frame);
    return true;
}
