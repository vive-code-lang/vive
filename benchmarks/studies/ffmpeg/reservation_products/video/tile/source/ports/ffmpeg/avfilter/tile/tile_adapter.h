/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_tile.h"

static int ff_vive_tile_init(AVFilterContext *ctx)
{
    TileContext *s = ctx->priv;
    uint64_t frames, keep, start, warnings, problem;
    if (!vive_tile_options(s->w, s->h, s->nb_frames, s->margin, s->padding, s->overlap, s->init_padding,
                           &frames, &keep, &start, &warnings, &problem))
        return AVERROR(EINVAL);
    switch (problem) {
    case 1:
        av_log(ctx, AV_LOG_ERROR, "Tile size %ux%u is insane.\n", s->w, s->h);
        return AVERROR(EINVAL);
    case 2:
        av_log(ctx, AV_LOG_ERROR, "Combination of Tile size %ux%u, padding %d and margin %d overflows.\n",
               s->w, s->h, s->padding, s->margin);
        return AVERROR(EINVAL);
    case 3:
        av_log(ctx, AV_LOG_ERROR, "nb_frames must be less than or equal to %dx%d=%d\n", s->w, s->h, s->w*s->h);
        return AVERROR(EINVAL);
    }
    if (warnings & 1)
        av_log(ctx, AV_LOG_WARNING, "overlap must be less than %d\n", (int)frames);
    if (warnings & 2)
        av_log(ctx, AV_LOG_WARNING, "init_padding must be less than %d\n", (int)frames);
    s->nb_frames = frames;
    s->overlap = keep;
    s->current = start;
    return 0;
}

static int ff_vive_tile_size(AVFilterContext *ctx, AVFilterLink *out)
{
    TileContext *s = ctx->priv;
    AVFilterLink *in = ctx->inputs[0];
    uint64_t width, height;
    if (!vive_tile_axis(in->w, s->w, s->margin, s->padding, &width)) {
        av_log(ctx, AV_LOG_ERROR, "Total width %ux%u is too much.\n", s->w, in->w);
        return AVERROR(EINVAL);
    }
    if (!vive_tile_axis(in->h, s->h, s->margin, s->padding, &height)) {
        av_log(ctx, AV_LOG_ERROR, "Total height %ux%u is too much.\n", s->h, in->h);
        return AVERROR(EINVAL);
    }
    out->w = width;
    out->h = height;
    return 0;
}

#define VIVE_PLANE_ROWS vive_tile_rows_within
#include "vive_filter_view.h"

bool ff_vive_tile_prepare(uint64_t job, uint64_t input, uint64_t *fresh, uint64_t *previous)
{
    AVFilterContext *ctx = (void *)(uintptr_t)job;
    TileContext *s = ctx->priv;
    AVFilterLink *out = ctx->outputs[0];
    AVFrame *frame = (void *)(uintptr_t)input;
    *fresh = !s->out_ref;
    *previous = (uintptr_t)s->prev_out_ref;
    if (*fresh) {
        s->out_ref = ff_get_video_buffer(out, out->w, out->h);
        if (!s->out_ref)
            return false;
        av_frame_copy_props(s->out_ref, frame);
        s->out_ref->width = out->w;
        s->out_ref->height = out->h;
    }
    return true;
}

static void tile_position(AVFilterContext *ctx, uint64_t index, uint64_t *x, uint64_t *y)
{
    TileContext *s = ctx->priv;
    AVFilterLink *in = ctx->inputs[0];
    vive_tile_position(index, s->w, in->w, in->h, s->margin, s->padding, x, y);
}


typedef struct TileViews {
    AVFilterContext *ctx;
    VivePlaneView out[4], in[4], prev[4];
} TileViews;

static bool tile_planes(const TileContext *s, VivePlaneView *views, const AVFrame *frame,
                        int w, int h, bool write)
{
    for (unsigned p = 0; p < s->draw.nb_planes; p++) {
        const size_t width = (size_t)AV_CEIL_RSHIFT(w, s->draw.hsub[p]) * s->draw.pixelstep[p];
        const size_t rows = AV_CEIL_RSHIFT(h, s->draw.vsub[p]);
        if (!ff_vive_project_plane(views+p, frame, p, width, rows, write))
            return false;
    }
    return true;
}

bool ff_vive_tile_region(uint64_t job, uint64_t kind, uint64_t index, uint64_t p,
                         uint64_t *low, uint64_t *width, uint64_t *rows, uint64_t *pitch)
{
    const TileViews *views = (void *)(uintptr_t)job;
    AVFilterContext *ctx = views->ctx;
    const TileContext *s = ctx->priv;
    const VivePlaneView *v = (kind < 2 ? views->out : kind == 2 ? views->in : views->prev) + p;
    *pitch = v->stride < 0 ? -(int64_t)v->stride : v->stride;
    if (kind == 0 || kind == 2) {
        *low = v->low;
        *width = v->width;
        *rows = v->rows;
    } else {
        uint64_t x, y;
        tile_position(ctx, index, &x, &y);
        x = (x >> s->draw.hsub[p]) * s->draw.pixelstep[p];
        y >>= s->draw.vsub[p];
        *width = views->in[p].width;
        *rows = views->in[p].rows;
        if (x + *width > v->width || y + *rows > v->rows)
            return false;
        if (v->stride < 0)
            y = v->rows - y - *rows;
        *low = v->low + y * *pitch + x;
    }
    return true;
}

static uintptr_t tile_end(const VivePlaneView *p)
{
    uint64_t pitch = p->stride < 0 ? -(int64_t)p->stride : p->stride;
    return p->low + (p->rows - 1) * pitch + p->width;
}

bool ff_vive_tile_views(uint64_t job, uint64_t input, uint64_t whole)
{
    AVFilterContext *ctx = (void *)(uintptr_t)job;
    TileContext *s = ctx->priv;
    AVFilterLink *in = ctx->inputs[0], *out = ctx->outputs[0];
    TileViews v = { .ctx = ctx };
    if (!tile_planes(s, v.out, s->out_ref, out->w, out->h, true) ||
        !tile_planes(s, v.in, (AVFrame *)(uintptr_t)input, in->w, in->h, false) ||
        (s->prev_out_ref && !tile_planes(s, v.prev, s->prev_out_ref, out->w, out->h, false)))
        return false;

    uintptr_t first = v.out[0].low, last = 0;
    for (unsigned p = 0; p < s->draw.nb_planes; p++) {
        if (v.out[p].low < last)
            goto compare;
        last = tile_end(v.out+p);
    }
    for (unsigned p = 0; p < s->draw.nb_planes; p++) {
        if (v.in[p].low < last && first < tile_end(v.in+p))
            goto compare;
        if (s->prev_out_ref && v.prev[p].low < last && first < tile_end(v.prev+p))
            goto compare;
    }
    return true;
compare:
    return vive_tile_access((uintptr_t)&v, s->current, s->nb_frames,
                            s->prev_out_ref ? s->overlap : 0, whole, s->draw.nb_planes);
}

bool ff_vive_tile_fill(uint64_t job, uint64_t whole, uint64_t index)
{
    AVFilterContext *ctx = (void *)(uintptr_t)job;
    TileContext *s = ctx->priv;
    AVFilterLink *box = whole ? ctx->outputs[0] : ctx->inputs[0];
    uint64_t x = 0, y = 0;
    if (!whole)
        tile_position(ctx, index, &x, &y);
    ff_fill_rectangle(&s->draw, &s->blank, s->out_ref->data, s->out_ref->linesize, x, y, box->w, box->h);
    return true;
}

bool ff_vive_tile_copy(uint64_t job, uint64_t raw, uint64_t previous, uint64_t source, uint64_t dest)
{
    AVFilterContext *ctx = (void *)(uintptr_t)job;
    TileContext *s = ctx->priv;
    AVFilterLink *in = ctx->inputs[0];
    AVFrame *frame = (void *)(uintptr_t)raw;
    uint64_t x = 0, y = 0, dx, dy;
    if (previous)
        tile_position(ctx, source, &x, &y);
    tile_position(ctx, dest, &dx, &dy);
    ff_copy_rectangle2(&s->draw, s->out_ref->data, s->out_ref->linesize, frame->data, frame->linesize,
                       dx, dy, x, y, in->w, in->h);
    return true;
}

bool ff_vive_tile_advance(uint64_t job, uint64_t next)
{
    AVFilterContext *ctx = (void *)(uintptr_t)job;
    TileContext *s = ctx->priv;
    s->current = next;
    s->init_padding = 0;
    return true;
}

bool ff_vive_tile_take(uint64_t job, uint64_t previous, uint64_t *raw)
{
    AVFilterContext *ctx = (void *)(uintptr_t)job;
    TileContext *s = ctx->priv;
    AVFrame **slot = previous ? &s->prev_out_ref : &s->out_ref;
    *raw = (uintptr_t)*slot;
    *slot = NULL;
    return *raw != 0;
}

bool ff_vive_tile_release(uint64_t raw)
{
    AVFrame *frame = (void *)(uintptr_t)raw;
    av_frame_free(&frame);
    return true;
}

bool ff_vive_tile_submit(uint64_t job, uint64_t raw, uint64_t keep, uint64_t *status)
{
    AVFilterContext *ctx = (void *)(uintptr_t)job;
    TileContext *s = ctx->priv;
    AVFrame *frame = (void *)(uintptr_t)raw;
    s->current = keep;
    s->init_padding = 0;
    if (keep) {
        av_frame_free(&s->prev_out_ref);
        s->prev_out_ref = av_frame_clone(frame);
    }
    *status = (int64_t)ff_filter_frame(ctx->outputs[0], frame);
    return true;
}
