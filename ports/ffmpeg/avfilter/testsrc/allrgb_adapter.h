/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_ALLRGB_ADAPTER_H
#define VIVE_ALLRGB_ADAPTER_H
#include "vive_allrgb_format.h"

static AVFilterContext *allrgb_context(uint64_t raw) { return (AVFilterContext *)(uintptr_t)raw; }
static AVFrame *allrgb_frame(uint64_t raw) { return (AVFrame *)(uintptr_t)raw; }

bool ff_vive_allrgb_start(uint64_t raw, uint64_t w, uint64_t h, uint64_t once, uint64_t num, uint64_t den,
                         uint64_t pts, uint64_t count)
{
    AVFilterContext *ctx = allrgb_context(raw);
    TestSourceContext *s = ctx->priv;
    s->w = w; s->h = h; s->draw_once = once; s->fill_picture_fn = allrgb_fill_picture;
    s->time_base = (AVRational){ num, den }; s->pts = pts; s->nb_frame = count;
    av_log(ctx, AV_LOG_VERBOSE, "size:%dx%d rate:%d/%d duration:%f sar:%d/%d\n",
           s->w, s->h, s->frame_rate.num, s->frame_rate.den,
           s->duration < 0 ? -1 : (double)s->duration/1000000, s->sar.num, s->sar.den);
    return true;
}

bool ff_vive_allrgb_map(uint64_t raw)
{
    AVFilterLink *link = (AVFilterLink *)(uintptr_t)raw;
    TestSourceContext *s = link->src->priv;
    ff_fill_rgba_map(s->rgba_map, link->format);
    return true;
}

bool ff_vive_allrgb_configured(uint64_t raw, uint64_t w, uint64_t h)
{
    AVFilterLink *link = (AVFilterLink *)(uintptr_t)raw;
    TestSourceContext *s = link->src->priv;
    link->w = w; link->h = h; link->sample_aspect_ratio = s->sar;
    ff_filter_link(link)->frame_rate = s->frame_rate;
    link->time_base = s->time_base;
    return true;
}

bool ff_vive_allrgb_wanted(uint64_t raw, uint64_t *yes)
{
    *yes = ff_outlink_frame_wanted(allrgb_context(raw)->outputs[0]);
    return true;
}

bool ff_vive_allrgb_end(uint64_t raw, uint64_t status, uint64_t pts)
{
    ff_outlink_set_status(allrgb_context(raw)->outputs[0], (int)status, (int64_t)pts);
    return true;
}

bool ff_vive_allrgb_drop_cache(uint64_t raw)
{
    TestSourceContext *s = allrgb_context(raw)->priv;
    av_frame_free(&s->picref);
    return true;
}

bool ff_vive_allrgb_drop_lut(uint64_t raw)
{
    TestSourceContext *s = allrgb_context(raw)->priv;
    av_freep(&s->lut);
    return true;
}

bool ff_vive_allrgb_reset(uint64_t raw)
{
    TestSourceContext *s = allrgb_context(raw)->priv;
    s->draw_once_reset = 0;
    return true;
}

bool ff_vive_allrgb_get_frame(uint64_t raw, uint64_t *out)
{
    AVFilterContext *ctx = allrgb_context(raw);
    TestSourceContext *s = ctx->priv;
    AVFrame *frame = ff_get_video_buffer(ctx->outputs[0], s->w, s->h);
    *out = (uintptr_t)frame;
    return frame != NULL;
}

bool ff_vive_allrgb_store_cache(uint64_t raw, uint64_t frame)
{
    TestSourceContext *s = allrgb_context(raw)->priv;
    s->picref = allrgb_frame(frame);
    return true;
}

bool ff_vive_allrgb_clone(uint64_t raw, uint64_t *out)
{
    AVFrame *frame = av_frame_clone(allrgb_frame(raw));
    *out = (uintptr_t)frame;
    return frame != NULL;
}

bool ff_vive_allrgb_free(uint64_t raw)
{
    AVFrame *frame = allrgb_frame(raw);
    av_frame_free(&frame);
    return true;
}

bool ff_vive_allrgb_fill(uint64_t raw, uint64_t frame)
{
    AVFilterContext *ctx = allrgb_context(raw);
    TestSourceContext *s = ctx->priv;
    s->fill_picture_fn(ctx, allrgb_frame(frame));
    return true;
}

bool ff_vive_allrgb_row_at(uint64_t raw, uint64_t y, uint64_t bytes)
{
    AVFrame *frame = allrgb_frame(raw);
    uint8_t *row = frame->data[0] + (ptrdiff_t)y * frame->linesize[0];
    return vive_allrgb_row(row, bytes, y);
}

bool ff_vive_allrgb_flags(uint64_t raw, uint64_t *value)
{
    *value = (unsigned)allrgb_frame(raw)->flags;
    return true;
}

bool ff_vive_allrgb_stamp(uint64_t raw, uint64_t handle, uint64_t pts, uint64_t length,
                         uint64_t flags, uint64_t picture)
{
    TestSourceContext *s = allrgb_context(raw)->priv;
    AVFrame *frame = allrgb_frame(handle);
    frame->pts = pts; frame->duration = length; frame->flags = flags;
    frame->pict_type = picture; frame->sample_aspect_ratio = s->sar;
    return true;
}

bool ff_vive_allrgb_advance(uint64_t raw, uint64_t pts, uint64_t count)
{
    TestSourceContext *s = allrgb_context(raw)->priv;
    s->pts = pts; s->nb_frame = count;
    return true;
}

/* Preserve the original signed operation at its sole unrepresentable endpoint,
 * including the fatal signed-overflow behavior when enabled in this TU. */
bool ff_vive_allrgb_advance_limit(uint64_t raw, uint64_t count)
{
    TestSourceContext *s = allrgb_context(raw)->priv;
    s->pts++;
    s->nb_frame = count;
    return true;
}

bool ff_vive_allrgb_send(uint64_t raw, uint64_t frame, uint64_t *status)
{
    *status = (int64_t)ff_filter_frame(allrgb_context(raw)->outputs[0], allrgb_frame(frame));
    return true;
}

static av_cold int allrgb_init(AVFilterContext *ctx)
{
    TestSourceContext *s = ctx->priv;
    return vive_allrgb_init((uintptr_t)ctx, s->frame_rate.num, s->frame_rate.den) ? 0 : AVERROR_BUG;
}

static int allrgb_config_props(AVFilterLink *link)
{
    TestSourceContext *s = link->src->priv;
    return vive_allrgb_config((uintptr_t)link, s->w, s->h) ? 0 : AVERROR_BUG;
}

static int allrgb_activate(AVFilterContext *ctx)
{
    TestSourceContext *s = ctx->priv;
    uint64_t result;
    return vive_allrgb_activate((uintptr_t)ctx, s->pts, s->nb_frame, s->duration,
                                s->time_base.num, s->time_base.den, s->draw_once,
                                s->draw_once_reset, (uintptr_t)s->picref, FFERROR_NOT_READY,
                                AVERROR(ENOMEM), AVERROR_EOF, AV_FRAME_FLAG_KEY,
                                AV_FRAME_FLAG_INTERLACED, AV_PICTURE_TYPE_I, AVERROR_BUG, &result)
         ? (int)result : AVERROR_BUG;
}

static av_cold void allrgb_uninit(AVFilterContext *ctx)
{
    av_assert0(vive_allrgb_uninit((uintptr_t)ctx));
}
#endif
