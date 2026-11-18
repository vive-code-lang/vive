/* SPDX-License-Identifier: LGPL-2.1-or-later */

#ifndef VIVE_ALLRGB_ADAPTER_H

#define VIVE_ALLRGB_ADAPTER_H

#include "vive_allrgb_format.h"

bool ff_vive_allrgb_start(uint64_t raw, uint64_t w, uint64_t h, uint64_t once, uint64_t num, uint64_t den,
                         uint64_t pts, uint64_t count)
{
    AVFilterContext *ctx = testsrc_context(raw);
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

bool ff_vive_allrgb_row_at(uint64_t raw, uint64_t y, uint64_t bytes)
{
    AVFrame *frame = testsrc_picture(raw);
    uint8_t *row = frame->data[0] + (ptrdiff_t)y * frame->linesize[0];
    return vive_allrgb_row(row, bytes, y);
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
#endif
