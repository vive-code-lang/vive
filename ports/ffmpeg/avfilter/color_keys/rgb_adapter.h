/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "keys_host.h"

static int config_output(AVFilterLink *outlink)
{
    AVFilterContext *ctx = outlink->src;
    ColorkeyContext *s = ctx->priv;
    const AVFilterLink *in = ctx->inputs[0];
    s->depth = av_pix_fmt_desc_get(in->format)->comp[0].depth;
    outlink->w = in->w;
    outlink->h = in->h;
    outlink->time_base = in->time_base;
    ff_fill_rgba_map(s->co, outlink->format);
    return 0;
}

static int filter_frame(AVFilterLink *link, AVFrame *frame)
{
    const AVFilterContext *ctx = link->dst;
    const ColorkeyContext *s = ctx->priv;
    const ViveKeyOptions opts = {
        .mode = !strcmp(ctx->filter->name, "colorhold") ? VKEY_RGB_HOLD : VKEY_RGB,
        .depth = s->depth, .rgba = AV_RL32(s->colorkey_rgba), .mapping = AV_RL32(s->co),
        .similarity = av_float2int(s->similarity), .blend = av_float2int(s->blend),
    };
    return ff_vive_color_keys_frame(link, frame, &opts);
}
