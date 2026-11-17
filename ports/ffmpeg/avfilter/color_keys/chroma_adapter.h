/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "keys_host.h"

static int config_output(AVFilterLink *link)
{
    AVFilterContext *ctx = link->src;
    ChromakeyContext *s = ctx->priv;
    uint64_t u, v;
    s->depth = av_pix_fmt_desc_get(link->format)->comp[0].depth;
    if (!vive_key_chroma_color(AV_RL32(s->chromakey_rgba), s->is_yuv, s->depth, &u, &v))
        return AVERROR_BUG;
    s->chromakey_uv[0] = u;
    s->chromakey_uv[1] = v;
    if (!strcmp(ctx->filter->name, "chromakey"))
        link->alpha_mode = AVALPHA_MODE_STRAIGHT;
    return 0;
}

static int filter_frame(AVFilterLink *link, AVFrame *frame)
{
    const AVFilterContext *ctx = link->dst;
    const ChromakeyContext *s = ctx->priv;
    const ViveKeyOptions opts = {
        .mode = !strcmp(ctx->filter->name, "chromahold") ? VKEY_CHROMA_HOLD : VKEY_CHROMA,
        .depth = s->depth, .hs = s->hsub_log2, .vs = s->vsub_log2,
        .u = s->chromakey_uv[0], .v = s->chromakey_uv[1],
        .similarity = av_float2int(s->similarity), .blend = av_float2int(s->blend),
    };
    return ff_vive_color_keys_frame(link, frame, &opts);
}
