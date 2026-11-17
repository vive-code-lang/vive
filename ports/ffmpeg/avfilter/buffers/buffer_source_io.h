/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "buffers_api.h"

bool vfb_source_reset(uint64_t h, uint64_t *eof, uint64_t *last)
{
    BufferSourceContext *s = vfb_ctx(h)->priv;
    s->nb_failed_requests = 0;
    *eof = s->eof ? -(int64_t)AVERROR_EOF : 0;
    *last = s->last_pts;
    return true;
}

bool vfb_source_stamp(uint64_t h, uint64_t in, uint64_t *counted)
{
    BufferSourceContext *s = vfb_ctx(h)->priv;
    AVFrame *frame = vfb_frame(in);
    s->last_pts = (uint64_t)frame->pts + (uint64_t)frame->duration;
    *counted = !!frame->buf[0];
    return true;
}

bool vfb_source_check(uint64_t h, uint64_t in, uint64_t *why)
{
    return vfb_result(check_frame(vfb_ctx(h), vfb_frame(in)), why);
}

bool vfb_source_alloc(uint64_t *raw, uint64_t *why)
{
    *raw = (uintptr_t)av_frame_alloc();
    return *raw || vfb_result(AVERROR(ENOMEM), why);
}

bool vfb_source_move(uint64_t raw, uint64_t in)
{
    av_frame_move_ref(vfb_frame(raw), vfb_frame(in));
    return true;
}

bool vfb_source_clone(uint64_t in, uint64_t *raw, uint64_t *why)
{
    *raw = (uintptr_t)av_frame_clone(vfb_frame(in));
    return *raw || vfb_result(AVERROR(ENOMEM), why);
}

bool vfb_source_submit(uint64_t h, uint64_t raw, uint64_t *why)
{
    AVFilterLink *link = vfb_ctx(h)->outputs[0];
    AVFrame *frame = vfb_frame(raw);
    if (frame->colorspace == AVCOL_SPC_UNSPECIFIED)
        frame->colorspace = link->colorspace;
    if (frame->color_range == AVCOL_RANGE_UNSPECIFIED)
        frame->color_range = link->color_range;
    if (frame->alpha_mode == AVALPHA_MODE_UNSPECIFIED)
        frame->alpha_mode = link->alpha_mode;
    /* ff_filter_frame takes ownership on every return. */
    return vfb_result(ff_filter_frame(link, frame), why);
}

bool vfb_source_end(uint64_t h, uint64_t pts)
{
    AVFilterContext *ctx = vfb_ctx(h);
    BufferSourceContext *s = ctx->priv;
    s->eof = 1;
    ff_avfilter_link_set_in_status(ctx->outputs[0], AVERROR_EOF, (int64_t)pts);
    return true;
}

bool vfb_graph_step(uint64_t h, uint64_t *kind, uint64_t *why)
{
    int ret = ff_filter_graph_run_once(vfb_ctx(h)->graph);
    *kind = ret >= 0 ? 0 : ret == AVERROR(EAGAIN) ? 1 : ret == FFERROR_BUFFERSRC_EMPTY ? 2 : 3;
    *why = ret < 0 ? -(int64_t)ret : 0;
    return true;
}
