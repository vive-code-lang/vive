/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "buffers_api.h"

bool vfb_sink_cached(uint64_t h, uint64_t *raw)
{
    BufferSinkContext *s = vfb_ctx(h)->priv;
    *raw = (uintptr_t)s->peeked_frame;
    s->peeked_frame = NULL;
    return true;
}

bool vfb_sink_consume(uint64_t h, uint64_t samples, uint64_t *raw, uint64_t *why)
{
    AVFilterLink *in = vfb_ctx(h)->inputs[0];
    AVFrame *frame = NULL;
    int ret = samples ? ff_inlink_consume_samples(in, samples, samples, &frame)
                      : ff_inlink_consume_frame(in, &frame);
    if (!vfb_result(ret, why))
        return false;
    *raw = (uintptr_t)frame;
    return true;
}

bool vfb_sink_status(uint64_t h, uint64_t *why)
{
    int status;
    int64_t pts;
    if (!ff_inlink_acknowledge_status(vfb_ctx(h)->inputs[0], &status, &pts))
        return false;
    *why = -(int64_t)status;
    return true;
}

bool vfb_sink_wanted(uint64_t h)
{
    return ff_link_internal(vfb_ctx(h)->inputs[0])->frame_wanted_out;
}

bool vfb_sink_request(uint64_t h)
{
    ff_inlink_request_frame(vfb_ctx(h)->inputs[0]);
    return true;
}

bool vfb_sink_park(uint64_t h, uint64_t raw)
{
    BufferSinkContext *s = vfb_ctx(h)->priv;
    s->peeked_frame = vfb_frame(raw);
    return true;
}

bool vfb_sink_ref(uint64_t h, uint64_t out, uint64_t *why)
{
    BufferSinkContext *s = vfb_ctx(h)->priv;
    return vfb_result(av_frame_ref(vfb_frame(out), s->peeked_frame), why);
}

bool vfb_sink_deliver(uint64_t out, uint64_t raw)
{
    AVFrame *frame = vfb_frame(raw);
    av_assert1(out);
    av_frame_move_ref(vfb_frame(out), frame);
    av_frame_free(&frame);
    return true;
}

bool vfb_frame_free(uint64_t raw)
{
    AVFrame *frame = vfb_frame(raw);
    av_frame_free(&frame);
    return true;
}
