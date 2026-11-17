/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "correlation.h"
#include "libavutil/mem.h"

static AVFilterContext *vxc_ctx(uint64_t h) { return (AVFilterContext *)(uintptr_t)h; }
static AudioXCorrelateContext *vxc_filter(uint64_t h) { return vxc_ctx(h)->priv; }
static AVFrame *vxc_frame(uint64_t h) { return (AVFrame *)(uintptr_t)h; }

bool vxc_downstream(uint64_t h, uint64_t *code)
{
    *code = ff_outlink_get_status(vxc_ctx(h)->outputs[0]);
    return true;
}
bool vxc_stop(uint64_t h, uint64_t i, uint64_t code)
{
    ff_inlink_set_status(vxc_ctx(h)->inputs[i], (int)(int64_t)code);
    return true;
}
bool vxc_geometry(uint64_t h, uint64_t *size, uint64_t *channels, uint64_t *used,
                  uint64_t *eof, uint64_t *pts)
{
    AudioXCorrelateContext *s = vxc_filter(h);
    *size = s->size;
    *channels = vxc_ctx(h)->outputs[0]->ch_layout.nb_channels;
    *used = s->used;
    *eof = s->eof;
    *pts = s->pts;
    return true;
}
bool vxc_take(uint64_t h, uint64_t i, uint64_t *raw, uint64_t *stamp)
{
    AVFrame *in = NULL;
    if (ff_inlink_consume_frame(vxc_ctx(h)->inputs[i], &in) <= 0)
        return false;
    *raw = (uintptr_t)in;
    *stamp = in->pts;
    return true;
}
bool vxc_put(uint64_t h, uint64_t i, uint64_t raw, uint64_t *status)
{
    AVFrame *frame = vxc_frame(raw);
    *status = av_audio_fifo_write(vxc_filter(h)->fifo[i], (void **)frame->extended_data, frame->nb_samples);
    return true;
}
bool vxc_free(uint64_t h)
{
    AVFrame *frame = vxc_frame(h);
    av_frame_free(&frame);
    return true;
}
bool vxc_set_time(uint64_t h, uint64_t pts)
{
    vxc_filter(h)->pts = (int64_t)pts;
    return true;
}
bool vxc_buffered(uint64_t h, uint64_t i, uint64_t *samples)
{
    *samples = av_audio_fifo_size(vxc_filter(h)->fifo[i]);
    return true;
}
bool vxc_capacity(uint64_t h, uint64_t i, uint64_t *samples)
{
    AVFrame *cache = vxc_filter(h)->cache[i];
    *samples = cache ? cache->nb_samples : 0;
    return true;
}
bool vxc_resize(uint64_t h, uint64_t i, uint64_t samples)
{
    AVFrame **cache = &vxc_filter(h)->cache[i];
    av_frame_free(cache);
    *cache = ff_get_audio_buffer(vxc_ctx(h)->outputs[0], samples);
    return *cache != NULL;
}
bool vxc_peek(uint64_t h, uint64_t i, uint64_t samples, uint64_t *status)
{
    AudioXCorrelateContext *s = vxc_filter(h);
    *status = av_audio_fifo_peek(s->fifo[i], (void **)s->cache[i]->extended_data, samples);
    return true;
}
bool vxc_new(uint64_t h, uint64_t count, uint64_t *raw)
{
    AVFrame *frame = ff_get_audio_buffer(vxc_ctx(h)->outputs[0], count);
    *raw = (uintptr_t)frame;
    return frame != NULL;
}
bool vxc_row(uint64_t h, uint64_t i, uint64_t raw, uint64_t available, uint64_t used, uint64_t *next)
{
    AudioXCorrelateContext *s = vxc_filter(h);
    AVFrame *out = vxc_frame(raw);
    size_t width = s->width, state_bytes = 5 * width;
    return vive_correlation_row(s->cache[0]->extended_data[i], available * width,
                                s->cache[1]->extended_data[i], available * width,
                                out->extended_data[i], out->nb_samples * width,
                                s->state + i * state_bytes, state_bytes,
                                s->size, s->algo, width, HAVE_BIGENDIAN, used, next);
}
bool vxc_set_used(uint64_t h, uint64_t used)
{
    vxc_filter(h)->used = used;
    return true;
}
bool vxc_stamp(uint64_t raw, uint64_t pts)
{
    vxc_frame(raw)->pts = (int64_t)pts;
    return true;
}
bool vxc_drain(uint64_t h, uint64_t i, uint64_t count)
{
    av_audio_fifo_drain(vxc_filter(h)->fifo[i], count);
    return true;
}
bool vxc_send(uint64_t h, uint64_t raw, uint64_t *status)
{
    *status = ff_filter_frame(vxc_ctx(h)->outputs[0], vxc_frame(raw));
    return true;
}
bool vxc_ack(uint64_t h, uint64_t i)
{
    int code;
    int64_t pts;
    return ff_inlink_acknowledge_status(vxc_ctx(h)->inputs[i], &code, &pts);
}
bool vxc_mark_end(uint64_t h)
{
    vxc_filter(h)->eof = 1;
    return true;
}
bool vxc_publish(uint64_t h, uint64_t code, uint64_t pts)
{
    ff_outlink_set_status(vxc_ctx(h)->outputs[0], (int)(int64_t)code, (int64_t)pts);
    return true;
}
bool vxc_ready(uint64_t h, uint64_t priority)
{
    ff_filter_set_ready(vxc_ctx(h), priority);
    return true;
}
bool vxc_wanted(uint64_t h, uint64_t *yes)
{
    *yes = ff_outlink_frame_wanted(vxc_ctx(h)->outputs[0]);
    return true;
}
bool vxc_request(uint64_t h, uint64_t i)
{
    ff_inlink_request_frame(vxc_ctx(h)->inputs[i]);
    return true;
}
bool vxc_create_fifo(uint64_t h, uint64_t i)
{
    AVFilterLink *out = vxc_ctx(h)->outputs[0];
    AudioXCorrelateContext *s = vxc_filter(h);
    s->fifo[i] = av_audio_fifo_alloc(out->format, out->ch_layout.nb_channels, s->size);
    return s->fifo[i] != NULL;
}
bool vxc_allocate_state(uint64_t h)
{
    AudioXCorrelateContext *s = vxc_filter(h);
    s->state = av_calloc(vxc_ctx(h)->outputs[0]->ch_layout.nb_channels, 5 * s->width);
    return s->state != NULL;
}
bool vxc_free_fifo(uint64_t h, uint64_t i)
{
    av_audio_fifo_free(vxc_filter(h)->fifo[i]);
    return true;
}
bool vxc_free_cache(uint64_t h, uint64_t i)
{
    av_frame_free(&vxc_filter(h)->cache[i]);
    return true;
}
bool vxc_free_state(uint64_t h)
{
    av_freep(&vxc_filter(h)->state);
    return true;
}

static int config_output(AVFilterLink *out)
{
    AudioXCorrelateContext *s = out->src->priv;
    uint64_t code;
    s->width = av_get_bytes_per_sample(out->format);
    s->pts = AV_NOPTS_VALUE;
    return vive_correlation_open((uintptr_t)out->src, AVERROR(ENOMEM), &code)
           ? (int)(int64_t)code : AVERROR_BUG;
}
static int activate(AVFilterContext *ctx)
{
    uint64_t code;
    return vive_correlation_activate((uintptr_t)ctx, FFERROR_NOT_READY, AVERROR_EOF, AVERROR(ENOMEM), &code)
           ? (int)(int64_t)code : AVERROR_BUG;
}
static av_cold void uninit(AVFilterContext *ctx)
{
    vive_correlation_close((uintptr_t)ctx);
}
