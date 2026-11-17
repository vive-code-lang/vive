/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "audio_dynamics_ff.h"
#include "audio_dynamics.h"

static AVFilterContext *vdy_ctx(uint64_t h) { return (AVFilterContext *)(uintptr_t)h; }
static DynamicsContext *vdy_priv(uint64_t h) { return vdy_ctx(h)->priv; }
static AVFrame *vdy_frame(uint64_t h) { return (AVFrame *)(uintptr_t)h; }

bool vdy_downstream(uint64_t h, uint64_t *code)
{
    *code = ff_outlink_get_status(vdy_ctx(h)->outputs[0]);
    return true;
}
bool vdy_stop(uint64_t h, uint64_t i, uint64_t code)
{
    ff_inlink_set_status(vdy_ctx(h)->inputs[i], (int)(int64_t)code);
    return true;
}
bool vdy_take(uint64_t h, uint64_t i, uint64_t *code, uint64_t *raw)
{
    AVFrame *frame = NULL;
    *code = ff_inlink_consume_frame(vdy_ctx(h)->inputs[i], &frame);
    *raw = (uintptr_t)frame;
    return true;
}
bool vdy_enqueue(uint64_t h, uint64_t i, uint64_t raw)
{
    AVFrame *in = vdy_frame(raw);
    av_audio_fifo_write(vdy_priv(h)->fifo[i], (void **)in->extended_data, in->nb_samples);
    return true;
}
bool vdy_buffered(uint64_t h, uint64_t i, uint64_t *count)
{
    *count = av_audio_fifo_size(vdy_priv(h)->fifo[i]);
    return true;
}
bool vdy_allocate(uint64_t h, uint64_t index, uint64_t count, uint64_t *raw)
{
    AVFilterContext *ctx = vdy_ctx(h);
    AVFilterLink *link = index == 2 ? ctx->outputs[0] : ctx->inputs[index];
    AVFrame *frame = ff_get_audio_buffer(link, count);
    *raw = (uintptr_t)frame;
    return frame != NULL;
}
bool vdy_read(uint64_t h, uint64_t i, uint64_t raw, uint64_t count)
{
    av_audio_fifo_read(vdy_priv(h)->fifo[i], (void **)vdy_frame(raw)->data, count);
    return true;
}
bool vdy_copy_props(uint64_t input, uint64_t output)
{
    av_frame_copy_props(vdy_frame(output), vdy_frame(input));
    return true;
}
bool vdy_time_step(uint64_t h, uint64_t count, uint64_t *pts, uint64_t *delta)
{
    AVFilterLink *out = vdy_ctx(h)->outputs[0];
    *pts = vdy_priv(h)->pts;
    *delta = av_rescale_q(count, (AVRational){1, out->sample_rate}, out->time_base);
    return true;
}
bool vdy_stamp(uint64_t h, uint64_t output, uint64_t pts, uint64_t next)
{
    vdy_frame(output)->pts = (int64_t)pts;
    vdy_priv(h)->pts = (int64_t)next;
    return true;
}
bool vdy_render(uint64_t h, uint64_t input, uint64_t side, uint64_t output)
{
    AVFilterContext *ctx = vdy_ctx(h);
    DynamicsContext *s = ctx->priv;
    AVFrame *in = vdy_frame(input), *sc = vdy_frame(side), *out = vdy_frame(output);
    size_t nc = in->ch_layout.nb_channels, ns = sc->ch_layout.nb_channels;
    size_t bytes = (size_t)out->nb_samples * nc * sizeof(double);
    return vive_dynamics_process((const uint8_t *)&s->controls, sizeof(s->controls),
                                 (const uint8_t *)s->curve, sizeof(s->curve),
                                 in == out ? NULL : in->data[0], in == out ? 0 : bytes,
                                 in == sc ? NULL : sc->data[0],
                                 in == sc ? 0 : (size_t)sc->nb_samples * ns * sizeof(double),
                                 out->data[0], bytes, (uint8_t *)&s->slope, sizeof(s->slope),
                                 nc, ns, s->gate, in == sc, s->link, s->detection,
                                 s->mode, ctx->is_disabled, HAVE_BIGENDIAN);
}
bool vdy_free(uint64_t raw)
{
    AVFrame *frame = vdy_frame(raw);
    av_frame_free(&frame);
    return true;
}
bool vdy_send(uint64_t h, uint64_t raw, uint64_t *code)
{
    *code = ff_filter_frame(vdy_ctx(h)->outputs[0], vdy_frame(raw));
    return true;
}
bool vdy_ack(uint64_t h, uint64_t i, uint64_t *code, uint64_t *pts)
{
    int status;
    int64_t stamp;
    if (!ff_inlink_acknowledge_status(vdy_ctx(h)->inputs[i], &status, &stamp))
        return false;
    *code = status;
    *pts = stamp;
    return true;
}
bool vdy_publish(uint64_t h, uint64_t code, uint64_t pts)
{
    ff_outlink_set_status(vdy_ctx(h)->outputs[0], (int)(int64_t)code, (int64_t)pts);
    return true;
}
bool vdy_wanted(uint64_t h, uint64_t *yes)
{
    *yes = ff_outlink_frame_wanted(vdy_ctx(h)->outputs[0]);
    return true;
}
bool vdy_request(uint64_t h, uint64_t i)
{
    ff_inlink_request_frame(vdy_ctx(h)->inputs[i]);
    return true;
}
bool vdy_new_fifo(uint64_t h, uint64_t i, uint64_t *allocated)
{
    AVFilterLink *in = vdy_ctx(h)->inputs[i];
    DynamicsContext *s = vdy_priv(h);
    s->fifo[i] = av_audio_fifo_alloc(in->format, in->ch_layout.nb_channels, 1024);
    *allocated = s->fifo[i] != NULL;
    return true;
}
bool vdy_free_fifo(uint64_t h, uint64_t i)
{
    av_audio_fifo_free(vdy_priv(h)->fifo[i]);
    return true;
}

int ff_vive_dynamics_config(AVFilterContext *ctx, int gate, int sample_rate)
{
    DynamicsContext *s = ctx->priv;
    s->gate = gate;
    return vive_dynamics_prepare((const uint8_t *)&s->controls, sizeof(s->controls),
                                 (uint8_t *)s->curve, sizeof(s->curve), sample_rate,
                                 gate, s->detection, HAVE_BIGENDIAN) ? 0 : AVERROR_BUG;
}
int ff_vive_dynamics_sidechain_config(AVFilterLink *out, int gate)
{
    AVFilterContext *ctx = out->src;
    uint64_t code;
    out->time_base = ctx->inputs[0]->time_base;
    if (!vive_dynamics_open((uintptr_t)ctx, AVERROR(ENOMEM), &code))
        return AVERROR_BUG;
    if (code) return (int)(int64_t)code;
    return ff_vive_dynamics_config(ctx, gate, out->sample_rate);
}
int ff_vive_dynamics_frame(AVFilterLink *link, AVFrame *in)
{
    uint64_t code;
    return vive_dynamics_frame((uintptr_t)link->dst, (uintptr_t)in, in->nb_samples,
                               av_frame_is_writable(in), AVERROR(ENOMEM), &code)
           ? (int)(int64_t)code : AVERROR_BUG;
}
int ff_vive_dynamics_activate(AVFilterContext *ctx)
{
    uint64_t code;
    return vive_dynamics_activate((uintptr_t)ctx, AVERROR(ENOMEM), &code)
           ? (int)(int64_t)code : AVERROR_BUG;
}
void ff_vive_dynamics_close(AVFilterContext *ctx)
{
    vive_dynamics_close((uintptr_t)ctx);
}
int ff_vive_dynamics_formats(const AVFilterContext *ctx, AVFilterFormatsConfig **in,
                             AVFilterFormatsConfig **out)
{
    static const enum AVSampleFormat formats[] = {AV_SAMPLE_FMT_DBL, AV_SAMPLE_FMT_NONE};
    int ret = ff_channel_layouts_ref(ff_all_channel_counts(), &in[1]->channel_layouts);
    return ret < 0 ? ret : ff_set_sample_formats_from_list2(ctx, in, out, formats);
}
