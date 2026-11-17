/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/intfloat.h"
#include "libavutil/intreadwrite.h"
#include "speechnorm.h"

static AVFilterContext *vsp_ctx(uint64_t raw) { return (AVFilterContext *)(uintptr_t)raw; }
static SpeechNormalizerContext *vsp_state(uint64_t raw) { return vsp_ctx(raw)->priv; }
static AVFrame *vsp_frame(uint64_t raw) { return (AVFrame *)(uintptr_t)raw; }

bool vsp_storage(uint64_t raw, uint64_t channels, uint64_t per_channel)
{
    SpeechNormalizerContext *s = vsp_state(raw);
    uint8_t *states = av_calloc(channels, 48);
    uint8_t *periods = av_calloc(channels, per_channel);
    if (!states || !periods) {
        av_free(states);
        av_free(periods);
        return false;
    }
    av_free(s->states);
    av_free(s->periods);
    s->states = states;
    s->periods = periods;
    s->channels = channels;
    s->period_bytes = per_channel;
    return true;
}
bool vsp_initialize(uint64_t raw, uint64_t expansion)
{
    SpeechNormalizerContext *s = vsp_state(raw);
    return vive_speech_initialize(s->states, s->channels * 48, expansion);
}
bool vsp_layout_copy(uint64_t raw, uint64_t *status)
{
    AVFilterContext *ctx = vsp_ctx(raw);
    *status = av_channel_layout_copy(&vsp_state(raw)->ch_layout, &ctx->inputs[0]->ch_layout);
    return true;
}
bool vsp_layout_parse(uint64_t raw)
{
    SpeechNormalizerContext *s = vsp_state(raw);
    av_channel_layout_from_string(&s->ch_layout, s->ch_layout_str);
    return true;
}
bool vsp_backwards(uint64_t raw, uint64_t *status)
{
    *status = ff_outlink_get_status(vsp_ctx(raw)->outputs[0]);
    return true;
}
bool vsp_stop(uint64_t raw, uint64_t status)
{
    ff_inlink_set_status(vsp_ctx(raw)->inputs[0], status);
    return true;
}
bool vsp_peek(uint64_t raw, uint64_t *present, uint64_t *count)
{
    AVFrame *front = ff_bufqueue_peek(&vsp_state(raw)->queue, 0);
    *present = front != NULL;
    *count = front ? front->nb_samples : 0;
    return true;
}
bool vsp_get(uint64_t raw, uint64_t *frame, uint64_t *writable, uint64_t *count, uint64_t *pts)
{
    AVFrame *in = ff_bufqueue_get(&vsp_state(raw)->queue);
    *frame = (uintptr_t)in;
    *writable = av_frame_is_writable(in);
    *count = in->nb_samples;
    *pts = in->pts;
    return true;
}
bool vsp_allocate(uint64_t raw, uint64_t samples, uint64_t *frame)
{
    AVFrame *out = ff_get_audio_buffer(vsp_ctx(raw)->outputs[0], samples);
    *frame = (uintptr_t)out;
    return out != NULL;
}
bool vsp_properties(uint64_t input, uint64_t output)
{
    av_frame_copy_props(vsp_frame(output), vsp_frame(input));
    return true;
}
bool vsp_release(uint64_t raw)
{
    AVFrame *frame = vsp_frame(raw);
    av_frame_free(&frame);
    return true;
}
bool vsp_send(uint64_t raw, uint64_t frame, uint64_t *code)
{
    *code = ff_filter_frame(vsp_ctx(raw)->outputs[0], vsp_frame(frame));
    return true;
}
bool vsp_queue(uint64_t raw, uint64_t frame)
{
    ff_bufqueue_add(vsp_ctx(raw), &vsp_state(raw)->queue, vsp_frame(frame));
    return true;
}
bool vsp_queued(uint64_t raw, uint64_t samples, uint64_t *count)
{
    AVFilterLink *in = vsp_ctx(raw)->inputs[0];
    *count = samples ? ff_inlink_queued_samples(in) : ff_inlink_queued_frames(in);
    return true;
}
bool vsp_consume(uint64_t raw, uint64_t *handle, uint64_t *status)
{
    AVFrame *frame = NULL;
    *status = ff_inlink_consume_frame(vsp_ctx(raw)->inputs[0], &frame);
    *handle = (uintptr_t)frame;
    return true;
}
bool vsp_analyze(uint64_t raw, uint64_t input, uint64_t ch, uint64_t max_period)
{
    SpeechNormalizerContext *s = vsp_state(raw);
    AVFrame *f = vsp_frame(input);
    size_t width = av_get_bytes_per_sample(f->format);
    return vive_speech_analyze(f->extended_data[ch], f->nb_samples * width,
            s->states + ch * 48, 48, s->periods + s->period_bytes * ch, s->period_bytes,
            max_period, width, HAVE_BIGENDIAN);
}

typedef struct { AVFilterContext *ctx; AVFrame *in, *out; size_t width; } VSpeechRows;
bool vsp_excluded(uint64_t raw, uint64_t ch, uint64_t *bypass)
{
    VSpeechRows *job = (VSpeechRows *)(uintptr_t)raw;
    SpeechNormalizerContext *s = job->ctx->priv;
    enum AVChannel channel = av_channel_layout_channel_from_index(&job->ctx->inputs[0]->ch_layout, ch);
    *bypass = av_channel_layout_index_from_channel(&s->ch_layout, channel) < 0;
    return true;
}
bool vsp_write_plane(uint64_t raw, uint64_t ch, uint64_t start, uint64_t count,
                     uint64_t prev, uint64_t gain, uint64_t linked)
{
    VSpeechRows *job = (VSpeechRows *)(uintptr_t)raw;
    size_t at = start * job->width, size = count * job->width;
    const uint8_t *src = job->in->extended_data[ch] + at;
    uint8_t *dst = job->out->extended_data[ch] + at;
    return vive_speech_scale(src == dst ? NULL : src, src == dst ? 0 : size, dst, size,
                             prev, gain, job->width, linked, HAVE_BIGENDIAN);
}
bool vsp_output(uint64_t raw, uint64_t input, uint64_t output)
{
    SpeechNormalizerContext *s = vsp_state(raw);
    AVFrame *in = vsp_frame(input);
    VSpeechRows job = { vsp_ctx(raw), in, vsp_frame(output), av_get_bytes_per_sample(in->format) };
    const double values[] = { s->rms_value, s->peak_value, s->max_expansion, s->max_compression,
                              s->threshold_value, s->raise_amount, s->fall_amount };
    uint8_t options[64];
    for (unsigned i = 0; i < FF_ARRAY_ELEMS(values); i++)
        AV_WL64(options + 8 * i, av_double2int(values[i]));
    AV_WL64(options + 56, s->invert);
    return vive_speech_render((uintptr_t)&job, s->global, sizeof(s->global), s->states, s->channels * 48,
            s->periods, s->channels * s->period_bytes, options, sizeof(options),
            in->nb_samples, job.width, s->link, job.ctx->is_disabled);
}
bool vsp_acknowledge(uint64_t raw, uint64_t *present, uint64_t *status)
{
    int code = 0;
    int64_t pts;
    *present = ff_inlink_acknowledge_status(vsp_ctx(raw)->inputs[0], &code, &pts);
    *status = code;
    return true;
}
bool vsp_finish(uint64_t raw, uint64_t eof, uint64_t pts)
{
    ff_outlink_set_status(vsp_ctx(raw)->outputs[0], eof, pts);
    return true;
}
bool vsp_ready(uint64_t raw, uint64_t priority) { ff_filter_set_ready(vsp_ctx(raw), priority); return true; }
bool vsp_wanted(uint64_t raw, uint64_t *value) { *value = ff_outlink_frame_wanted(vsp_ctx(raw)->outputs[0]); return true; }
bool vsp_request(uint64_t raw) { ff_inlink_request_frame(vsp_ctx(raw)->inputs[0]); return true; }

typedef struct {
    AVFilterContext *ctx;
    const char *cmd, *arg;
    char *result;
    int result_size, flags;
} VSpeechCommand;
bool vsp_command(uint64_t key, uint64_t *link, uint64_t *status)
{
    VSpeechCommand *job = (VSpeechCommand *)(uintptr_t)key;
    SpeechNormalizerContext *s = job->ctx->priv;
    *status = ff_filter_process_command(job->ctx, job->cmd, job->arg, job->result, job->result_size, job->flags);
    *link = s->link;
    return true;
}
bool vsp_discard_queue(uint64_t raw) { ff_bufqueue_discard_all(&vsp_state(raw)->queue); return true; }
bool vsp_free_layout(uint64_t raw) { av_channel_layout_uninit(&vsp_state(raw)->ch_layout); return true; }
bool vsp_free_storage(uint64_t raw)
{
    SpeechNormalizerContext *s = vsp_state(raw);
    av_freep(&s->states);
    av_freep(&s->periods);
    return true;
}

static int config_input(AVFilterLink *in)
{
    AVFilterContext *ctx = in->dst;
    SpeechNormalizerContext *s = ctx->priv;
    uint64_t code;
    bool ok = vive_speech_config((uintptr_t)ctx, s->global, sizeof(s->global), in->sample_rate,
                                 in->ch_layout.nb_channels, av_double2int(s->max_expansion), AVERROR(ENOMEM), &code);
    return ok ? (int)(int64_t)code : AVERROR_BUG;
}
static int activate(AVFilterContext *ctx)
{
    SpeechNormalizerContext *s = ctx->priv;
    AVFilterLink *out = ctx->outputs[0];
    uint64_t code;
    bool ok = vive_speech_activate((uintptr_t)ctx, s->global, sizeof(s->global), s->states, s->channels * 48,
            s->periods, s->channels * s->period_bytes, (const uint8_t *)s->ch_layout_str, strlen(s->ch_layout_str),
            out->sample_rate, out->time_base.num, out->time_base.den, AVERROR_EOF, AVERROR(ENOMEM), FFERROR_NOT_READY, &code);
    return ok ? (int)(int64_t)code : AVERROR_BUG;
}
static int process_command(AVFilterContext *ctx, const char *cmd, const char *arg, char *res, int len, int flags)
{
    SpeechNormalizerContext *s = ctx->priv;
    VSpeechCommand job = { ctx, cmd, arg, res, len, flags };
    uint64_t code;
    return vive_speech_command((uintptr_t)&job, s->global, sizeof(s->global), s->link, &code) ? (int)(int64_t)code : AVERROR_BUG;
}
static av_cold void uninit(AVFilterContext *ctx) { vive_speech_uninit((uintptr_t)ctx); }
