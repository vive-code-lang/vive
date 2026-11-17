/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "softclip.h"
#include "libavutil/intfloat.h"
#include "libavutil/mem.h"

typedef struct {
    AVFilterContext *ctx;
    AVFrame *in, *out;
    int capacity, samples, workers;
} VSoftJob;

static VSoftJob *vsc_job(uint64_t raw) { return (VSoftJob *)(uintptr_t)raw; }
static AVFilterContext *vsc_context(uint64_t raw) { return (AVFilterContext *)(uintptr_t)raw; }
static AVFrame *vsc_frame(uint64_t raw) { return (AVFrame *)(uintptr_t)raw; }

bool vsc_state(uint64_t raw, uint64_t channels)
{
    ASoftClipContext *s = vsc_context(raw)->priv;
    s->delay_state = av_calloc(channels, MAX_OVERSAMPLE * 32);
    return s->delay_state != NULL;
}
bool vsc_release_state(uint64_t raw)
{
    ASoftClipContext *s = vsc_context(raw)->priv;
    av_freep(&s->delay_state);
    return true;
}
bool vsc_shape(uint64_t key, uint64_t capacity, uint64_t samples, uint64_t workers)
{
    VSoftJob *j = vsc_job(key);
    j->capacity = capacity;
    j->samples = samples;
    j->workers = workers;
    return true;
}
bool vsc_output(uint64_t key, uint64_t input, uint64_t *result)
{
    VSoftJob *j = vsc_job(key);
    AVFrame *f = ff_get_audio_buffer(j->ctx->outputs[0], j->capacity);
    if (!f) return false;
    av_frame_copy_props(f, vsc_frame(input));
    *result = (uintptr_t)f;
    return true;
}
bool vsc_channel(uint64_t key, uint64_t channel)
{
    VSoftJob *j = vsc_job(key);
    ASoftClipContext *s = j->ctx->priv;
    size_t width = av_get_bytes_per_sample(j->out->format);
    uint8_t *out = j->out->extended_data[channel];
    const uint8_t *in = j->in->extended_data[channel];
    size_t span = MAX_OVERSAMPLE * 32;
    return vive_sc_plane(in == out ? NULL : in, in == out ? 0 : j->samples * width,
                         out, j->capacity * width, s->coeff, sizeof(s->coeff),
                         s->delay_state + channel * span, span, s->oversample, s->type,
                         av_double2int(s->threshold), av_double2int(s->output), av_double2int(s->param),
                         width, HAVE_BIGENDIAN);
}
static int vsc_worker(AVFilterContext *ctx, void *data, int index, int workers)
{
    VSoftJob *j = data;
    return vive_sc_slice((uintptr_t)j, j->in->ch_layout.nb_channels, index, workers) ? 0 : AVERROR_BUG;
}
bool vsc_render(uint64_t key, uint64_t input, uint64_t output)
{
    VSoftJob *j = vsc_job(key);
    int rc;
    j->in = vsc_frame(input);
    j->out = vsc_frame(output);
    rc = ff_filter_execute(j->ctx, vsc_worker, j, NULL, j->workers);
    j->out->nb_samples = j->samples;
    return rc >= 0;
}
bool vsc_free(uint64_t raw) { AVFrame *f = vsc_frame(raw); av_frame_free(&f); return true; }
bool vsc_send(uint64_t key, uint64_t frame, uint64_t *status)
{
    *status = ff_filter_frame(vsc_job(key)->ctx->outputs[0], vsc_frame(frame));
    return true;
}
static int config_input(AVFilterLink *in)
{
    AVFilterContext *ctx = in->dst;
    ASoftClipContext *s = ctx->priv;
    uint64_t code;
    return vive_sc_config((uintptr_t)ctx, s->coeff, sizeof(s->coeff),
                          in->sample_rate, in->ch_layout.nb_channels, AVERROR(ENOMEM), &code)
        ? (int)code : AVERROR_BUG;
}
static int filter_frame(AVFilterLink *in, AVFrame *f)
{
    AVFilterContext *ctx = in->dst;
    ASoftClipContext *s = ctx->priv;
    VSoftJob job = { .ctx = ctx };
    uint64_t code;
    return vive_sc_frame((uintptr_t)&job, (uintptr_t)f, f->nb_samples, f->ch_layout.nb_channels, s->oversample,
                         av_frame_is_writable(f), ff_filter_get_nb_threads(ctx), AVERROR(ENOMEM), &code)
        ? (int)code : AVERROR_BUG;
}
static av_cold void uninit(AVFilterContext *ctx)
{
    vive_sc_free((uintptr_t)ctx);
}
