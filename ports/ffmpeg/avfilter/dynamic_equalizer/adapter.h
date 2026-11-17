/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "dynamic_equalizer.h"

typedef struct {
    AVFilterContext *ctx;
    AVFrame *in, *out;
    int workers;
} VDEJob;

typedef struct {
    const AVFilterContext *ctx;
    AVFilterFormatsConfig **in, **out;
} VDEFormats;

static AudioDynamicEqualizerContext *vde_priv(uint64_t p) { return ((AVFilterContext *)(uintptr_t)p)->priv; }
static VDEJob *vde_job(uint64_t p) { return (VDEJob *)(uintptr_t)p; }
static AVFrame *vde_frame(uint64_t p) { return (AVFrame *)(uintptr_t)p; }

bool vde_formats(uint64_t raw, uint64_t precision, uint64_t *code)
{
    VDEFormats *f = (VDEFormats *)(uintptr_t)raw;
    static const enum AVSampleFormat formats[][3] = {
        { AV_SAMPLE_FMT_FLTP, AV_SAMPLE_FMT_DBLP, AV_SAMPLE_FMT_NONE },
        { AV_SAMPLE_FMT_FLTP, AV_SAMPLE_FMT_NONE },
        { AV_SAMPLE_FMT_DBLP, AV_SAMPLE_FMT_NONE }
    };
    *code = ff_set_sample_formats_from_list2(f->ctx,f->in,f->out,formats[precision]);
    return true;
}
bool vde_channels(uint64_t raw, uint64_t count)
{
    AudioDynamicEqualizerContext *s = vde_priv(raw);
    s->cc = av_calloc(count, sizeof(*s->cc));
    if (!s->cc) return false;
    s->nb_channels = count;
    return true;
}
bool vde_queue(uint64_t raw, uint64_t ch, uint64_t kind, uint64_t length)
{
    uint8_t **p = &vde_priv(raw)->cc[ch].queue[kind];
    *p = av_calloc(length, sizeof(uint64_t));
    return *p != NULL;
}
bool vde_release_queue(uint64_t raw, uint64_t ch, uint64_t kind)
{
    av_freep(&vde_priv(raw)->cc[ch].queue[kind]);
    return true;
}
bool vde_release_channels(uint64_t raw) { av_freep(&vde_priv(raw)->cc); return true; }
bool vde_workers(uint64_t job, uint64_t n) { vde_job(job)->workers = n; return true; }

bool vde_channel(uint64_t raw, uint64_t index)
{
    VDEJob *j = vde_job(raw);
    AudioDynamicEqualizerContext *s = j->ctx->priv;
    ChannelContext *ch = &s->cc[index];
    uint8_t *in = j->in->extended_data[index], *out = j->out->extended_data[index];
    size_t width = av_get_bytes_per_sample(j->in->format);
    size_t bytes = width * j->in->nb_samples, qbytes = sizeof(uint64_t) * j->in->sample_rate;
    return vive_de_plane(in == out ? NULL : in, in == out ? 0 : bytes, out, bytes, ch->state, sizeof(ch->state),
                         ch->queue[0], qbytes, ch->queue[1], qbytes, s->prepared, sizeof(s->prepared),
                         j->in->sample_rate, j->in->nb_samples, width, s->mode, s->detection, s->tftype,
                         j->ctx->is_disabled, HAVE_BIGENDIAN);
}
static int vde_slice(AVFilterContext *ctx, void *job, int index, int threads)
{
    VDEJob *j = job;
    return vive_de_slice((uintptr_t)j, j->in->ch_layout.nb_channels, index, threads) ? 0 : AVERROR_BUG;
}
bool vde_output(uint64_t raw, uint64_t input, uint64_t *output)
{
    VDEJob *j = vde_job(raw);
    AVFrame *in = vde_frame(input), *f = ff_get_audio_buffer(j->ctx->outputs[0], in->nb_samples);
    if (!f) return false;
    av_frame_copy_props(f, in);
    *output = (uintptr_t)f;
    return true;
}
bool vde_render(uint64_t raw, uint64_t input, uint64_t output)
{
    VDEJob *j = vde_job(raw);
    AudioDynamicEqualizerContext *s = j->ctx->priv;
    const double options[] = { s->threshold,s->dfrequency,s->dqfactor,s->tfrequency,s->tqfactor,
                               s->ratio,s->range,s->makeup,s->dattack,s->drelease };
    j->in = vde_frame(input);
    j->out = vde_frame(output);
    if (!vive_de_prepare((const uint8_t *)options, sizeof(options), s->prepared, sizeof(s->prepared),
                         j->in->sample_rate, av_get_bytes_per_sample(j->in->format), s->dftype, HAVE_BIGENDIAN))
        return false;
    return ff_filter_execute(j->ctx, vde_slice, j, NULL, j->workers) >= 0;
}
bool vde_free(uint64_t input) { AVFrame *f = vde_frame(input); av_frame_free(&f); return true; }
bool vde_send(uint64_t raw, uint64_t out, uint64_t *status)
{
    *status = ff_filter_frame(vde_job(raw)->ctx->outputs[0], vde_frame(out));
    return true;
}
static int query_formats(const AVFilterContext *ctx, AVFilterFormatsConfig **in, AVFilterFormatsConfig **out)
{
    const AudioDynamicEqualizerContext *s = ctx->priv;
    VDEFormats f = {ctx, in, out};
    uint64_t rc;
    return vive_de_formats((uintptr_t)&f, s->precision, &rc) ? (int)rc : AVERROR_BUG;
}
static int config_input(AVFilterLink *in)
{
    uint64_t rc;
    return vive_de_config((uintptr_t)in->dst, in->ch_layout.nb_channels, in->sample_rate, AVERROR(ENOMEM), &rc)
        ? (int)rc : AVERROR_BUG;
}
static int filter_frame(AVFilterLink *link, AVFrame *in)
{
    VDEJob j = { .ctx = link->dst };
    uint64_t rc;
    return vive_de_frame((uintptr_t)&j, (uintptr_t)in, in->ch_layout.nb_channels, ff_filter_get_nb_threads(j.ctx),
                         av_frame_is_writable(in), AVERROR(ENOMEM), &rc) ? (int)rc : AVERROR_BUG;
}
static av_cold void uninit(AVFilterContext *ctx)
{
    AudioDynamicEqualizerContext *s = ctx->priv;
    vive_de_close((uintptr_t)ctx, s->nb_channels);
}
