/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/intfloat.h"
#include "replaygain.h"

typedef struct {
    const AVFilterContext *ctx;
    AVFilterFormatsConfig **in, **out;
    AVFilterFormats *rates;
} VReplayFormats;

static AVFilterContext *vrg_ctx(uint64_t raw) { return (AVFilterContext *)(uintptr_t)raw; }
static AVFrame *vrg_frame(uint64_t raw) { return (AVFrame *)(uintptr_t)raw; }

bool vrg_formats(uint64_t key, uint64_t layout, uint64_t *status)
{
    VReplayFormats *job = (VReplayFormats *)(uintptr_t)key;
    static const enum AVSampleFormat formats[] = { AV_SAMPLE_FMT_FLT, AV_SAMPLE_FMT_NONE };
    static const AVChannelLayout layouts[] = { AV_CHANNEL_LAYOUT_STEREO, { .nb_channels = 0 } };
    *status = layout ? ff_set_common_channel_layouts_from_list2(job->ctx, job->in, job->out, layouts)
                     : ff_set_sample_formats_from_list2(job->ctx, job->in, job->out, formats);
    return true;
}
bool vrg_rate(uint64_t key, uint64_t rate, uint64_t *status)
{
    VReplayFormats *job = (VReplayFormats *)(uintptr_t)key;
    *status = ff_add_format(&job->rates, rate);
    return true;
}
bool vrg_finish_rates(uint64_t key, uint64_t *status)
{
    VReplayFormats *job = (VReplayFormats *)(uintptr_t)key;
    *status = ff_set_common_samplerates2(job->ctx, job->in, job->out, job->rates);
    return true;
}
bool vrg_size(uint64_t raw, uint64_t samples)
{
    FilterLink *in = ff_filter_link(vrg_ctx(raw)->inputs[0]);
    in->min_samples = in->max_samples = samples;
    return true;
}
bool vrg_allocate(uint64_t raw, uint64_t samples, uint64_t *handle)
{
    AVFrame *out = ff_get_audio_buffer(vrg_ctx(raw)->outputs[0], samples);
    *handle = (uintptr_t)out;
    return out != NULL;
}
bool vrg_observe(uint64_t raw, uint64_t input, uint64_t scratch)
{
    AVFrame *in = vrg_frame(input), *work = vrg_frame(scratch);
    ReplayGainContext *s = vrg_ctx(raw)->priv;
    size_t size = in->nb_samples * 2 * sizeof(float);
    uint64_t peak;
    if (!vive_replaygain_analyze(in->data[0], size, work->data[0], size, s->histories, sizeof(s->histories),
                                s->state, sizeof(s->state), s->histogram, sizeof(s->histogram),
                                av_float2int(s->peak), HAVE_BIGENDIAN, &peak))
        return false;
    s->peak = av_int2float(peak);
    return true;
}
bool vrg_release(uint64_t raw)
{
    AVFrame *frame = vrg_frame(raw);
    av_frame_free(&frame);
    return true;
}
bool vrg_submit(uint64_t raw, uint64_t frame, uint64_t *status)
{
    *status = ff_filter_frame(vrg_ctx(raw)->outputs[0], vrg_frame(frame));
    return true;
}
bool vrg_request(uint64_t raw, uint64_t *status)
{
    *status = ff_request_frame(vrg_ctx(raw)->inputs[0]);
    return true;
}
bool vrg_publish(uint64_t raw, uint64_t bits)
{
    AVFilterContext *ctx = vrg_ctx(raw);
    ReplayGainContext *s = ctx->priv;
    s->gain = av_int2float(bits);
    av_log(ctx, AV_LOG_INFO, "track_gain = %+.2f dB\n", s->gain);
    av_log(ctx, AV_LOG_INFO, "track_peak = %.6f\n", s->peak);
    return true;
}

static int query_formats(const AVFilterContext *ctx, AVFilterFormatsConfig **in, AVFilterFormatsConfig **out)
{
    VReplayFormats job = { ctx, in, out, NULL };
    uint64_t code;
    return vive_replaygain_formats((uintptr_t)&job, &code) ? (int)(int64_t)code : AVERROR_BUG;
}
static int config_input(AVFilterLink *in)
{
    ReplayGainContext *s = in->dst->priv;
    uint64_t code;
    bool ok = vive_replaygain_config((uintptr_t)in->dst, s->state, sizeof(s->state), in->sample_rate,
                                     AVERROR(EINVAL), &code);
    return ok ? (int)(int64_t)code : AVERROR_BUG;
}
static int filter_frame(AVFilterLink *in, AVFrame *frame)
{
    uint64_t code;
    bool ok = vive_replaygain_frame((uintptr_t)in->dst, (uintptr_t)frame, frame->nb_samples, AVERROR(ENOMEM), &code);
    return ok ? (int)(int64_t)code : AVERROR_BUG;
}
static int request_frame(AVFilterLink *out)
{
    ReplayGainContext *s = out->src->priv;
    uint64_t code;
    bool ok = vive_replaygain_request((uintptr_t)out->src, s->histogram, sizeof(s->histogram), AVERROR_EOF, &code);
    return ok ? (int)(int64_t)code : AVERROR_BUG;
}
