/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "stereo_effects.h"
#include "libavutil/intfloat.h"

typedef struct StereoPlane {
    const uint8_t *src;
    size_t src_size;
    uint8_t *dst;
    size_t size;
} StereoPlane;

typedef bool (*StereoProcess)(AVFilterContext *, StereoPlane);
typedef struct StereoJob {
    AVFilterLink *link;
    StereoProcess process;
} StereoJob;

int ff_vive_stereo_frame(AVFilterLink *, AVFrame *, StereoProcess);

#if defined(VIVE_STEREO_SHELLS)
int ff_vive_stereo_frame(AVFilterLink *link, AVFrame *in, StereoProcess process)
{
    StereoJob job = { link, process };
    uint64_t status;
    if (!vive_stereo_frame((uintptr_t)&job, (uintptr_t)in, av_frame_is_writable(in),
                           AVERROR(ENOMEM), &status))
        return AVERROR_BUG;
    return (int)(int64_t)status;
}

bool vse_alloc(uint64_t raw, uint64_t input, uint64_t *output)
{
    StereoJob *job = (StereoJob *)(uintptr_t)raw;
    AVFrame *in = (AVFrame *)(uintptr_t)input;
    AVFrame *out = ff_get_audio_buffer(job->link->dst->outputs[0], in->nb_samples);
    if (!out)
        return false;
    av_frame_copy_props(out, in);
    *output = (uintptr_t)out;
    return true;
}

bool vse_render(uint64_t raw, uint64_t input, uint64_t output)
{
    StereoJob *job = (StereoJob *)(uintptr_t)raw;
    AVFrame *in = (AVFrame *)(uintptr_t)input, *out = (AVFrame *)(uintptr_t)output;
    size_t size = (size_t)in->nb_samples * in->ch_layout.nb_channels * av_get_bytes_per_sample(in->format);
    StereoPlane plane = { in == out ? NULL : in->data[0], in == out ? 0 : size, out->data[0], size };
    return job->process(job->link->dst, plane);
}

bool vse_drop(uint64_t raw)
{
    AVFrame *frame = (AVFrame *)(uintptr_t)raw;
    av_frame_free(&frame);
    return true;
}

bool vse_send(uint64_t raw, uint64_t frame, uint64_t *status)
{
    StereoJob *job = (StereoJob *)(uintptr_t)raw;
    *status = ff_filter_frame(job->link->dst->outputs[0], (AVFrame *)(uintptr_t)frame);
    return true;
}
#elif defined(VIVE_EXTRASTEREO)
static bool extra_plane(AVFilterContext *ctx, StereoPlane plane)
{
    ExtraStereoContext *s = ctx->priv;
    return vive_extrastereo(plane.src, plane.src_size, plane.dst, plane.size,
                            av_float2int(s->mult), s->clip, HAVE_BIGENDIAN);
}

static int filter_frame(AVFilterLink *link, AVFrame *in)
{
    return ff_vive_stereo_frame(link, in, extra_plane);
}
#elif defined(VIVE_STEREOWIDEN)
static bool widen_plane(AVFilterContext *ctx, StereoPlane plane)
{
    StereoWidenContext *s = ctx->priv;
    uint64_t next;
    if (!vive_stereowiden(plane.src, plane.src_size, plane.dst, plane.size,
                          (uint8_t *)s->buffer, (size_t)s->length * sizeof(float),
                          (size_t)(s->cur - s->buffer) * sizeof(float), av_float2int(s->drymix),
                          av_float2int(s->crossfeed), av_float2int(s->feedback), ctx->is_disabled,
                          HAVE_BIGENDIAN, &next))
        return false;
    s->cur = s->buffer + next / sizeof(float);
    return true;
}

static int config_input(AVFilterLink *link)
{
    StereoWidenContext *s = link->dst->priv;
    uint64_t frames;
    if (!vive_stereo_delay_size(av_float2int(s->delay), link->sample_rate, &frames))
        return AVERROR(EINVAL);
    s->length = 2 * frames;
    s->buffer = av_calloc(s->length, sizeof(*s->buffer));
    s->cur = s->buffer;
    return s->buffer ? 0 : AVERROR(ENOMEM);
}

static int filter_frame(AVFilterLink *link, AVFrame *in)
{
    return ff_vive_stereo_frame(link, in, widen_plane);
}
#elif defined(VIVE_HAAS)
static bool haas_parameters(HaasContext *s, int rate, int channel, double delay, double balance,
                            double gain, int phase)
{
    uint64_t samples, left, right;
    if (!vive_haas_delay(rate, av_double2int(delay), &samples) ||
        !vive_haas_balance(av_double2int(balance), av_double2int(gain), phase, &left, &right))
        return false;
    s->delay[channel] = samples;
    s->balance_l[channel] = av_int2double(left);
    s->balance_r[channel] = av_int2double(right);
    return true;
}

static int config_input(AVFilterLink *link)
{
    HaasContext *s = link->dst->priv;
    uint64_t length;
    if (!vive_haas_capacity(link->sample_rate, &length))
        return AVERROR_BUG;
    av_freep(&s->buffer);
    s->buffer = av_calloc(length, sizeof(*s->buffer));
    if (!s->buffer)
        return AVERROR(ENOMEM);
    s->buffer_size = length;
    s->write_ptr = 0;
    return haas_parameters(s, link->sample_rate, 0, s->par_delay0, s->par_balance0, s->par_gain0, s->par_phase0) &&
           haas_parameters(s, link->sample_rate, 1, s->par_delay1, s->par_balance1, s->par_gain1, s->par_phase1)
           ? 0 : AVERROR_BUG;
}

static bool haas_plane(AVFilterContext *ctx, StereoPlane plane)
{
    HaasContext *s = ctx->priv;
    uint64_t next;
    if (!vive_stereo_haas(plane.src, plane.src_size, plane.dst, plane.size,
                          (uint8_t *)s->buffer, s->buffer_size * sizeof(*s->buffer),
                          s->write_ptr, s->delay[0], s->delay[1], s->par_m_source, s->par_middle_phase,
                          av_double2int(s->level_in), av_double2int(s->level_out), av_double2int(s->par_side_gain),
                          av_double2int(s->balance_l[0]), av_double2int(s->balance_l[1]),
                          av_double2int(s->balance_r[0]), av_double2int(s->balance_r[1]), HAVE_BIGENDIAN, &next))
        return false;
    s->write_ptr = next;
    return true;
}

static int filter_frame(AVFilterLink *link, AVFrame *in)
{
    return ff_vive_stereo_frame(link, in, haas_plane);
}
#endif
