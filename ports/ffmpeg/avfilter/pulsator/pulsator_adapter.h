/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "pulsator.h"
#include "libavutil/intfloat.h"

typedef struct PulsatorQuery {
    const AVFilterContext *ctx;
    AVFilterFormatsConfig **in, **out;
} PulsatorQuery;

static AVFilterLink *vpu_link(uint64_t raw) { return (AVFilterLink *)(uintptr_t)raw; }
static AVFrame *vpu_frame(uint64_t raw) { return (AVFrame *)(uintptr_t)raw; }

bool vpu_format(uint64_t raw, uint64_t *status)
{
    PulsatorQuery *q = (PulsatorQuery *)(uintptr_t)raw;
    static const enum AVSampleFormat formats[] = { AV_SAMPLE_FMT_DBL, AV_SAMPLE_FMT_NONE };
    *status = ff_set_sample_formats_from_list2(q->ctx, q->in, q->out, formats);
    return true;
}

bool vpu_stereo(uint64_t raw, uint64_t *status)
{
    PulsatorQuery *q = (PulsatorQuery *)(uintptr_t)raw;
    static const AVChannelLayout layouts[] = { AV_CHANNEL_LAYOUT_STEREO, { .nb_channels = 0 } };
    *status = ff_set_common_channel_layouts_from_list2(q->ctx, q->in, q->out, layouts);
    return true;
}

bool vpu_output(uint64_t link, uint64_t input, uint64_t *raw)
{
    AVFrame *in = vpu_frame(input), *out = ff_get_audio_buffer(vpu_link(link), in->nb_samples);
    if (!out)
        return false;
    av_frame_copy_props(out, in);
    *raw = (uintptr_t)out;
    return true;
}

bool vpu_render(uint64_t raw, uint64_t input, uint64_t output)
{
    AVFilterLink *link = vpu_link(raw);
    AudioPulsatorContext *s = link->dst->priv;
    AVFrame *in = vpu_frame(input), *out = vpu_frame(output);
    size_t bytes = (size_t)in->nb_samples * 2 * sizeof(double);
    const uint8_t *src = in == out ? NULL : in->data[0];
    return vive_pulsator_samples(src, src ? bytes : 0, out->data[0], bytes, s->mode, s->phase,
                                 s->frequency, link->sample_rate, av_double2int(s->offset_l),
                                 av_double2int(s->offset_r), av_double2int(s->pwidth), av_double2int(s->amount),
                                 av_double2int(s->level_in), av_double2int(s->level_out), HAVE_BIGENDIAN, &s->phase);
}

bool vpu_free(uint64_t raw)
{
    AVFrame *frame = vpu_frame(raw);
    av_frame_free(&frame);
    return true;
}

bool vpu_send(uint64_t link, uint64_t raw, uint64_t *status)
{
    *status = ff_filter_frame(vpu_link(link)->dst->outputs[0], vpu_frame(raw));
    return true;
}

static int filter_frame(AVFilterLink *link, AVFrame *in)
{
    uint64_t status;
    return vive_pulsator_frame((uintptr_t)link, (uintptr_t)in, av_frame_is_writable(in), AVERROR(ENOMEM), &status)
           ? (int)(int64_t)status : AVERROR_BUG;
}

static int query_formats(const AVFilterContext *ctx, AVFilterFormatsConfig **in, AVFilterFormatsConfig **out)
{
    PulsatorQuery q = { ctx, in, out };
    uint64_t status;
    return vive_pulsator_formats((uintptr_t)&q, &status) ? (int)(int64_t)status : AVERROR_BUG;
}

static int config_input(AVFilterLink *link)
{
    AudioPulsatorContext *s = link->dst->priv;
    return vive_pulsator_frequency(s->timing, av_double2int(s->bpm), s->ms,
                                   av_double2int(s->hertz), &s->frequency) ? 0 : AVERROR_BUG;
}
