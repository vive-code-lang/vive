/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <virtualbass.h>
#include "libavutil/intfloat.h"

typedef struct BassFormats {
    const AVFilterContext *ctx;
    AVFilterFormatsConfig **in, **out;
} BassFormats;

bool vbs_format(uint64_t raw, uint64_t *code)
{
    static const enum AVSampleFormat formats[] = { AV_SAMPLE_FMT_DBLP, AV_SAMPLE_FMT_NONE };
    BassFormats *q = (BassFormats *)(uintptr_t)raw;
    *code = ff_set_sample_formats_from_list2(q->ctx, q->in, q->out, formats);
    return true;
}

bool vbs_layout(uint64_t raw, uint64_t output, uint64_t channels, uint64_t mask, uint64_t *code)
{
    BassFormats *q = (BassFormats *)(uintptr_t)raw;
    AVChannelLayout layout = AV_CHANNEL_LAYOUT_MASK((int)channels, mask);
    AVFilterChannelLayouts *list = NULL;
    int ret = ff_add_channel_layout(&list, &layout);
    if (ret >= 0)
        ret = ff_channel_layouts_ref(list, &(output ? q->out : q->in)[0]->channel_layouts);
    *code = ret;
    return true;
}

static int query_formats(const AVFilterContext *ctx, AVFilterFormatsConfig **in,
                         AVFilterFormatsConfig **out)
{
    BassFormats q = { ctx, in, out };
    uint64_t status;
    return vive_virtualbass_formats((uintptr_t)&q, &status) ? (int)(int64_t)status : AVERROR_BUG;
}

static int config_input(AVFilterLink *link)
{
    AudioVirtualBassContext *s = link->dst->priv;
    return vive_virtualbass_coefficients(s->coefficients, sizeof(s->coefficients),
                                         av_double2int(s->cutoff), link->sample_rate,
                                         HAVE_BIGENDIAN) ? 0 : AVERROR_BUG;
}

static AVFrame *vbs_avframe(uint64_t frame)
{
    return (AVFrame *)(uintptr_t)frame;
}

static AVFilterContext *vbs_context(uint64_t link)
{
    return ((AVFilterLink *)(uintptr_t)link)->dst;
}

bool vbs_allocate(uint64_t link, uint64_t input, uint64_t *raw)
{
    AVFrame *in = vbs_avframe(input);
    AVFrame *out = ff_get_audio_buffer(vbs_context(link)->outputs[0], in->nb_samples);
    if (!out)
        return false;
    av_frame_copy_props(out, in);
    *raw = (uintptr_t)out;
    return true;
}

bool vbs_process(uint64_t link, uint64_t input, uint64_t output)
{
    AudioVirtualBassContext *s = vbs_context(link)->priv;
    AVFrame *in = vbs_avframe(input), *out = vbs_avframe(output);
    size_t bytes = (size_t)in->nb_samples * sizeof(double);
    return vive_virtualbass_samples(in->extended_data[0], bytes, in->extended_data[1], bytes,
                                    s->coefficients, sizeof(s->coefficients),
                                    out->extended_data[0], bytes, out->extended_data[1], bytes,
                                    out->extended_data[2], bytes, s->history, sizeof(s->history),
                                    av_double2int(s->strength), HAVE_BIGENDIAN);
}

bool vbs_free(uint64_t raw)
{
    AVFrame *frame = vbs_avframe(raw);
    av_frame_free(&frame);
    return true;
}

bool vbs_send(uint64_t link, uint64_t raw, uint64_t *status)
{
    *status = ff_filter_frame(vbs_context(link)->outputs[0], vbs_avframe(raw));
    return true;
}

static int filter_frame(AVFilterLink *link, AVFrame *in)
{
    uint64_t status;
    return vive_virtualbass_frame((uintptr_t)link, (uintptr_t)in, AVERROR(ENOMEM), &status)
        ? (int)(int64_t)status : AVERROR_BUG;
}
