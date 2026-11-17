/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <derivative.h>

static AVFilterLink *vdr_link(uint64_t link)
{
    return (AVFilterLink *)(uintptr_t)link;
}

static AVFrame *vdr_frame(uint64_t frame)
{
    return (AVFrame *)(uintptr_t)frame;
}

bool vdr_clear_history(uint64_t link)
{
    ADerivativeContext *s = vdr_link(link)->dst->priv;
    AVFrame *prev = s->prev;
    av_samples_set_silence(prev->extended_data, 0, 1, prev->ch_layout.nb_channels, prev->format);
    return true;
}

bool vdr_make_output(uint64_t link, uint64_t input, uint64_t *output)
{
    AVFrame *in = vdr_frame(input);
    AVFrame *out = ff_get_audio_buffer(vdr_link(link)->dst->outputs[0], in->nb_samples);
    if (!out)
        return false;
    av_frame_copy_props(out, in);
    *output = (uintptr_t)out;
    return true;
}

bool vdr_make_history(uint64_t link)
{
    AVFilterLink *inlink = vdr_link(link);
    ADerivativeContext *s = inlink->dst->priv;
    s->prev = ff_get_audio_buffer(inlink, 1);
    return s->prev != NULL;
}

bool vdr_free(uint64_t raw)
{
    AVFrame *frame = vdr_frame(raw);
    av_frame_free(&frame);
    return true;
}

bool vdr_send(uint64_t link, uint64_t raw, uint64_t *status)
{
    *status = ff_filter_frame(vdr_link(link)->dst->outputs[0], vdr_frame(raw));
    return true;
}

bool vdr_channel(uint64_t link, uint64_t input, uint64_t output, uint64_t channel, uint64_t integral)
{
    AVFrame *in = vdr_frame(input), *out = vdr_frame(output);
    ADerivativeContext *s = vdr_link(link)->dst->priv;
    size_t width = av_get_bytes_per_sample(in->format);
    size_t size = (size_t)in->nb_samples * width;
    return vive_derivative_row(in->extended_data[channel], size, out->extended_data[channel], size,
                               s->prev->extended_data[channel], width, s->format, integral, HAVE_BIGENDIAN);
}

static int config_input(AVFilterLink *inlink)
{
    static const uint8_t formats[] = {
        [AV_SAMPLE_FMT_S16P] = 0, [AV_SAMPLE_FMT_S32P] = 1,
        [AV_SAMPLE_FMT_FLTP] = 2, [AV_SAMPLE_FMT_DBLP] = 3,
    };
    ADerivativeContext *s = inlink->dst->priv;
    s->format = formats[inlink->format];
    s->integral = !strcmp(inlink->dst->filter->name, "aintegral");
    return 0;
}

static int filter_frame(AVFilterLink *inlink, AVFrame *in)
{
    ADerivativeContext *s = inlink->dst->priv;
    uint64_t status;
    if (!vive_derivative_frame((uintptr_t)inlink, (uintptr_t)in, inlink->dst->is_disabled,
                               s->prev != NULL, in->ch_layout.nb_channels, s->integral,
                               AVERROR(ENOMEM), &status))
        return AVERROR_BUG;
    return (int)(int64_t)status;
}
