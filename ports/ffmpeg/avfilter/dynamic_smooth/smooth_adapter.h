/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "smooth.h"
#include "libavutil/intfloat.h"

static AVFilterContext *vds_context(uint64_t link)
{
    return ((AVFilterLink *)(uintptr_t)link)->dst;
}

static AVFrame *vds_frame(uint64_t raw) { return (AVFrame *)(uintptr_t)raw; }

bool vds_allocate(uint64_t link, uint64_t input, uint64_t *raw)
{
    AVFrame *in = vds_frame(input);
    AVFrame *out = ff_get_audio_buffer(vds_context(link)->outputs[0], in->nb_samples);
    if (!out)
        return false;
    av_frame_copy_props(out, in);
    *raw = (uintptr_t)out;
    return true;
}

bool vds_plane(uint64_t link, uint64_t input, uint64_t output, uint64_t channel,
               uint64_t wc, uint64_t sensitivity, uint64_t disabled)
{
    AudioDynamicSmoothContext *s = vds_context(link)->priv;
    AVFrame *in = vds_frame(input), *out = vds_frame(output);
    size_t bytes = (size_t)out->nb_samples * sizeof(double);
    return vive_dynamic_smooth_row(in == out ? NULL : in->extended_data[channel], in == out ? 0 : bytes,
                                   out->extended_data[channel], bytes, s->coeffs->extended_data[channel],
                                   3 * sizeof(double), wc, sensitivity, disabled, HAVE_BIGENDIAN);
}

bool vds_free(uint64_t raw)
{
    AVFrame *frame = vds_frame(raw);
    av_frame_free(&frame);
    return true;
}

bool vds_send(uint64_t link, uint64_t raw, uint64_t *status)
{
    *status = ff_filter_frame(vds_context(link)->outputs[0], vds_frame(raw));
    return true;
}

static int filter_frame(AVFilterLink *inlink, AVFrame *in)
{
    AVFilterContext *ctx = inlink->dst;
    AudioDynamicSmoothContext *s = ctx->priv;
    uint64_t status;
    if (!vive_dynamic_smooth_frame((uintptr_t)inlink, (uintptr_t)in, av_frame_is_writable(in),
                                   in->ch_layout.nb_channels, av_double2int(s->basefreq), in->sample_rate,
                                   av_double2int(s->sensitivity), ctx->is_disabled, AVERROR(ENOMEM), &status))
        return AVERROR_BUG;
    return (int)(int64_t)status;
}
