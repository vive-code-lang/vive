/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "amplitude_adapter.h"

bool vamp_sine32(uint64_t input, uint64_t *result)
{
    *result = av_float2int(sinf(av_int2float(input)));
    return true;
}

bool vamp_sine64(uint64_t input, uint64_t *result)
{
    *result = av_double2int(sin(av_int2double(input)));
    return true;
}

static bool contrast_plane(AVFilterLink *link, const AVFrame *in, AVFrame *out, unsigned plane)
{
    AudioContrastContext *s = link->dst->priv;
    int channels = av_sample_fmt_is_planar(in->format) ? 1 : in->ch_layout.nb_channels;
    int width = av_get_bytes_per_sample(in->format);
    size_t size = (size_t)in->nb_samples * channels * width;
    return vive_contrast_row(in == out ? NULL : in->extended_data[plane], in == out ? 0 : size,
                             out->extended_data[plane], size, av_float2int(s->contrast),
                             width == 8, HAVE_BIGENDIAN);
}

static int filter_frame(AVFilterLink *link, AVFrame *in)
{
    unsigned planes = av_sample_fmt_is_planar(in->format) ? in->ch_layout.nb_channels : 1;
    return ff_vive_amplitude_frame(link, in, link->dst->outputs[0], planes, contrast_plane);
}
