/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "amplitude_adapter.h"

static av_cold int init(AVFilterContext *ctx)
{
    DCShiftContext *s = ctx->priv;
    uint64_t raw;
    if (!vive_dcshift_threshold(av_double2int(s->dcshift), av_double2int(s->limitergain), &raw))
        return AVERROR_BUG;
    s->limiterthreshold = av_int2double(raw);
    return 0;
}

static bool dcshift_plane(AVFilterLink *link, const AVFrame *in, AVFrame *out, unsigned plane)
{
    DCShiftContext *s = link->dst->priv;
    size_t size = (size_t)in->nb_samples * sizeof(int32_t);
    return vive_dcshift_row(in == out ? NULL : in->extended_data[plane], in == out ? 0 : size,
                            out->extended_data[plane], size, av_double2int(s->dcshift),
                            av_double2int(s->limitergain), av_double2int(s->limiterthreshold),
                            HAVE_BIGENDIAN);
}

static int filter_frame(AVFilterLink *link, AVFrame *in)
{
    return ff_vive_amplitude_frame(link, in, link->dst->outputs[0], link->ch_layout.nb_channels, dcshift_plane);
}
