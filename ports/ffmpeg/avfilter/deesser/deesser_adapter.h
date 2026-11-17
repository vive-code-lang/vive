/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2018 Chris Johnson. See LICENSE. */
#include "amplitude_adapter.h"
#include "deesser.h"

bool vde_power(uint64_t base, uint64_t exponent, uint64_t *bits)
{
    *bits = av_double2int(pow(av_int2double(base), av_int2double(exponent)));
    return true;
}

static int config_input(AVFilterLink *in)
{
    DeesserContext *s = in->dst->priv;
    size_t channels = in->ch_layout.nb_channels;
    uint8_t (*storage)[48] = av_calloc(channels, sizeof(*storage));
    if (!storage)
        return AVERROR(ENOMEM);
    if (!vive_deesser_init((uint8_t *)storage, channels * sizeof(*storage), channels)) {
        av_free(storage);
        return AVERROR_BUG;
    }
    av_free(s->chan);
    s->chan = storage;
    return 0;
}

static bool deesser_plane(AVFilterLink *link, const AVFrame *in, AVFrame *out, unsigned channel)
{
    AVFilterContext *ctx = link->dst;
    DeesserContext *s = ctx->priv;
    const uint8_t *src = in->extended_data[channel];
    uint8_t *dst = out->extended_data[channel];
    size_t size = in->nb_samples * sizeof(double);
    return vive_deesser_row(src == dst ? NULL : src, src == dst ? 0 : size, dst, size,
                            s->chan[channel], sizeof(*s->chan), link->sample_rate,
                            av_double2int(s->intensity), av_double2int(s->max), av_double2int(s->frequency),
                            ctx->is_disabled, s->mode, HAVE_BIGENDIAN);
}

static int filter_frame(AVFilterLink *inlink, AVFrame *in)
{
    return ff_vive_amplitude_frame(inlink, in, inlink->dst->outputs[0],
                                   inlink->ch_layout.nb_channels, deesser_plane);
}
