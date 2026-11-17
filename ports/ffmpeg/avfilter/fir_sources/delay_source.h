/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "fir_sources.h"
#include "vive_fir_adapter.h"
#include "libavutil/intfloat.h"

typedef struct ViveDelayFrame {
    AFDelaySrcContext *s;
    AVFrame *frame;
} ViveDelayFrame;

VIVE_FIR_HOST(fir_coeff)

bool vfdelay_first(uint64_t host, uint64_t start)
{
    ViveDelayFrame *q = (ViveDelayFrame *)(uintptr_t)host;
    return vive_delay_impulse(q->frame->extended_data[0], (size_t)q->frame->nb_samples * sizeof(float),
                              av_double2int(q->s->delay), start, q->s->nb_taps, HAVE_BIGENDIAN);
}
bool vfdelay_copy(uint64_t host, uint64_t channel)
{
    AVFrame *frame = ((ViveDelayFrame *)(uintptr_t)host)->frame;
    size_t size = (size_t)frame->nb_samples * sizeof(float);
    return vive_fir_coeff_copy(frame->extended_data[0], size, frame->extended_data[channel], size, 0);
}
static bool vfd_render(AVFilterContext *ctx, AVFrame *frame, uint64_t start)
{
    ViveDelayFrame run = { ctx->priv, frame };
    return vive_delay_frame((uintptr_t)&run, start, frame->ch_layout.nb_channels);
}
VIVE_FIR_SOURCE(vfdelay, fir_coeff, AFDelaySrcContext, nb_taps, &s->chlayout, 1, vfd_render)

static int config_output(AVFilterLink *out)
{
    AFDelaySrcContext *s = out->src->priv;
    uint64_t taps;
    if (!vive_delay_taps(av_double2int(s->delay), s->nb_taps, &taps))
        return AVERROR_BUG;
    s->nb_taps = taps;
    out->sample_rate = s->sample_rate;
    s->pts = 0;
    return 0;
}
