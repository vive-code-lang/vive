/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "hilbert_source.h"
#include "vive_fir_adapter.h"
VIVE_FIR_HOST(hilbertsrc)
VIVE_FIR_TABLE_SOURCE(hilbertsrc, hilbertsrc, HilbertContext, nb_taps, taps)

static av_cold int init(AVFilterContext *ctx)
{
    HilbertContext *s = ctx->priv;
    if (!vive_hilbert_odd(s->nb_taps)) {
        av_log(ctx, AV_LOG_ERROR, "Number of taps %d must be odd length.\n", s->nb_taps);
        return AVERROR(EINVAL);
    }
    return 0;
}

static av_cold int config_props(AVFilterLink *out)
{
    HilbertContext *s = out->src->priv;
    size_t size = (size_t)s->nb_taps * sizeof(float);
    s->taps = av_malloc(size);
    if (!s->taps)
        return AVERROR(ENOMEM);
    if (!vive_hilbert_impulse((uint8_t *)s->taps, size, s->win_func, HAVE_BIGENDIAN))
        return AVERROR_BUG;
    s->pts = 0;
    return 0;
}
