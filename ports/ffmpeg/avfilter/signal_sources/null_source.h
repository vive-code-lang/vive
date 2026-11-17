/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "source_link.h"

static av_cold int config_props(AVFilterLink *out)
{
    ANullContext *s = out->src->priv;
    return ff_vive_source_clock(&s->duration, s->sample_rate, VSS_SILENCE);
}

static int activate(AVFilterContext *ctx)
{
    ANullContext *s = ctx->priv;
    return vss_activate(ctx, &s->pts, s->duration, s->nb_samples, VSS_SILENCE, NULL);
}
