/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "source_link.h"

static av_cold int config_props(AVFilterLink *out)
{
    ANoiseSrcContext *s = out->src->priv;
    uint8_t workspace[88], digest[16];
    uint64_t seed;
    if (!vive_source_noise_seed(s->rng, sizeof(s->rng), s->history, sizeof(s->history),
                                workspace, sizeof(workspace), digest, sizeof(digest), s->seed,
                                av_double2int(s->amplitude), av_double2int(s->density), s->color, &seed))
        return AVERROR_BUG;
    s->seed = seed;
    return ff_vive_source_clock(&s->duration, s->sample_rate, VSS_NOISE);
}

static bool vss_noise(AVFilterContext *ctx, AVFrame *frame)
{
    static ViveNoisePlane *const filters[] = {
        [NM_WHITE] = vive_source_noise_white, [NM_PINK] = vive_source_noise_pink,
        [NM_BROWN] = vive_source_noise_brown, [NM_BLUE] = vive_source_noise_blue,
        [NM_VIOLET] = vive_source_noise_violet, [NM_VELVET] = vive_source_noise_velvet,
    };
    ANoiseSrcContext *s = ctx->priv;
    return filters[s->color](s->rng, sizeof(s->rng), s->history, sizeof(s->history),
                             frame->data[0], (size_t)frame->nb_samples * sizeof(double),
                             av_double2int(s->amplitude), HAVE_BIGENDIAN);
}

static int activate(AVFilterContext *ctx)
{
    ANoiseSrcContext *s = ctx->priv;
    return vss_activate(ctx, &s->pts, s->duration, s->nb_samples, VSS_NOISE, vss_noise);
}
