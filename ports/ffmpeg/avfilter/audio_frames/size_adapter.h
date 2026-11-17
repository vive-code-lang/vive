/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "audio_frames.h"

bool vaf_size_options(uint64_t raw, uint64_t *disabled, uint64_t *goal, uint64_t *pad)
{
    AVFilterContext *ctx = (AVFilterContext *)(uintptr_t)raw;
    ASNSContext *s = ctx->priv;
    *disabled = ctx->is_disabled;
    *goal = s->nb_out_samples;
    *pad = s->pad;
    return true;
}

static int activate(AVFilterContext *ctx)
{
    uint64_t ret;
    return ff_vive_audio_result(vive_af_size_activate((uintptr_t)ctx, FFERROR_NOT_READY, AVERROR(ENOMEM), &ret), &ret);
}
