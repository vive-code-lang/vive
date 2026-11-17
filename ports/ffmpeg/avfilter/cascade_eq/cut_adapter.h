/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "cascade.h"
#include "libavutil/intfloat.h"

typedef ASuperCutContext CascadeContext;
#define EQ_HOST(name) veq_cut_##name
#define EQ_WORKER(name) vive_cascade_cut_##name
#define EQ_CAPACITY 10

static int cascade_stages(const CascadeContext *s) { return s->filter_count; }
static int cascade_bypass(const CascadeContext *s) { return s->bypass; }

static int get_coeffs(AVFilterContext *ctx)
{
    CascadeContext *s = ctx->priv;
    const char *name = ctx->filter->name;
    unsigned mode = !strcmp(name, "asubcut") ? 0 : !strcmp(name, "asupercut") ? 1 :
                    !strcmp(name, "asuperpass") ? 2 : 3;
    double quality[EQ_CAPACITY];
    uint64_t stages, bypass;
    if (!vive_cascade_cut_config((uint8_t *)s->coeffs, sizeof(s->coeffs), (uint8_t *)quality, sizeof(quality), mode,
                                 ctx->inputs[0]->sample_rate, s->order, av_double2int(s->cutoff),
                                 av_double2int(s->qfactor), s->filter_count, HAVE_BIGENDIAN, &stages, &bypass))
        return AVERROR_BUG;
    s->filter_count = stages;
    s->bypass = bypass;
    return 0;
}

#include "frame_adapter.h"
