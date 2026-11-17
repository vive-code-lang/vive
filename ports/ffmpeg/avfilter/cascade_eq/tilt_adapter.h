/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "cascade.h"
#include "libavutil/intfloat.h"

typedef ATiltContext CascadeContext;
#define EQ_HOST(name) veq_tilt_##name
#define EQ_WORKER(name) vive_cascade_tilt_##name
#define EQ_CAPACITY MAX_ORDER

static int cascade_stages(const CascadeContext *s) { return s->order; }
static int cascade_bypass(const CascadeContext *s) { return 0; }

static int get_coeffs(AVFilterContext *ctx)
{
    CascadeContext *s = ctx->priv;
    return vive_cascade_tilt_config((uint8_t *)s->coeffs, sizeof(s->coeffs), ctx->inputs[0]->sample_rate,
                                    s->order, av_double2int(s->freq), av_double2int(s->width),
                                    av_double2int(s->slope), HAVE_BIGENDIAN) ? 0 : AVERROR_BUG;
}

#include "frame_adapter.h"
