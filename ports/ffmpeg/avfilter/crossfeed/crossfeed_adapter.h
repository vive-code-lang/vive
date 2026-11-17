/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "crossfeed.h"
#include "libavutil/intfloat.h"

#define VIVE_CROSSFEED_FRAME_IMPLEMENTATION
#include "crossfeed_frame_io.h"
#undef VIVE_CROSSFEED_FRAME_IMPLEMENTATION

#define VXF_MATH(name, operation)                           \
    bool name(uint64_t input, uint64_t *result)             \
    {                                                       \
        *result = av_double2int(operation(av_int2double(input))); \
        return true;                                        \
    }
VXF_MATH(vxf_sin, sin)
VXF_MATH(vxf_cos, cos)
VXF_MATH(vxf_sqrt, sqrt)
VXF_MATH(vxf_exp10, ff_exp10)
#undef VXF_MATH

bool vxf_tune(uint64_t link)
{
    AVFilterLink *inlink = (AVFilterLink *)(uintptr_t)link;
    CrossfeedContext *s = inlink->dst->priv;
    return vive_crossfeed_coefficients(s->coefficients, sizeof(s->coefficients),
                                       av_double2int(s->strength), av_double2int(s->range),
                                       av_double2int(s->slope), av_double2int(inlink->sample_rate),
                                       HAVE_BIGENDIAN);
}

bool vxf_reserve(uint64_t link, uint64_t size)
{
    AVFilterLink *inlink = (AVFilterLink *)(uintptr_t)link;
    CrossfeedContext *s = inlink->dst->priv;
    s->work = av_calloc(size, 6 * sizeof(double));
    if (!s->work)
        return false;
    s->block_samples = size;
    return true;
}

bool vcf_process_row(uint64_t link, uint64_t input, uint64_t output, uint64_t eof)
{
    AVFilterLink *inlink = (AVFilterLink *)(uintptr_t)link;
    AVFrame *in = (AVFrame *)(uintptr_t)input, *out = (AVFrame *)(uintptr_t)output;
    CrossfeedContext *s = inlink->dst->priv;
    size_t stereo = 2 * sizeof(double);
    return vive_crossfeed_samples(in == out ? NULL : in->data[0],
                                  in == out ? 0 : stereo * in->nb_samples,
                                  s->coefficients, sizeof(s->coefficients),
                                  out->data[0], stereo * out->nb_samples, s->state, sizeof(s->state),
                                  s->work, s->block_samples * 6 * sizeof(double),
                                  av_double2int(s->level_in), av_double2int(s->level_out),
                                  eof, inlink->dst->is_disabled, HAVE_BIGENDIAN);
}

static int crossfeed_configure(AVFilterLink *link, int prior)
{
    CrossfeedContext *s = link->dst->priv;
    uint64_t status;
    if (!vive_crossfeed_setup((uintptr_t)link, prior, s->block_samples, s->block_size,
                              AVERROR(ENOMEM), &status))
        return AVERROR_BUG;
    return (int)(int64_t)status;
}

static int config_input(AVFilterLink *link)
{
    return crossfeed_configure(link, 0);
}

static int process_command(AVFilterContext *ctx, const char *cmd, const char *args,
                           char *res, int res_len, int flags)
{
    int ret = ff_filter_process_command(ctx, cmd, args, res, res_len, flags);
    return crossfeed_configure(ctx->inputs[0], ret);
}

static av_cold void uninit(AVFilterContext *ctx)
{
    CrossfeedContext *s = ctx->priv;
    av_freep(&s->work);
}
