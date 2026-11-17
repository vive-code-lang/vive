/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "meter.h"
#include "libavutil/intfloat.h"

static AVFilterContext *dr_context(uint64_t ctx)
{
    return (AVFilterContext *)(uintptr_t)ctx;
}

bool vdr_inspect_channel(uint64_t ctx, uint64_t raw, uint64_t ch, uint64_t plane,
                         uint64_t first, uint64_t step, uint64_t items,
                         uint64_t window, uint64_t big)
{
    const AVFrame *frame = (AVFrame *)(uintptr_t)raw;
    DRMeterContext *s = dr_context(ctx)->priv;
    return vive_drmeter_row(frame->extended_data[plane], items * step * sizeof(float),
                            s->states + ch * s->stride, s->stride, first, step, items, window, big);
}

bool vdr_send_frame(uint64_t ctx, uint64_t raw, uint64_t *status)
{
    *status = ff_filter_frame(dr_context(ctx)->outputs[0], (AVFrame *)(uintptr_t)raw);
    return true;
}

bool vdr_free_frame(uint64_t raw)
{
    AVFrame *frame = (AVFrame *)(uintptr_t)raw;
    av_frame_free(&frame);
    return true;
}

bool vdr_no_data(uint64_t ctx)
{
    av_log(dr_context(ctx), AV_LOG_INFO, "No data, dynamic range not measurable\n");
    return true;
}

bool vdr_print_channel(uint64_t ctx, uint64_t number, uint64_t bits)
{
    av_log(dr_context(ctx), AV_LOG_INFO, "Channel %d: DR: %g\n", (int)number, av_int2float((uint32_t)bits));
    return true;
}

bool vdr_print_overall(uint64_t ctx, uint64_t bits)
{
    av_log(dr_context(ctx), AV_LOG_INFO, "Overall DR: %g\n", av_int2float((uint32_t)bits));
    return true;
}

static int config_output(AVFilterLink *outlink)
{
    DRMeterContext *s = outlink->src->priv;
    uint64_t window, stride;
    if (!vive_drmeter_config(av_double2int(s->time_constant), outlink->sample_rate, &window, &stride))
        return AVERROR_BUG;
    s->states = av_calloc(outlink->ch_layout.nb_channels, stride);
    if (!s->states)
        return AVERROR(ENOMEM);
    s->nb_channels = outlink->ch_layout.nb_channels;
    s->tc_samples = (int64_t)window;
    s->stride = stride;
    return 0;
}

static int filter_frame(AVFilterLink *inlink, AVFrame *buf)
{
    AVFilterContext *ctx = inlink->dst;
    const DRMeterContext *s = ctx->priv;
    uint64_t status;
    if (!vive_drmeter_frame((uintptr_t)ctx, (uintptr_t)buf, buf->nb_samples, s->nb_channels,
                            av_sample_fmt_is_planar(buf->format), s->tc_samples, HAVE_BIGENDIAN, &status))
        return AVERROR_BUG;
    return (int)(int64_t)status;
}

static av_cold void uninit(AVFilterContext *ctx)
{
    DRMeterContext *s = ctx->priv;
    vive_drmeter_report((uintptr_t)ctx, s->states, (size_t)s->nb_channels * s->stride, s->nb_channels, s->stride);
    av_freep(&s->states);
}
