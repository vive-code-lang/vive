/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "audio_frames.h"

bool vaf_all_rates(uint64_t raw, uint64_t *ret)
{
    AVFilterFormatsConfig *cfg = (AVFilterFormatsConfig *)(uintptr_t)raw;
    *ret = ff_formats_ref(ff_all_samplerates(), &cfg->samplerates);
    return true;
}
bool vaf_one_rate(uint64_t raw, uint64_t rate, uint64_t *ret)
{
    AVFilterFormatsConfig *cfg = (AVFilterFormatsConfig *)(uintptr_t)raw;
    const int rates[] = { (int)rate, -1 };
    *ret = ff_formats_ref(ff_make_format_list(rates), &cfg->samplerates);
    return true;
}
bool vaf_rate_stamp(uint64_t raw, uint64_t rate, uint64_t pts)
{
    AVFrame *frame = (AVFrame *)(uintptr_t)raw;
    frame->sample_rate = rate;
    frame->pts = (int64_t)pts;
    return true;
}

static av_cold int query_formats(const AVFilterContext *ctx, AVFilterFormatsConfig **in, AVFilterFormatsConfig **out)
{
    const ASetRateContext *s = ctx->priv;
    uint64_t ret;
    return vive_af_rate_formats((uintptr_t)in[0], (uintptr_t)out[0], s->sample_rate, &ret)
           ? (int)ret : AVERROR_BUG;
}

static av_cold int config_props(AVFilterLink *out)
{
    AVFilterContext *ctx = out->src;
    AVFilterLink *in = ctx->inputs[0];
    ASetRateContext *s = ctx->priv;
    uint64_t num, den, rescale, warn;
    if (!vive_af_rate_clock(in->time_base.num, in->time_base.den, in->sample_rate,
                            out->sample_rate, s->rescale_pts, &num, &den, &rescale, &warn))
        return AVERROR_BUG;
    out->time_base = (AVRational){ (int)num, (int)den };
    s->rescale_pts = rescale;
    if (warn)
        av_log(ctx, AV_LOG_WARNING, "Time base is inaccurate\n");
    return 0;
}

static int filter_frame(AVFilterLink *in, AVFrame *frame)
{
    AVFilterContext *ctx = in->dst;
    ASetRateContext *s = ctx->priv;
    uint64_t ret;
    return ff_vive_audio_result(vive_af_rate_frame((uintptr_t)ctx, (uintptr_t)frame, frame->pts, s->rescale_pts,
                              in->sample_rate, ctx->outputs[0]->sample_rate, &ret), &ret);
}
