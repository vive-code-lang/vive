/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "audio_frames.h"

static APadContext *vaf_padding(uint64_t raw)
{
    return ((AVFilterContext *)(uintptr_t)raw)->priv;
}
bool vaf_pad_eof(uint64_t ctx)
{
    vaf_padding(ctx)->eof = 1;
    return true;
}
bool vaf_whole_left(uint64_t ctx, uint64_t remaining, uint64_t count)
{
    vaf_padding(ctx)->whole_len_left = (int64_t)remaining;
    av_log((void *)(uintptr_t)ctx, AV_LOG_DEBUG, "n_out:%d whole_len_left:%"PRId64"\n",
           (int)count, (int64_t)remaining);
    return true;
}
bool vaf_pad_start(uint64_t ctx, uint64_t remaining)
{
    APadContext *s = vaf_padding(ctx);
    s->pad_len = s->pad_len_left = (int64_t)remaining;
    return true;
}
bool vaf_pad_left(uint64_t ctx, uint64_t remaining, uint64_t count)
{
    vaf_padding(ctx)->pad_len_left = (int64_t)remaining;
    av_log((void *)(uintptr_t)ctx, AV_LOG_DEBUG, "padding n_out:%d pad_len_left:%"PRId64"\n",
           (int)count, (int64_t)remaining);
    return true;
}
bool vaf_next_pts(uint64_t ctx, uint64_t pts)
{
    vaf_padding(ctx)->next_pts = (int64_t)pts;
    return true;
}

static av_cold int init(AVFilterContext *ctx)
{
    APadContext *s = ctx->priv;
    uint64_t pts;
    if (!vive_af_pad_init(s->whole_len, s->pad_len, &pts)) {
        av_log(ctx, AV_LOG_ERROR, "Both whole and pad length are set, this is not possible\n");
        return AVERROR(EINVAL);
    }
    s->next_pts = (int64_t)pts;
    return 0;
}

static int config_output(AVFilterLink *out)
{
    APadContext *s = out->src->priv;
    uint64_t padding, whole;
    if (!vive_af_pad_config(s->pad_len, s->whole_len, s->pad_dur, s->whole_dur,
                            out->sample_rate, &padding, &whole))
        return AVERROR_BUG;
    s->pad_len = s->pad_len_left = (int64_t)padding;
    s->whole_len = s->whole_len_left = (int64_t)whole;
    return 0;
}

static int activate(AVFilterContext *ctx)
{
    APadContext *s = ctx->priv;
    uint64_t ret;
    return ff_vive_audio_result(vive_af_pad_activate((uintptr_t)ctx, s->eof, ctx->is_disabled, s->packet_size,
                                s->pad_len, s->pad_len_left, s->whole_len, s->whole_len_left,
                                s->next_pts, AVERROR_EOF, FFERROR_NOT_READY, AVERROR(ENOMEM), &ret), &ret);
}
