/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "silence.h"
#include "libavutil/intfloat.h"

typedef struct SilenceCall {
    AVFilterContext *ctx;
    AVFrame *frame;
    AVRational time_base;
} SilenceCall;

bool vsi_classify(uint64_t key, uint64_t ch, uint64_t first, uint64_t count, uint64_t cutoff, uint64_t *bits)
{
    SilenceCall *call = (SilenceCall *)(uintptr_t)key;
    SilenceDetectContext *s = call->ctx->priv;
    AVFrame *frame = call->frame;
    int planar = av_sample_fmt_is_planar(frame->format);
    size_t stride = planar ? 1 : frame->ch_layout.nb_channels;
    size_t length = (size_t)frame->nb_samples * stride * av_get_bytes_per_sample(frame->format);
    return vive_silence_mask(frame->extended_data[planar ? ch : 0], length, s->kind, cutoff,
                             first * stride + (planar ? 0 : ch), stride, count, HAVE_BIGENDIAN, bits);
}

bool vsi_publish(uint64_t key, uint64_t event, uint64_t channel, uint64_t stamp, uint64_t span)
{
    SilenceCall *call = (SilenceCall *)(uintptr_t)key;
    AVRational *tb = &call->time_base;
    if (call->frame) {
        set_meta(call->frame, channel, event ? "silence_end" : "silence_start",
                 av_ts2timestr((int64_t)stamp, tb));
        if (event)
            set_meta(call->frame, channel, "silence_duration", av_ts2timestr((int64_t)span, tb));
    }
    if (channel)
        av_log(call->ctx, AV_LOG_INFO, "channel: %d | ", (int)channel - 1);
    if (event)
        av_log(call->ctx, AV_LOG_INFO, "silence_end: %s | silence_duration: %s\n",
               av_ts2timestr((int64_t)stamp, tb), av_ts2timestr((int64_t)span, tb));
    else
        av_log(call->ctx, AV_LOG_INFO, "silence_start: %s\n", av_ts2timestr((int64_t)stamp, tb));
    return true;
}

bool vsi_forward(uint64_t key, uint64_t *status)
{
    SilenceCall *call = (SilenceCall *)(uintptr_t)key;
    *status = ff_filter_frame(call->ctx->outputs[0], call->frame);
    return true;
}

static int config_input(AVFilterLink *link)
{
    static const unsigned kinds[] = {
        [AV_SAMPLE_FMT_S16] = 0, [AV_SAMPLE_FMT_S32] = 1,
        [AV_SAMPLE_FMT_FLT] = 2, [AV_SAMPLE_FMT_DBL] = 3,
    };
    SilenceDetectContext *s = link->dst->priv;
    uint64_t duration, bytes;
    s->channels = link->ch_layout.nb_channels;
    s->kind = kinds[av_get_packed_sample_fmt(link->format)];
    if (!vive_silence_config(s->kind, av_double2int(s->noise), s->duration, link->sample_rate,
                             s->channels, &s->cutoff, &duration, &bytes))
        return AVERROR_BUG;
    s->noise = av_int2double(s->cutoff);
    s->duration = duration;
    av_freep(&s->state);
    if (bytes > SIZE_MAX)
        return AVERROR(ENOMEM);
    s->state_len = bytes;
    s->state = av_mallocz(s->state_len);
    return s->state ? 0 : AVERROR(ENOMEM);
}

static int filter_frame(AVFilterLink *link, AVFrame *frame)
{
    SilenceDetectContext *s = link->dst->priv;
    SilenceCall call = { link->dst, frame, link->time_base };
    uint64_t end, status;
    int previous = s->last_sample_rate;
    s->last_sample_rate = link->sample_rate;
    s->time_base = link->time_base;
    if (!vive_silence_frame((uintptr_t)&call, s->state, s->state_len,
                            s->channels, s->mono, frame->nb_samples, link->sample_rate, previous,
                            frame->pts, link->time_base.num, link->time_base.den, s->duration,
                            s->kind, s->cutoff, &end, &status)) {
        av_frame_free(&frame);
        return AVERROR_BUG;
    }
    s->frame_end = (int64_t)end;
    return (int)(int64_t)status;
}

static av_cold void uninit(AVFilterContext *ctx)
{
    SilenceDetectContext *s = ctx->priv;
    SilenceCall call = { ctx, NULL, s->time_base };
    if (s->state)
        vive_silence_flush((uintptr_t)&call, s->state, s->state_len,
                           s->channels, s->mono, s->frame_end);
    av_freep(&s->state);
}
