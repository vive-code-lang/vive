/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "rates_abi.h"

static AVStream *rate_st(uint64_t st) { return (AVStream *)(uintptr_t)st; }
static FFStreamInfo *rate_info(uint64_t st) { return ffstream(rate_st(st))->info; }
static AVFormatContext *rate_ctx(uint64_t ctx) { return (AVFormatContext *)(uintptr_t)ctx; }

bool ff_vive_rate_timebase(uint64_t st, uint64_t *n, uint64_t *d)
{
    *n = rate_st(st)->time_base.num; *d = rate_st(st)->time_base.den;
    return true;
}

bool ff_vive_rate_codec(uint64_t ctx, uint64_t st, uint64_t *fields, uint64_t *n, uint64_t *d, uint64_t *noheader, uint64_t *audio, uint64_t *tag, uint64_t *mpeg2, uint64_t *gif, uint64_t *hevc, uint64_t *h264)
{
    FFStream *sti = ffstream(rate_st(st));
    AVCodecContext *codec = sti->avctx;
    *fields = sti->codec_desc && (sti->codec_desc->props & AV_CODEC_PROP_FIELDS);
    *n = codec->framerate.num; *d = codec->framerate.den;
    *noheader = !!(rate_ctx(ctx)->ctx_flags & AVFMTCTX_NOHEADER);
    *audio = rate_st(st)->codecpar->codec_type == AVMEDIA_TYPE_AUDIO;
    *tag = codec->codec_tag; *mpeg2 = codec->codec_id == AV_CODEC_ID_MPEG2VIDEO;
    *gif = codec->codec_id == AV_CODEC_ID_GIF; *hevc = codec->codec_id == AV_CODEC_ID_HEVC;
    *h264 = codec->codec_id == AV_CODEC_ID_H264;
    return true;
}

bool ff_vive_rate_counters(uint64_t st, uint64_t *last, uint64_t *count, uint64_t *sum, uint64_t *gcd)
{
    const FFStreamInfo *info = rate_info(st);
    *last = info->last_dts; *count = info->duration_count; *sum = info->rfps_duration_sum; *gcd = info->duration_gcd;
    return true;
}

bool ff_vive_rate_put_counters(uint64_t st, uint64_t count, uint64_t sum, uint64_t gcd)
{
    FFStreamInfo *info = rate_info(st);
    info->duration_count = count; info->rfps_duration_sum = sum; info->duration_gcd = gcd;
    return true;
}

bool ff_vive_rate_put_last(uint64_t st, uint64_t ts)
{
    rate_info(st)->last_dts = ts;
    return true;
}

bool ff_vive_rate_storage(uint64_t st, uint64_t *allocated)
{
    *allocated = !!rate_info(st)->duration_error;
    return true;
}

bool ff_vive_rate_alloc(uint64_t st, uint64_t *err)
{
    FFStreamInfo *info = rate_info(st);
    info->duration_error = av_mallocz(2 * sizeof(*info->duration_error));
    *err = info->duration_error ? 0 : AVERROR(ENOMEM);
    return true;
}

bool ff_vive_rate_accumulate(uint64_t st, uint64_t ts, uint64_t tn, uint64_t td, uint64_t count)
{
    FFStreamInfo *info = rate_info(st);
    return vive_demux_rates_accumulate((uint8_t *)info->duration_error, 2 * sizeof(*info->duration_error),
                                       ts, tn, td, count, HAVE_BIGENDIAN);
}

bool ff_vive_rate_best(uint64_t ctx, uint64_t st, uint64_t tn, uint64_t td, uint64_t count, uint64_t sum, uint64_t duration, uint64_t *numerator)
{
    const FFStreamInfo *info = rate_info(st);
    return vive_demux_rates_best((const uint8_t *)info->duration_error, 2 * sizeof(*info->duration_error),
                                 ctx, tn, td, count, sum, duration, HAVE_BIGENDIAN, numerator);
}

bool ff_vive_rate_count(uint64_t ctx, uint64_t *streams)
{
    *streams = rate_ctx(ctx)->nb_streams;
    return true;
}

bool ff_vive_rate_stream(uint64_t ctx, uint64_t i, uint64_t *st, uint64_t *video)
{
    AVStream *s = rate_ctx(ctx)->streams[i];
    *st = (uintptr_t)s; *video = s->codecpar->codec_type == AVMEDIA_TYPE_VIDEO;
    return true;
}

bool ff_vive_rate_rate(uint64_t st, uint64_t *n, uint64_t *d, uint64_t *an, uint64_t *duration)
{
    const AVStream *s = rate_st(st);
    *n = s->r_frame_rate.num; *d = s->r_frame_rate.den; *an = s->avg_frame_rate.num;
    *duration = rate_info(st)->codec_info_duration;
    return true;
}

bool ff_vive_rate_set_rate(uint64_t st, uint64_t n, uint64_t d)
{
    rate_st(st)->r_frame_rate = (AVRational){(int)n,(int)d};
    return true;
}

bool ff_vive_rate_use_average(uint64_t ctx, uint64_t st)
{
    av_log(rate_ctx(ctx), AV_LOG_DEBUG, "Setting avg frame rate based on r frame rate\n");
    rate_st(st)->avg_frame_rate = rate_st(st)->r_frame_rate;
    return true;
}

bool ff_vive_rate_log(uint64_t ctx, uint64_t rate, uint64_t error)
{
    av_log(rate_ctx(ctx), AV_LOG_DEBUG, "rfps: %f %f\n", av_int2double(rate), av_int2double(error));
    return true;
}

bool ff_vive_rate_release(uint64_t st)
{
    av_freep(&rate_info(st)->duration_error);
    return true;
}

static int get_std_framerate(int index)
{
    uint64_t rate;
    av_assert0(vive_demux_rates_standard(index, &rate));
    return (int)rate;
}

static int tb_unreliable(AVFormatContext *ic, AVStream *st)
{
    uint64_t result;
    av_assert0(vive_demux_rates_unreliable((uintptr_t)ic, (uintptr_t)st, &result));
    return (int)result;
}

int ff_rfps_add_frame(AVFormatContext *ic, AVStream *st, int64_t ts)
{
    uint64_t status;
    av_assert0(vive_demux_rates_add((uintptr_t)ic, (uintptr_t)st, ts, &status));
    return (int)status;
}

void ff_rfps_calculate(AVFormatContext *ic)
{
    av_assert0(vive_demux_rates_calculate((uintptr_t)ic));
}
