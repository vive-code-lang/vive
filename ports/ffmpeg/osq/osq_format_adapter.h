/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifdef VIVE_OSQ_FORMAT_LOCAL
#include VIVE_OSQ_FORMAT_LOCAL
#else
#include "osq_exports.h"
#endif

typedef struct OSQFormat {
    AVFormatContext *ctx;
    AVStream *stream;
} OSQFormat;

static OSQFormat *osq_format_job(uint64_t h) { return (OSQFormat *)(uintptr_t)h; }

bool ff_vive_osq_avio32(uint64_t h, uint64_t *value)
{
    *value = avio_rl32(osq_format_job(h)->ctx->pb);
    return true;
}

bool ff_vive_osq_avio_skip(uint64_t h, uint64_t bytes)
{
    avio_skip(osq_format_job(h)->ctx->pb, bytes);
    return true;
}

bool ff_vive_osq_avio_eof(uint64_t h, uint64_t *ended)
{
    *ended = avio_feof(osq_format_job(h)->ctx->pb);
    return true;
}

bool ff_vive_osq_new_stream(uint64_t h, uint64_t *ok)
{
    OSQFormat *job = osq_format_job(h);
    job->stream = avformat_new_stream(job->ctx, NULL);
    *ok = !!job->stream;
    return true;
}

bool ff_vive_osq_read_extra(uint64_t h, uint8_t *dst, size_t n, uint64_t *status)
{
    OSQFormat *job = osq_format_job(h);
    AVCodecParameters *par = job->stream->codecpar;
    int rc = ff_get_extradata(job->ctx, par, job->ctx->pb, n);
    *status = rc;
    return rc < 0 || vive_osq_copy(par->extradata, n, dst, n);
}

bool ff_vive_osq_stream_codec(uint64_t h)
{
    AVCodecParameters *par = osq_format_job(h)->stream->codecpar;
    par->codec_type = AVMEDIA_TYPE_AUDIO;
    par->codec_id = AV_CODEC_ID_OSQ;
    return true;
}

bool ff_vive_osq_stream_rate(uint64_t h, uint64_t hz)
{
    osq_format_job(h)->stream->codecpar->sample_rate = (int32_t)hz;
    return true;
}

bool ff_vive_osq_stream_channels(uint64_t h, uint64_t channels)
{
    AVChannelLayout *layout = &osq_format_job(h)->stream->codecpar->ch_layout;
    layout->order = AV_CHANNEL_ORDER_UNSPEC;
    layout->nb_channels = channels;
    return true;
}

bool ff_vive_osq_stream_timing(uint64_t h, uint64_t duration, uint64_t hz)
{
    AVStream *st = osq_format_job(h)->stream;
    st->start_time = 0;
    st->duration = duration;
    avpriv_set_pts_info(st, 64, 1, hz);
    return true;
}

static int osq_probe(const AVProbeData *p)
{
    uint64_t score;
    return vive_osq_probe(p->buf, (size_t)p->buf_size + AVPROBE_PADDING_SIZE, AVPROBE_SCORE_MAX, &score)
               ? (int)score : 0;
}

static int osq_read_header(AVFormatContext *ctx)
{
    OSQFormat job = { ctx, NULL };
    uint8_t extra[48];
    uint64_t rc;
    return vive_osq_read_header((uintptr_t)&job, extra, sizeof(extra), AVERROR_INVALIDDATA,
                                AVERROR(ENOMEM), &rc) ? (int)rc : AVERROR_INVALIDDATA;
}
