/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifdef VIVE_G728_FORMAT_LOCAL
#include VIVE_G728_FORMAT_LOCAL
#else
#include "g728_exports.h"
#endif

typedef struct G728Read {
    AVFormatContext *ctx;
    AVPacket *packet;
} G728Read;

bool ff_vive_g728_stream(uint64_t handle, uint64_t rate, uint64_t bitrate,
                         uint64_t align, uint64_t channels, uint64_t timestamp_bits,
                         uint64_t *status)
{
    AVFormatContext *ctx = (AVFormatContext *)(uintptr_t)handle;
    AVStream *stream = avformat_new_stream(ctx, NULL);
    if (!stream) {
        *status = AVERROR(ENOMEM);
        return true;
    }
    AVCodecParameters *par = stream->codecpar;
    par->codec_type = AVMEDIA_TYPE_AUDIO;
    par->codec_id = ffifmt(ctx->iformat)->raw_codec_id;
    par->sample_rate = rate;
    par->bit_rate = bitrate;
    par->block_align = align;
    av_channel_layout_default(&par->ch_layout, channels);
    avpriv_set_pts_info(stream, timestamp_bits, 1, rate);
    *status = 0;
    return true;
}

bool ff_vive_g728_read(uint64_t handle, uint64_t bytes, uint64_t *status,
                       uint64_t *size, uint64_t *flags)
{
    G728Read *job = (G728Read *)(uintptr_t)handle;
    *status = av_get_packet(job->ctx->pb, job->packet, bytes);
    *size = job->packet->size;
    *flags = job->packet->flags;
    return true;
}

static int g728_read_header(AVFormatContext *ctx)
{
    uint64_t status;
    return vive_g728_format_header((uintptr_t)ctx, &status) ? (int)status : AVERROR_EXTERNAL;
}

static int g728_read_packet(AVFormatContext *ctx, AVPacket *pkt)
{
    G728Read job = {ctx, pkt};
    uint64_t status, flags, duration;
    if (!vive_g728_format_packet((uintptr_t)&job, AV_PKT_FLAG_CORRUPT, &status, &flags, &duration))
        return AVERROR_EXTERNAL;
    pkt->flags = flags;
    pkt->duration = duration;
    return (int)status;
}
