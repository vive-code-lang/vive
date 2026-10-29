/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "aptx_demux_roots.h"

bool ff_vive_aptx_new_stream(uint64_t format, uint64_t *stream)
{
    *stream = (uintptr_t)avformat_new_stream((AVFormatContext *)(uintptr_t)format, NULL);
    return true;
}

bool ff_vive_aptx_describe(uint64_t format, uint64_t stream, uint64_t codec,
                           uint64_t channels, uint64_t block, uint64_t start)
{
    AVFormatContext *s = (AVFormatContext *)(uintptr_t)format;
    AptXDemuxerContext *priv = s->priv_data;
    AVStream *st = (AVStream *)(uintptr_t)stream;
    st->codecpar->codec_type = AVMEDIA_TYPE_AUDIO;
    st->codecpar->format = AV_SAMPLE_FMT_S32P;
    st->codecpar->codec_id = (enum AVCodecID)codec;
    st->codecpar->ch_layout.nb_channels = (int)channels;
    st->codecpar->sample_rate = priv->sample_rate;
    st->codecpar->bits_per_coded_sample = (int)block;
    st->codecpar->block_align = (int)block;
    st->start_time = (int64_t)start;
    return true;
}

bool ff_vive_aptx_flags(uint64_t packet, uint64_t flags)
{
    ((AVPacket *)(uintptr_t)packet)->flags = (int)flags;
    return true;
}

static int aptx_header(AVFormatContext *s, enum AVCodecID codec, int hd)
{
    uint64_t status;
    return vive_aptx_read_header((uintptr_t)s, codec, hd, AVERROR(ENOMEM), &status)
         ? (int)(int64_t)status : AVERROR_BUG;
}

static int aptx_packet(AVFormatContext *s, AVPacket *pkt, int hd)
{
    uint64_t status;
    return vive_aptx_read_packet((uintptr_t)s->pb, (uintptr_t)pkt, hd, AV_PKT_FLAG_CORRUPT, &status)
         ? (int)(int64_t)status : AVERROR_BUG;
}

static int aptx_read_header(AVFormatContext *s)
{
    return aptx_header(s, AV_CODEC_ID_APTX, 0);
}

static int aptx_hd_read_header(AVFormatContext *s)
{
    return aptx_header(s, AV_CODEC_ID_APTX_HD, 1);
}

static int aptx_read_packet(AVFormatContext *s, AVPacket *pkt)
{
    return aptx_packet(s, pkt, 0);
}

static int aptx_hd_read_packet(AVFormatContext *s, AVPacket *pkt)
{
    return aptx_packet(s, pkt, 1);
}
