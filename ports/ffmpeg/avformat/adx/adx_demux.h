/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* FFmpeg's CRI ADX demuxer, Copyright (c) 2011 Justin Ruggles. */
#include <vive_adx_demux.h>

static AVFormatContext *cri_format(uint64_t format)
{
    return (AVFormatContext *)(uintptr_t)format;
}

static AVCodecParameters *cri_parameters(uint64_t format)
{
    return cri_format(format)->streams[0]->codecpar;
}

static AVPacket *cri_packet(uint64_t packet)
{
    return (AVPacket *)(uintptr_t)packet;
}

bool ff_vive_cri_new_stream(uint64_t format, uint64_t *stream)
{
    *stream = (uintptr_t)avformat_new_stream(cri_format(format), NULL);
    return true;
}

bool ff_vive_cri_word(uint64_t format, uint64_t *value)
{
    *value = avio_rb16(cri_format(format)->pb);
    return true;
}

bool ff_vive_cri_store_header_size(uint64_t format, uint64_t size)
{
    ADXDemuxerContext *c = cri_format(format)->priv_data;
    c->header_size = size;
    return true;
}

bool ff_vive_cri_relative_seek(uint64_t format, uint64_t offset)
{
    avio_seek(cri_format(format)->pb, offset, SEEK_CUR);
    return true;
}

bool ff_vive_cri_load_extra(uint64_t format, uint64_t size, uint64_t *rc, uint64_t *length)
{
    AVFormatContext *s = cri_format(format);
    AVCodecParameters *par = cri_parameters(format);
    *rc = ff_get_extradata(s, par, s->pb, size);
    *length = par->extradata_size;
    return true;
}

bool ff_vive_cri_copy_extra(uint64_t format, uint8_t *dst, size_t size)
{
    memcpy(dst, cri_parameters(format)->extradata, size);
    return true;
}

bool ff_vive_cri_rate(uint64_t format, uint64_t rate)
{
    cri_parameters(format)->sample_rate = rate;
    return true;
}

bool ff_vive_cri_channels(uint64_t format, uint64_t channels)
{
    AVCodecParameters *par = cri_parameters(format);
    par->ch_layout.nb_channels = channels;
    par->codec_type = AVMEDIA_TYPE_AUDIO;
    return true;
}

bool ff_vive_cri_log(uint64_t format, uint64_t kind, uint64_t detail)
{
    static const char *const reason[] = {
        "Invalid extradata size.\n", "invalid number of channels %d\n",
        "Invalid sample rate %d\n", "Unsupported format: %d\n",
    };
    av_log(cri_format(format), AV_LOG_ERROR, reason[kind], (int)detail);
    return true;
}

bool ff_vive_cri_bitrate(uint64_t format, uint64_t value)
{
    cri_parameters(format)->bit_rate = value;
    return true;
}

bool ff_vive_cri_configure(uint64_t format, uint64_t stream, uint64_t codec, uint64_t numerator, uint64_t rate)
{
    AVStream *st = (AVStream *)(uintptr_t)stream;
    ffstream(st)->need_parsing = AVSTREAM_PARSE_FULL_RAW;
    cri_parameters(format)->codec_id = codec;
    avpriv_set_pts_info(st, 64, numerator, rate);
    return true;
}

bool ff_vive_cri_raw_partial(uint64_t format, uint64_t packet, uint64_t *rc)
{
    *rc = ff_raw_read_partial_packet(cri_format(format), cri_packet(packet));
    return true;
}

bool ff_vive_cri_end(uint64_t format, uint64_t *ended)
{
    *ended = avio_feof(cri_format(format)->pb);
    return true;
}

bool ff_vive_cri_packet_position(uint64_t format, uint64_t packet)
{
    AVPacket *pkt = cri_packet(packet);
    pkt->pos = avio_tell(cri_format(format)->pb);
    pkt->stream_index = 0;
    return true;
}

bool ff_vive_cri_packet_data(uint64_t format, uint64_t packet, uint64_t size, uint64_t *rc, uint64_t *position)
{
    AVPacket *pkt = cri_packet(packet);
    *rc = av_get_packet(cri_format(format)->pb, pkt, size);
    *position = pkt->pos;
    return true;
}

bool ff_vive_cri_trim(uint64_t packet, uint64_t size)
{
    AVPacket *pkt = cri_packet(packet);
    av_shrink_packet(pkt, size);
    pkt->flags &= ~AV_PKT_FLAG_CORRUPT;
    return true;
}

bool ff_vive_cri_stamp(uint64_t packet, uint64_t pts, uint64_t duration)
{
    AVPacket *pkt = cri_packet(packet);
    pkt->pts = pts;
    pkt->duration = duration;
    return true;
}

static int adx_probe(const AVProbeData *p)
{
    uint64_t score;
    return vive_cri_probe(p->buf, p->buf_size, AVPROBE_SCORE_MAX, &score) ? score : 0;
}

static int adx_read_header(AVFormatContext *s)
{
    uint8_t prefix[12];
    uint64_t status;
    if (!vive_cri_read_header((uintptr_t)s, AV_CODEC_ID_ADPCM_ADX, AV_CODEC_ID_AHX, AVERROR(ENOMEM),
                              AVERROR_INVALIDDATA, prefix, sizeof(prefix), &status))
        return AVERROR_EXTERNAL;
    return (int)status;
}

static int adx_read_packet(AVFormatContext *s, AVPacket *pkt)
{
    const ADXDemuxerContext *c = s->priv_data;
    const AVCodecParameters *par = s->streams[0]->codecpar;
    uint64_t status;
    if (!vive_cri_read_packet((uintptr_t)s, (uintptr_t)pkt, par->codec_id, AV_CODEC_ID_AHX,
                              par->ch_layout.nb_channels, c->header_size, AVERROR_EOF, AVERROR_INVALIDDATA, &status))
        return AVERROR_EXTERNAL;
    return (int)status;
}
