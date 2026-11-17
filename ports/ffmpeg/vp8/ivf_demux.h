/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "ivf_vive.h"

bool ff_vive_ivf_r8(uint64_t io, uint64_t *byte)
{
    *byte = avio_r8((AVIOContext *)(uintptr_t)io);
    return true;
}

bool ff_vive_ivf_skip(uint64_t io, uint64_t count)
{
    avio_skip((AVIOContext *)(uintptr_t)io, count);
    return true;
}

bool ff_vive_ivf_stream(uint64_t format, uint64_t *stream)
{
    *stream = (uintptr_t)avformat_new_stream((AVFormatContext *)(uintptr_t)format, NULL);
    return true;
}

bool ff_vive_ivf_fields(uint64_t stream, uint64_t tag, uint64_t width, uint64_t height, uint64_t frames)
{
    AVStream *st = (AVStream *)(uintptr_t)stream;
    st->codecpar->codec_type = AVMEDIA_TYPE_VIDEO;
    st->codecpar->codec_tag = tag;
    st->codecpar->codec_id = ff_codec_get_id(ff_codec_bmp_tags, tag);
    st->codecpar->width = width;
    st->codecpar->height = height;
    st->nb_frames = frames;
    st->duration = frames;
    ffstream(st)->need_parsing = AVSTREAM_PARSE_HEADERS;
    return true;
}

bool ff_vive_ivf_time(uint64_t stream, uint64_t scale, uint64_t rate)
{
    avpriv_set_pts_info((AVStream *)(uintptr_t)stream, 64, scale, rate);
    return true;
}

bool ff_vive_ivf_rate_error(uint64_t format)
{
    av_log((void *)(uintptr_t)format, AV_LOG_ERROR, "Invalid frame rate\n");
    return true;
}

bool ff_vive_ivf_get(uint64_t io, uint64_t packet, uint64_t size, uint64_t *status, uint64_t *pos)
{
    AVPacket *pkt = (AVPacket *)(uintptr_t)packet;
    *status = av_get_packet((AVIOContext *)(uintptr_t)io, pkt, (int)(uint32_t)size);
    *pos = pkt->pos;
    return true;
}

bool ff_vive_ivf_publish(uint64_t packet, uint64_t index, uint64_t pts, uint64_t pos)
{
    AVPacket *pkt = (AVPacket *)(uintptr_t)packet;
    pkt->stream_index = index;
    pkt->pts = pts;
    pkt->pos = pos;
    return true;
}

static int probe(const AVProbeData *p)
{
    uint64_t score;
    /* AVProbeData supplies zero padding beyond buf_size. */
    return vive_ivf_input_probe(p->buf, 8, AVPROBE_SCORE_MAX, &score) ? (int)score : 0;
}

static int read_header(AVFormatContext *s)
{
    uint8_t wire[20];
    uint64_t status;
    return vive_ivf_input_header((uintptr_t)s, (uintptr_t)s->pb, wire, sizeof(wire),
                                 AVERROR(ENOMEM), AVERROR_INVALIDDATA, &status)
           ? (int)(int64_t)status : AVERROR_BUG;
}

static int read_packet(AVFormatContext *s, AVPacket *pkt)
{
    uint8_t wire[12];
    uint64_t status;
    return vive_ivf_input_packet((uintptr_t)s->pb, (uintptr_t)pkt, wire, sizeof(wire), &status)
           ? (int)(int64_t)status : AVERROR_BUG;
}
