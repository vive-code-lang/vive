/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_vc1_test.h"

typedef struct RcvInput {
    AVFormatContext *format;
    AVPacket *packet;
    AVStream *stream;
} RcvInput;

static inline RcvInput *rcv_input(uint64_t job)
{
    return (RcvInput *)(uintptr_t)job;
}

bool ff_vive_rcv_read(uint64_t job, uint64_t bytes, uint64_t *value)
{
    AVIOContext *pb = rcv_input(job)->format->pb;
    *value = bytes == 1 ? avio_r8(pb) : bytes == 3 ? avio_rl24(pb) : avio_rl32(pb);
    return true;
}
bool ff_vive_rcv_skip(uint64_t job, uint64_t bytes)
{
    avio_skip(rcv_input(job)->format->pb, bytes);
    return true;
}
bool ff_vive_rcv_stream(uint64_t job, uint64_t *ok)
{
    RcvInput *j = rcv_input(job);
    AVStream *st = j->stream = avformat_new_stream(j->format, NULL);
    *ok = !!st;
    if (st) {
        st->codecpar->codec_type = AVMEDIA_TYPE_VIDEO;
        st->codecpar->codec_id = AV_CODEC_ID_WMV3;
    }
    return true;
}
bool ff_vive_rcv_extra(uint64_t job, uint64_t bytes, uint64_t *status)
{
    RcvInput *j = rcv_input(job);
    *status = (uint32_t)ff_get_extradata(j->format, j->stream->codecpar, j->format->pb, bytes);
    return true;
}
bool ff_vive_rcv_dimension(uint64_t job, uint64_t width, uint64_t value)
{
    AVCodecParameters *par = rcv_input(job)->stream->codecpar;
    if (width) par->width = value;
    else par->height = value;
    return true;
}
bool ff_vive_rcv_timing(uint64_t job, uint64_t bits, uint64_t denominator)
{
    avpriv_set_pts_info(rcv_input(job)->stream, bits, 1, denominator);
    return true;
}
bool ff_vive_rcv_duration(uint64_t job, uint64_t frames)
{
    rcv_input(job)->stream->duration = frames;
    return true;
}
bool ff_vive_rcv_zero_fps(uint64_t job)
{
    av_log(rcv_input(job)->format, AV_LOG_ERROR, "Zero FPS specified, defaulting to 1 FPS\n");
    return true;
}
bool ff_vive_rcv_eof(uint64_t job, uint64_t *eof)
{
    *eof = !!avio_feof(rcv_input(job)->format->pb);
    return true;
}
bool ff_vive_rcv_packet(uint64_t job, uint64_t count, uint64_t *status)
{
    RcvInput *j = rcv_input(job);
    *status = (uint32_t)av_get_packet(j->format->pb, j->packet, count);
    return true;
}
bool ff_vive_rcv_packet_fields(uint64_t job, uint64_t *den, uint64_t *pos, uint64_t *size)
{
    RcvInput *j = rcv_input(job);
    *den = j->format->streams[0]->time_base.den;
    *pos = (uint64_t)j->packet->pos;
    *size = j->packet->size;
    return true;
}
bool ff_vive_rcv_pts(uint64_t job, uint64_t pts)
{
    rcv_input(job)->packet->pts = pts;
    return true;
}
bool ff_vive_rcv_position(uint64_t job, uint64_t pos, uint64_t key)
{
    AVPacket *pkt = rcv_input(job)->packet;
    pkt->pos = (int64_t)pos;
    if (key) pkt->flags |= AV_PKT_FLAG_KEY;
    return true;
}

static int vc1t_probe(const AVProbeData *p)
{
    uint64_t score;
    return vive_vc1_test_probe(p->buf, FFMAX(p->buf_size, 0), AVPROBE_SCORE_EXTENSION, &score) ? score : 0;
}
static int vc1t_read_header(AVFormatContext *s)
{
    RcvInput job = { .format = s };
    uint64_t status;
    return vive_vc1_test_read_header((uintptr_t)&job, (uint32_t)AVERROR_INVALIDDATA,
                                     (uint32_t)AVERROR(ENOMEM), &status) ? (int32_t)status : AVERROR_INVALIDDATA;
}
static int vc1t_read_packet(AVFormatContext *s, AVPacket *pkt)
{
    RcvInput job = { .format = s, .packet = pkt };
    uint64_t status;
    return vive_vc1_test_read_packet((uintptr_t)&job, (uint32_t)AVERROR_EOF,
                                     (uint32_t)AVERROR_INVALIDDATA, &status) ? (int32_t)status : AVERROR_INVALIDDATA;
}
