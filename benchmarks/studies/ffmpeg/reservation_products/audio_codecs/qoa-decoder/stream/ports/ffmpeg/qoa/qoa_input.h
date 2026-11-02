/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_qoa.h>

typedef struct {
    uint64_t fraction;
    int64_t next_position, next_pts;
    int streaming;
} QoaClock;

typedef struct {
    AVFormatContext *format;
    AVPacket *packet;
    int64_t position;
    uint8_t header[8];
    int result;
} QoaInput;

bool ff_vive_qoa_next(uint64_t owner, uint64_t amount, uint64_t *header)
{
    QoaInput *s = (QoaInput *)(uintptr_t)owner;
    AVIOContext *pb = s->format->pb;
    s->position = avio_tell(pb);
    int ret = avio_read(pb, s->header, amount);
    if (ret != amount) {
        s->result = ret < 0 && ret != AVERROR_EOF ? ret :
                    s->packet ? AVERROR_EOF : AVERROR_INVALIDDATA;
        return false;
    }
    *header = AV_RB64(s->header);
    return true;
}

bool ff_vive_qoa_peek(uint64_t owner, uint64_t *format)
{
    QoaInput *s = (QoaInput *)(uintptr_t)owner;
    AVIOContext *pb = s->format->pb;
    uint8_t prefix[4];
    int64_t start = avio_tell(pb);
    int ret = ffio_ensure_seekback(pb, sizeof(prefix));
    if (ret >= 0)
        ret = ffio_read_size(pb, prefix, sizeof(prefix));
    if (ret < 0) {
        s->result = ret;
        return false;
    }
    int64_t end = avio_seek(pb, start, SEEK_SET);
    if (end < 0) {
        s->result = end;
        return false;
    }
    *format = AV_RB32(prefix);
    return true;
}

bool ff_vive_qoa_stream(uint64_t owner, uint64_t total, uint64_t channels, uint64_t rate, uint64_t clock)
{
    QoaInput *s = (QoaInput *)(uintptr_t)owner;
    AVStream *st = avformat_new_stream(s->format, NULL);
    if (!st) {
        s->result = AVERROR(ENOMEM);
        return false;
    }
    st->codecpar->codec_type = AVMEDIA_TYPE_AUDIO;
    st->codecpar->codec_id = AV_CODEC_ID_QOA;
    st->codecpar->ch_layout.nb_channels = channels;
    st->codecpar->sample_rate = rate;
    QoaClock *timing = s->format->priv_data;
    timing->streaming = !total;
    timing->next_position = avio_tell(s->format->pb);
    timing->fraction = UINT32_C(0x80000000);
    st->duration = total ? (int64_t)total : AV_NOPTS_VALUE;
    st->start_time = 0;
    avpriv_set_pts_info(st, 64, 1, clock);
    return true;
}

bool ff_vive_qoa_allocate(uint64_t owner, uint64_t size)
{
    QoaInput *s = (QoaInput *)(uintptr_t)owner;
    int ret = av_new_packet(s->packet, size);
    if (ret < 0)
        s->result = ret;
    return ret >= 0;
}

bool ff_vive_qoa_fill(uint64_t owner, uint64_t size)
{
    QoaInput *s = (QoaInput *)(uintptr_t)owner;
    memcpy(s->packet->data, s->header, sizeof(s->header));
    int ret = ffio_read_size(s->format->pb, s->packet->data + sizeof(s->header),
                             size - sizeof(s->header));
    if (ret < 0)
        s->result = ret;
    return ret >= 0;
}

bool ff_vive_qoa_publish_packet(uint64_t owner, uint64_t duration, uint64_t fraction, uint64_t pts, uint64_t following)
{
    QoaInput *s = (QoaInput *)(uintptr_t)owner;
    s->packet->stream_index = 0;
    s->packet->pos = s->position;
    s->packet->pts = s->packet->dts = (int64_t)pts;
    s->packet->duration = duration;
    QoaClock *timing = s->format->priv_data;
    timing->next_position = s->position + s->packet->size;
    timing->fraction = fraction;
    timing->next_pts = (int64_t)following;
    return true;
}

bool ff_vive_qoa_discard_packet(uint64_t owner)
{
    QoaInput *s = (QoaInput *)(uintptr_t)owner;
    av_packet_unref(s->packet);
    return true;
}

static int qoa_probe(const AVProbeData *p)
{
    return vive_qoa_probe(p->buf, p->buf_size) ? AVPROBE_SCORE_MAX : 0;
}

static int qoa_read_header(AVFormatContext *format)
{
    QoaInput job = { .format = format, .result = AVERROR_INVALIDDATA };
    return vive_qoa_read_stream((uintptr_t)&job) ? 0 : job.result;
}

static int qoa_read_packet(AVFormatContext *format, AVPacket *packet)
{
    QoaInput job = { .format = format, .packet = packet, .result = AVERROR_INVALIDDATA };
    QoaClock *timing = format->priv_data;
    int continuous = timing->next_position == avio_tell(format->pb);
    int64_t timestamp = continuous ? timing->next_pts : ffstream(format->streams[0])->cur_dts;
    return vive_qoa_read_packet((uintptr_t)&job, timing->streaming, continuous,
                                timing->fraction, timestamp) ? 0 : job.result;
}
