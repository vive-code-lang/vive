/*
 * QOA demuxer
 *
 * This file is part of FFmpeg.
 *
 * FFmpeg is free software; you can redistribute it and/or
 * modify it under the terms of the GNU Lesser General Public
 * License as published by the Free Software Foundation; either
 * version 2.1 of the License, or (at your option) any later version.
 *
 * FFmpeg is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the GNU
 * Lesser General Public License for more details.
 *
 * You should have received a copy of the GNU Lesser General Public
 * License along with FFmpeg; if not, write to the Free Software
 * Foundation, Inc., 51 Franklin Street, Fifth Floor, Boston, MA 02110-1301 USA
 */

#include "avformat.h"
#include "avio_internal.h"
#include "demux.h"
#include "internal.h"
#include "libavutil/intreadwrite.h"


typedef struct { long double phase; int64_t end, next_pts; int streaming; } QoaTime;

static int checked_size(unsigned channels, unsigned samples, unsigned declared)
{
    return channels && samples && 8 + 16 * channels +
           8 * ((samples + 19) / 20) * channels <= declared;
}

static int qoa_probe(const AVProbeData *p)
{
    if ((p->buf_size < 16) ||
        (AV_RB32(p->buf) != MKBETAG('q','o','a','f')) ||
        (p->buf[8] == 0) ||
        (AV_RB24(p->buf + 9) == 0) ||
        (AV_RB16(p->buf + 12) == 0) ||
        (!checked_size(p->buf[8], AV_RB16(p->buf + 12), AV_RB16(p->buf + 14))))
        return 0;
    return AVPROBE_SCORE_MAX;
}

static int qoa_read_header(AVFormatContext *s)
{
    AVIOContext *pb = s->pb;
    AVStream *st;
    int ret;

    uint8_t file_header[8], prefix[4];
    ret = ffio_read_size(pb, file_header, sizeof(file_header));
    if (ret < 0)
        return ret == AVERROR_EOF ? AVERROR_INVALIDDATA : ret;
    if (AV_RB32(file_header) != MKBETAG('q','o','a','f'))
        return AVERROR_INVALIDDATA;
    ret = ffio_ensure_seekback(pb, sizeof(prefix));
    if (ret < 0)
        return ret;
    ret = ffio_read_size(pb, prefix, sizeof(prefix));
    if (ret < 0)
        return ret;
    if ((ret = avio_seek(pb, -4, SEEK_CUR)) < 0)
        return ret;
    if (!prefix[0] || !AV_RB24(prefix + 1))
        return AVERROR_INVALIDDATA;
    st = avformat_new_stream(s, NULL);
    if (!st)
        return AVERROR(ENOMEM);
    st->codecpar->codec_type = AVMEDIA_TYPE_AUDIO;
    st->codecpar->codec_id = AV_CODEC_ID_QOA;
    QoaTime *time = s->priv_data;
    unsigned total = AV_RB32(file_header + 4);
    time->streaming = !total;
    time->end = avio_tell(pb);
    time->phase = 0.5L;
    st->duration = total ? (int64_t)total : AV_NOPTS_VALUE;
    st->start_time = 0;
    st->codecpar->ch_layout.nb_channels = prefix[0];
    st->codecpar->sample_rate = AV_RB24(prefix + 1);
    avpriv_set_pts_info(st, 64, 1, time->streaming ? 16777216 : st->codecpar->sample_rate);

    return 0;
}

static int qoa_read_packet(AVFormatContext *s, AVPacket *pkt)
{
    AVIOContext *pb = s->pb;
    uint16_t size, duration;
    uint8_t hdr[8];
    int64_t pos;
    int ret;

    if (avio_feof(pb))
        return AVERROR_EOF;

    pos = avio_tell(pb);
    ret = avio_read(pb, hdr, sizeof(hdr));
    if (ret != sizeof(hdr))
        return AVERROR_EOF;

    duration = AV_RB16(hdr + 4);
    size = AV_RB16(hdr + 6);
    if (!AV_RB24(hdr + 1) || !checked_size(hdr[0], duration, size))
        return AVERROR_INVALIDDATA;
    if ((ret = av_new_packet(pkt, size)) < 0)
        return ret;

    memcpy(pkt->data, hdr, sizeof(hdr));
    ret = ffio_read_size(pb, pkt->data + sizeof(hdr), size - sizeof(hdr));
    if (ret < 0) {
        av_packet_unref(pkt);
        return ret;
    }
    pkt->stream_index = 0;
    pkt->pos = pos;
    QoaTime *time = s->priv_data;
    if (time->streaming) {
        long double fraction = time->end == pos ? time->phase : 0.5L;
        long double ticks = fraction + ((long double)duration * 16777216) / AV_RB24(hdr + 1);
        pkt->pts = pkt->dts = time->end == pos ? time->next_pts : ffstream(s->streams[0])->cur_dts;
        pkt->duration = (int64_t)ticks;
        time->next_pts = av_sat_add64(pkt->pts, pkt->duration);
        time->phase = ticks - pkt->duration;
    } else
        pkt->duration = duration;
    time->end = pos + size;

    return 0;
}

const FFInputFormat ff_qoa_demuxer = {
    .priv_data_size  = sizeof(QoaTime),
    .p.name         = "qoa",
    .p.long_name    = NULL_IF_CONFIG_SMALL("QOA"),
    .p.flags        = AVFMT_GENERIC_INDEX,
    .p.extensions   = "qoa",
    .read_probe     = qoa_probe,
    .read_header    = qoa_read_header,
    .read_packet    = qoa_read_packet,
};
