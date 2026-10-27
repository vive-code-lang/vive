/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "ivf_vive.h"
#include "libavutil/avassert.h"

static int probe(const AVProbeData *p)
{
    uint64_t matched;
    av_assert0(vive_ivf_probe(p->buf, p->buf_size, &matched));
    return matched ? AVPROBE_SCORE_MAX - 2 : 0;
}

static int read_header(AVFormatContext *s)
{
    uint8_t fields[20];
    uint64_t tag, width, height, rate, scale, count;
    AVStream *st;
    for (int i = 0; i < 8; i++)
        avio_r8(s->pb);
    st = avformat_new_stream(s, NULL);
    if (!st)
        return AVERROR(ENOMEM);
    /* avio_rl* reads zero at EOF. Keep the stream fields present on a short
     * explicitly selected header, including the invalid frame rate diagnostic. */
    for (int i = 0; i < sizeof(fields); i++)
        fields[i] = avio_r8(s->pb);
    av_assert0(vive_ivf_stream_fields(fields, sizeof(fields), &tag, &width, &height,
                                      &rate, &scale, &count));
    avio_skip(s->pb, 4);
    st->codecpar->codec_type = AVMEDIA_TYPE_VIDEO;
    st->codecpar->codec_tag = tag;
    st->codecpar->codec_id = ff_codec_get_id(ff_codec_bmp_tags, tag);
    st->codecpar->width = width;
    st->codecpar->height = height;
    st->nb_frames = count;
    st->duration = count;
    ffstream(st)->need_parsing = AVSTREAM_PARSE_HEADERS;
    if (!rate || !scale) {
        av_log(s, AV_LOG_ERROR, "Invalid frame rate\n");
        return AVERROR_INVALIDDATA;
    }
    avpriv_set_pts_info(st, 64, scale, rate);
    return 0;
}

static int read_packet(AVFormatContext *s, AVPacket *pkt)
{
    uint8_t header[12];
    uint64_t size, pts;
    int ret;
    for (int i = 0; i < sizeof(header); i++)
        header[i] = avio_r8(s->pb);
    av_assert0(vive_ivf_packet_fields(header, sizeof(header), &size, &pts));
    ret = av_get_packet(s->pb, pkt, (int)(uint32_t)size);
    pkt->stream_index = 0;
    pkt->pts = pts;
    pkt->pos -= sizeof(header);
    return ret;
}
