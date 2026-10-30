/* SPDX-License-Identifier: LGPL-2.1-or-later
 * AMR file format. Copyright (c) 2001 FFmpeg project.
 */
#ifdef VIVE_AMR_LOCAL
#include VIVE_AMR_LOCAL
#else
#include <vive_amr.h>
#endif

#if CONFIG_AMR_DEMUXER || CONFIG_AMRNB_DEMUXER || CONFIG_AMRWB_DEMUXER
static void amr_set_codec(AVStream *st, uint64_t kind, uint64_t channels, int tagged)
{
    uint64_t wide, rate, tag, mono;
    vive_amr_stream_info(kind, &wide, &rate, &tag, &mono);
    st->codecpar->codec_id = wide ? AV_CODEC_ID_AMR_WB : AV_CODEC_ID_AMR_NB;
    st->codecpar->sample_rate = rate;
    if (tagged)
        st->codecpar->codec_tag = tag;
    if (mono)
        st->codecpar->ch_layout = (AVChannelLayout)AV_CHANNEL_LAYOUT_MONO;
    else
        st->codecpar->ch_layout.nb_channels = (uint32_t)channels;
}

static void amr_finish_stream(AVStream *st)
{
    st->codecpar->codec_type = AVMEDIA_TYPE_AUDIO;
    ffstream(st)->need_parsing = AVSTREAM_PARSE_FULL_RAW;
    avpriv_set_pts_info(st, 64, 1, st->codecpar->sample_rate);
}
#endif

#if CONFIG_AMRNB_DEMUXER || CONFIG_AMRWB_DEMUXER
static int amr_read_mono(AVFormatContext *s, uint64_t kind)
{
    AVStream *st = avformat_new_stream(s, NULL);
    if (!st)
        return AVERROR(ENOMEM);
    amr_set_codec(st, kind, 1, 0);
    amr_finish_stream(st);
    return 0;
}
#endif

#if CONFIG_AMR_DEMUXER
static int amr_probe(const AVProbeData *p)
{
    uint64_t score;
    return vive_amr_probe(p->buf, p->buf_size, &score) ? (int)score : 0;
}

static int amr_read_header(AVFormatContext *s)
{
    AVIOContext *pb = s->pb;
    uint8_t header[19] = { 0 };
    uint64_t kind, channels, back, valid;
    AVStream *st;
    int ret, read;

    ret = ffio_ensure_seekback(pb, sizeof(header));
    if (ret < 0)
        return ret;
    read = avio_read(pb, header, sizeof(header));
    if (read < 0)
        return read;
    st = avformat_new_stream(s, NULL);
    if (!st)
        return AVERROR(ENOMEM);
    if (!vive_amr_header(header, sizeof(header), read, &kind, &channels, &back, &valid))
        return AVERROR_INVALIDDATA;
    amr_set_codec(st, kind, channels, 1);
    if (!valid)
        return AVERROR_INVALIDDATA;
    amr_finish_stream(st);
    if (back)
        avio_seek(pb, -(int64_t)back, SEEK_CUR);
    return 0;
}
#endif

#if CONFIG_AMRNB_DEMUXER
static int amrnb_probe(const AVProbeData *p)
{
    uint64_t score;
    return vive_amrnb_probe(p->buf, p->buf_size, &score) ? (int)score : 0;
}

static int amrnb_read_header(AVFormatContext *s)
{
    return amr_read_mono(s, 0);
}
#endif

#if CONFIG_AMRWB_DEMUXER
static int amrwb_probe(const AVProbeData *p)
{
    uint64_t score;
    return vive_amrwb_probe(p->buf, p->buf_size, &score) ? (int)score : 0;
}

static int amrwb_read_header(AVFormatContext *s)
{
    return amr_read_mono(s, 1);
}
#endif

#if CONFIG_AMR_MUXER
static int amr_write_header(AVFormatContext *s)
{
    enum AVCodecID codec = s->streams[0]->codecpar->codec_id;
    uint64_t kind = codec == AV_CODEC_ID_AMR_NB ? 0 : codec == AV_CODEC_ID_AMR_WB ? 1 : 2;
    uint8_t header[9];
    uint64_t length;
    if (!vive_amr_write_magic(kind, header, sizeof(header), &length))
        return -1;
    avio_write(s->pb, header, length);
    return 0;
}
#endif
