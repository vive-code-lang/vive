/* Linked inside libavformat/rawdec.c. SPDX-License-Identifier: LGPL-2.1-or-later */
#include "raw_demux_vive.h"

bool ff_vive_raw_allocate(uint64_t packet, uint64_t size, uint64_t *status)
{
    *status = av_new_packet((AVPacket *)(uintptr_t)packet, size);
    return true;
}

bool ff_vive_raw_fill(uint64_t io, uint64_t packet, uint64_t size, uint64_t stream, uint64_t *status)
{
    AVIOContext *pb = (AVIOContext *)(uintptr_t)io;
    AVPacket *pkt = (AVPacket *)(uintptr_t)packet;
    pkt->pos = avio_tell(pb);
    pkt->stream_index = stream;
    *status = avio_read_partial(pb, pkt->data, size);
    return true;
}

bool ff_vive_raw_shrink(uint64_t packet, uint64_t size)
{
    av_shrink_packet((AVPacket *)(uintptr_t)packet, size);
    return true;
}

bool ff_vive_raw_release(uint64_t packet)
{
    av_packet_unref((AVPacket *)(uintptr_t)packet);
    return true;
}

int ff_raw_read_partial_packet(AVFormatContext *s, AVPacket *pkt)
{
    FFRawDemuxerContext *raw = s->priv_data;
    uint64_t result;
    return vive_raw_partial_packet((uintptr_t)s->pb, (uintptr_t)pkt, raw->raw_packet_size, &result)
        ? (int)(int64_t)result : AVERROR_EXTERNAL;
}

static int vive_raw_header(AVFormatContext *s, enum AVMediaType media, AVRational rate)
{
    uint64_t parse, start, num, den, wrap, clock;
    AVStream *st = avformat_new_stream(s, NULL);
    if (!st)
        return AVERROR(ENOMEM);
    if (!vive_raw_stream_header(media, rate.num, rate.den, &parse, &start, &num, &den, &wrap, &clock))
        return AVERROR_EXTERNAL;
    st->codecpar->codec_type = media;
    st->codecpar->codec_id = ffifmt(s->iformat)->raw_codec_id;
    st->start_time = (int64_t)start;
    if (parse)
        ffstream(st)->need_parsing = AVSTREAM_PARSE_FULL_RAW;
    if (clock) {
        st->avg_frame_rate = (AVRational){ num, den };
        avpriv_set_pts_info(st, wrap, 1, clock);
    }
    return 0;
}

int ff_raw_audio_read_header(AVFormatContext *s)
{
    return vive_raw_header(s, AVMEDIA_TYPE_AUDIO, (AVRational){ 0, 0 });
}

int ff_raw_video_read_header(AVFormatContext *s)
{
    FFRawVideoDemuxerContext *raw = s->priv_data;
    return vive_raw_header(s, AVMEDIA_TYPE_VIDEO, raw->framerate);
}

int ff_raw_subtitle_read_header(AVFormatContext *s)
{
    return vive_raw_header(s, AVMEDIA_TYPE_SUBTITLE, (AVRational){ 0, 0 });
}

static int raw_data_read_header(AVFormatContext *s)
{
    return vive_raw_header(s, AVMEDIA_TYPE_DATA, (AVRational){ 0, 0 });
}
