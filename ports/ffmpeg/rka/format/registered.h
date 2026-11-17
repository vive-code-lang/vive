/* SPDX-License-Identifier: LGPL-2.1-or-later
 * RK Audio demuxer, FFmpeg, copyright 2023 Paul B Mahol. */
#include "rka_format.h"

typedef struct RKAContext { int total_frames, currentframe, last_frame_size; } RKAContext;
typedef struct RKAPacketCall { AVFormatContext *s; AVPacket *pkt; } RKAPacketCall;

/* All callbacks share the format context at offset zero. The packet itself is
 * available only while av_read_frame owns the read_packet call. */
static AVFormatContext *rka_format_of(uint64_t h)
{
    return ((RKAPacketCall *)(uintptr_t)h)->s;
}
bool ff_vive_rka_index_location(uint64_t h, uint64_t *offset, uint64_t *pos)
{
    AVIOContext *pb = rka_format_of(h)->pb;
    *offset = avio_rl32(pb);
    *pos = avio_tell(pb);
    return true;
}
bool ff_vive_rka_time_base(uint64_t h, uint64_t rate)
{
    AVStream *st = rka_format_of(h)->streams[0];
    avpriv_set_pts_info(st, 64, 1, rate);
    st->start_time = 0;
    return true;
}
bool ff_vive_rka_seek(uint64_t h, uint64_t pos, uint64_t *result)
{
    *result = avio_seek(rka_format_of(h)->pb, (int64_t)pos, SEEK_SET);
    return true;
}
bool ff_vive_rka_format_eof(uint64_t h, uint64_t *end)
{
    *end = avio_feof(rka_format_of(h)->pb);
    return true;
}
bool ff_vive_rka_size24(uint64_t h, uint64_t *size)
{
    *size = avio_rl24(rka_format_of(h)->pb);
    return true;
}
bool ff_vive_rka_add_entry(uint64_t h, uint64_t pos, uint64_t ts, uint64_t n, uint64_t *code)
{
    *code = (int64_t)av_add_index_entry(rka_format_of(h)->streams[0], pos, ts, n, 0, AVINDEX_KEYFRAME);
    return true;
}
bool ff_vive_rka_audio(uint64_t h, uint64_t rate, uint64_t channels, uint64_t depth,
                       uint64_t duration, uint64_t total, uint64_t last)
{
    AVFormatContext *s = rka_format_of(h);
    RKAContext *c = s->priv_data;
    AVStream *st = s->streams[0];
    c->total_frames = total;
    c->last_frame_size = last;
    st->codecpar->codec_type = AVMEDIA_TYPE_AUDIO;
    st->codecpar->codec_id = AV_CODEC_ID_RKA;
    st->codecpar->ch_layout.nb_channels = channels;
    st->codecpar->sample_rate = rate;
    st->codecpar->bits_per_raw_sample = depth;
    st->duration = duration;
    return true;
}
bool ff_vive_rka_tags(uint64_t h)
{
    ff_ape_parse_tag(rka_format_of(h));
    return true;
}
bool ff_vive_rka_get_packet(uint64_t h, uint64_t row, uint64_t *code)
{
    RKAPacketCall *j = (void *)(uintptr_t)h;
    *code = (int64_t)av_get_packet(j->s->pb, j->pkt, ffstream(j->s->streams[0])->index_entries[row].size);
    return true;
}
bool ff_vive_rka_packet_timestamps(uint64_t h, uint64_t row, uint64_t duration)
{
    RKAPacketCall *j = (void *)(uintptr_t)h;
    j->pkt->dts = ffstream(j->s->streams[0])->index_entries[row].timestamp;
    j->pkt->duration = duration;
    return true;
}
bool ff_vive_rka_index_search(uint64_t h, uint64_t stream, uint64_t ts, uint64_t flags,
                              uint64_t *index, uint64_t *position)
{
    AVStream *st = rka_format_of(h)->streams[stream];
    int i = av_index_search_timestamp(st, (int64_t)ts, flags);
    *index = (int64_t)i;
    *position = i < 0 ? 0 : ffstream(st)->index_entries[i].pos;
    return true;
}

static int rka_probe(const AVProbeData *p)
{
    uint64_t score;
    /* AVProbeData guarantees AVPROBE_PADDING_SIZE trailing zero bytes. */
    return vive_rka_probe(p->buf, (size_t)p->buf_size + AVPROBE_PADDING_SIZE,
                          AVPROBE_SCORE_EXTENSION, &score) ? (int)score : 0;
}
static int rka_read_header(AVFormatContext *s)
{
    AVStream *st = avformat_new_stream(s, NULL);
    if (!st) return AVERROR(ENOMEM);
    int ret = ff_get_extradata(s, st->codecpar, s->pb, 16);
    if (ret < 0) return ret;
    RKAPacketCall call = { s, NULL };
    uint64_t result;
    return vive_rka_read_header((uintptr_t)&call, st->codecpar->extradata, st->codecpar->extradata_size,
                                !!(s->pb->seekable & AVIO_SEEKABLE_NORMAL), (int64_t)AVERROR_INVALIDDATA,
                                &result) ? (int)result : AVERROR_INVALIDDATA;
}
static int rka_read_packet(AVFormatContext *s, AVPacket *pkt)
{
    RKAContext *c = s->priv_data;
    RKAPacketCall call = { s, pkt };
    uint64_t result, next;
    if (!vive_rka_read_packet((uintptr_t)&call,c->currentframe,ffstream(s->streams[0])->nb_index_entries,
                              c->total_frames,c->last_frame_size,(int64_t)AVERROR_EOF,&result,&next))
        return AVERROR_INVALIDDATA;
    c->currentframe = next;
    return (int)result;
}
static int rka_read_seek(AVFormatContext *s, int stream, int64_t ts, int flags)
{
    RKAContext *c = s->priv_data;
    RKAPacketCall call = { s, NULL };
    uint64_t result, next;
    if (!vive_rka_read_seek((uintptr_t)&call,stream,ts,flags,c->currentframe,&result,&next)) return -1;
    c->currentframe = next;
    return (int)result;
}
