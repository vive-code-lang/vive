/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "mkv_codec_frames.h"

typedef struct MkvCodecBuffer {
    MatroskaTrack *track;
    uint8_t *data;
    size_t capacity;
} MkvCodecBuffer;

typedef struct MkvCodecPacket {
    MatroskaDemuxContext *demux;
    MatroskaTrack *track;
    AVStream *stream;
} MkvCodecPacket;

static MkvCodecBuffer *mkv_codec_buf(uint64_t word) { return (MkvCodecBuffer *)(uintptr_t)word; }
static MkvCodecPacket *mkv_codec_pkt(uint64_t word) { return (MkvCodecPacket *)(uintptr_t)word; }

bool ff_vive_mkv_codec_version(uint64_t host, uint64_t *version)
{
    AVCodecParameters *p = mkv_codec_buf(host)->track->stream->codecpar;
    av_assert1(p->extradata_size >= 2);
    *version = AV_RL16(p->extradata);
    return true;
}

bool ff_vive_mkv_codec_grow(uint64_t host, uint64_t size, uint64_t *allocated)
{
    MkvCodecBuffer *b = mkv_codec_buf(host);
    void *memory = av_realloc(b->data, size);
    *allocated = !!memory;
    if (memory) {
        b->data = memory;
        b->capacity = size;
    }
    return true;
}

bool ff_vive_mkv_codec_new(uint64_t host, uint64_t size, uint64_t *allocated)
{
    MkvCodecBuffer *b = mkv_codec_buf(host);
    b->data = av_malloc(size);
    b->capacity = size;
    *allocated = !!b->data;
    return true;
}

bool ff_vive_mkv_codec_release(uint64_t host)
{
    av_freep(&mkv_codec_buf(host)->data);
    return true;
}

bool ff_vive_mkv_codec_piece(uint64_t host, uint64_t at, uint64_t version, uint64_t samples,
                             uint64_t flags, uint64_t crc, const uint8_t *src, size_t count)
{
    MkvCodecBuffer *b = mkv_codec_buf(host);
    return vive_mkv_codec_wv_piece(b->data + at, b->capacity - at, src, count, version, samples, flags, crc);
}

bool ff_vive_mkv_codec_prores(uint64_t host, uint64_t padding, const uint8_t *src, size_t length)
{
    MkvCodecBuffer *b = mkv_codec_buf(host);
    return vive_mkv_codec_prores_bytes(b->data, b->capacity,src,length,padding);
}

bool ff_vive_mkv_codec_pad(uint64_t host, uint64_t index, uint64_t length)
{
    return vive_mkv_codec_clear_buffer(mkv_codec_buf(host)->data + index, length);
}

bool ff_vive_mkv_text_slice(uint64_t host, uint64_t kind, const uint8_t *src, size_t length, uint64_t *status)
{
    AVPacket *pkt = mkv_codec_pkt(host)->demux->pkt;
    uint8_t *dst;
    if (kind == 0) {
        int res = av_new_packet(pkt, length);
        *status = res;
        if (res < 0)
            return true;
        dst = pkt->data;
    } else {
        enum AVPacketSideDataType type = kind == 1 ? AV_PKT_DATA_WEBVTT_IDENTIFIER : AV_PKT_DATA_WEBVTT_SETTINGS;
        dst = av_packet_new_side_data(pkt, type, length);
        if (!dst) {
            *status = AVERROR(ENOMEM);
            return true;
        }
        *status = 0;
    }
    return vive_mkv_codec_copy_field(src, length, dst, length);
}

bool ff_vive_mkv_text_stamp(uint64_t host, uint64_t time, uint64_t duration, uint64_t pos)
{
    MkvCodecPacket *f = mkv_codec_pkt(host);
    AVPacket *pkt = f->demux->pkt;
    pkt->stream_index = f->stream->index;
    pkt->pts = time;
    pkt->duration = duration;
    pkt->pos = pos;
    return true;
}

bool ff_vive_mkv_codec_put(uint64_t host, uint64_t *status)
{
    MatroskaDemuxContext *m = mkv_codec_pkt(host)->demux;
#if CONFIG_LIBVIVE_MKV_BLOCKS
    *status = matroska_queue_put(&m->queue, m->pkt);
#else
    *status = avpriv_packet_list_put(&m->queue, m->pkt, NULL, 0);
#endif
    return true;
}

bool ff_vive_mkv_codec_clear(uint64_t host)
{
    av_packet_unref(mkv_codec_pkt(host)->demux->pkt);
    return true;
}

bool ff_vive_mkv_real_time(uint64_t host, uint64_t time)
{
    mkv_codec_pkt(host)->track->audio.buf_timecode = time;
    return true;
}

bool ff_vive_mkv_real_counts(uint64_t host, uint64_t group, uint64_t pending)
{
    MatroskaTrackAudio *a = &mkv_codec_pkt(host)->track->audio;
    a->sub_packet_cnt = group;
    a->pkt_cnt = pending;
    return true;
}

bool ff_vive_mkv_real_sipr(uint64_t host)
{
    MatroskaTrackAudio *a = &mkv_codec_pkt(host)->track->audio;
    ff_rm_reorder_sipr_data(a->buf, a->sub_packet_h, a->frame_size);
    return true;
}

bool ff_vive_mkv_real_new(uint64_t host, uint64_t size, uint64_t *status)
{
    *status = av_new_packet(mkv_codec_pkt(host)->demux->pkt, size);
    return true;
}

bool ff_vive_mkv_real_copy(uint64_t host, const uint8_t *src, size_t length)
{
    AVPacket *pkt = mkv_codec_pkt(host)->demux->pkt;
    return vive_mkv_codec_copy_field(src, length, pkt->data, pkt->size);
}

bool ff_vive_mkv_real_stamp(uint64_t host, uint64_t pending, uint64_t pos)
{
    MkvCodecPacket *f = mkv_codec_pkt(host);
    MatroskaTrackAudio *a = &f->track->audio;
    AVPacket *pkt = f->demux->pkt;
    a->pkt_cnt = pending;
    pkt->pts = a->buf_timecode;
    a->buf_timecode = AV_NOPTS_VALUE;
    pkt->pos = pos;
    pkt->stream_index = f->stream->index;
    return true;
}

bool ff_vive_mkv_real_log(uint64_t host, uint64_t mode)
{
    AVFormatContext *s = mkv_codec_pkt(host)->demux->ctx;
    if (mode == 1) av_log(s, AV_LOG_ERROR, "Corrupt int4 RM-style audio packet size\n");
    else if (mode == 2) av_log(s, AV_LOG_ERROR, "Corrupt sipr RM-style audio packet size\n");
    else av_log(s, AV_LOG_ERROR, "Corrupt generic RM-style audio packet size\n");
    return true;
}
