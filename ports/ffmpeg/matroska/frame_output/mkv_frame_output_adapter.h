/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "mkv_frame_output.h"

typedef struct MkvFrameOutput {
    MatroskaDemuxContext *demux;
    MatroskaTrack *track;
    AVStream *stream;
    AVBufferRef *backing;
    uint8_t *input;
    uint8_t *payload;
    int size;
    MatroskaBlockMore *more;
} MkvFrameOutput;

static MkvFrameOutput *mkv_f_host(uint64_t value)
{
    return (MkvFrameOutput *)(uintptr_t)value;
}

bool ff_vive_mkv_f_kind(uint64_t host, uint64_t *wavpack, uint64_t *prores, uint64_t *signature)
{
    MkvFrameOutput *f = mkv_f_host(host);
    enum AVCodecID codec = f->stream->codecpar->codec_id;
    *wavpack = codec == AV_CODEC_ID_WAVPACK;
    *prores = codec == AV_CODEC_ID_PRORES;
    *signature = *prores ? AV_RB32(f->payload + 4) : 0;
    return true;
}

bool ff_vive_mkv_f_wavpack(uint64_t host, uint64_t *status)
{
    MkvFrameOutput *f = mkv_f_host(host);
    *status = matroska_parse_wavpack(f->track, &f->payload, &f->size);
    return true;
}

bool ff_vive_mkv_f_prores(uint64_t host, uint64_t *status)
{
    MkvFrameOutput *f = mkv_f_host(host);
    *status = matroska_parse_prores(f->track, &f->payload, &f->size);
    return true;
}

bool ff_vive_mkv_f_release_input(uint64_t host)
{
    av_freep(&mkv_f_host(host)->input);
    return true;
}

bool ff_vive_mkv_f_release_output(uint64_t host)
{
    av_free(mkv_f_host(host)->payload);
    return true;
}

bool ff_vive_mkv_f_detach(uint64_t host)
{
    mkv_f_host(host)->backing = NULL;
    return true;
}

bool ff_vive_mkv_f_props(uint64_t host, uint64_t *size, uint64_t *webm,
                         uint64_t *maximum, uint64_t *strict, uint64_t *ms)
{
    MkvFrameOutput *f = mkv_f_host(host);
    *size = f->size;
    *webm = f->demux->is_webm;
    *maximum = f->track->max_block_additional_id;
    *strict = f->demux->ctx->strict_std_compliance >= FF_COMPLIANCE_STRICT;
    *ms = f->track->ms_compat;
    return true;
}

bool ff_vive_mkv_f_attach(uint64_t host, uint64_t *status)
{
    MkvFrameOutput *f = mkv_f_host(host);
    AVPacket *packet = f->demux->pkt;
#if CONFIG_LIBVIVE_MKV_BLOCKS
    *status = matroska_frame_buffer(f->backing, f->payload, f->size, &packet->buf);
#else
    packet->buf = f->backing ? av_buffer_ref(f->backing) :
                  av_buffer_create(f->payload, f->size + AV_INPUT_BUFFER_PADDING_SIZE, NULL, NULL, 0);
    if (!packet->buf && !f->backing)
        av_free(f->payload);
    *status = packet->buf ? 0 : AVERROR(ENOMEM);
#endif
    return true;
}

bool ff_vive_mkv_f_identify(uint64_t host, uint64_t key)
{
    MkvFrameOutput *f = mkv_f_host(host);
    AVPacket *pkt = f->demux->pkt;
    pkt->data = f->payload;
    pkt->size = f->size;
    pkt->flags = key;
    pkt->stream_index = f->stream->index;
    return true;
}

bool ff_vive_mkv_f_more_size(uint64_t host, uint64_t i, uint64_t *size)
{
    *size = mkv_f_host(host)->more[i].additional.size;
    return true;
}

bool ff_vive_mkv_f_more(uint64_t host, uint64_t i, uint64_t *status)
{
    MkvFrameOutput *f = mkv_f_host(host);
    MatroskaBlockMore *row = &f->more[i];
    *status = matroska_parse_block_additional(f->demux, f->track, f->demux->pkt,
                                               row->additional.data, row->additional.size, row->additional_id);
    return true;
}

bool ff_vive_mkv_f_padding(uint64_t host, uint64_t *cell)
{
    *cell = (uintptr_t)av_packet_new_side_data(mkv_f_host(host)->demux->pkt, AV_PKT_DATA_SKIP_SAMPLES, 10);
    return true;
}

bool ff_vive_mkv_f_rescale(uint64_t host, uint64_t amount, uint64_t *count)
{
    AVRational sample = {1, mkv_f_host(host)->stream->codecpar->sample_rate};
    *count = av_rescale_q((int64_t)amount, (AVRational){1, 1000000000}, sample);
    return true;
}

bool ff_vive_mkv_f_padding_set(uint64_t cell, uint64_t count)
{
    return vive_mkv_frame_skip_samples((uint8_t *)(uintptr_t)cell, 10, count);
}

bool ff_vive_mkv_f_dts(uint64_t host, uint64_t tick)
{
    mkv_f_host(host)->demux->pkt->dts = tick;
    return true;
}

bool ff_vive_mkv_f_pts(uint64_t host, uint64_t tick)
{
    mkv_f_host(host)->demux->pkt->pts = tick;
    return true;
}

bool ff_vive_mkv_f_position(uint64_t host, uint64_t pos, uint64_t duration)
{
    AVPacket *pkt = mkv_f_host(host)->demux->pkt;
    pkt->pos = pos;
    pkt->duration = duration;
    return true;
}

bool ff_vive_mkv_f_queue(uint64_t host, uint64_t *status)
{
    MatroskaDemuxContext *m = mkv_f_host(host)->demux;
#if CONFIG_LIBVIVE_MKV_BLOCKS
    *status = matroska_queue_put(&m->queue, m->pkt);
#else
    *status = avpriv_packet_list_put(&m->queue, m->pkt, NULL, 0);
#endif
    return true;
}

bool ff_vive_mkv_f_clear(uint64_t host)
{
    av_packet_unref(mkv_f_host(host)->demux->pkt);
    return true;
}

bool ff_vive_mkv_f_log(uint64_t host, uint64_t event)
{
    MkvFrameOutput *f = mkv_f_host(host);
    AVFormatContext *s = f->demux->ctx;
    switch (event) {
    case 0: av_log(s, AV_LOG_ERROR, "Error parsing a wavpack block.\n"); break;
    case 1: av_log(s, AV_LOG_ERROR, "Error parsing a prores block.\n"); break;
    case 2:
    case 3:
        av_log(s, event == 3 ? AV_LOG_ERROR : AV_LOG_WARNING,
               "Unexpected BlockAdditions found in a Block from Track with TrackNumber %"PRIu64" where MaxBlockAdditionID is 0\n",
               f->track->num);
        break;
    }
    return true;
}

static int mkv_publish_frame(MatroskaDemuxContext *matroska, MatroskaTrack *track, AVStream *st,
                             AVBufferRef *buf, uint8_t *data, int pkt_size, uint64_t timecode, uint64_t duration,
                             int64_t pos, int key, MatroskaBlockMore *more, int count, int64_t padding)
{
    MkvFrameOutput frame = { matroska, track, st, buf, data, data, pkt_size, more };
    uint64_t status;
    if (!vive_mkv_frame_publish((uintptr_t)&frame, timecode, duration, pos, key, count, padding,
                                !!buf, AVERROR_INVALIDDATA, AVERROR(ENOMEM), &status))
        return AVERROR_BUG;
    return (int)(int64_t)status;
}
