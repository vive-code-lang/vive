/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "ape_format_exports.h"

typedef struct APEFormatJob {
    AVFormatContext *format;
    AVPacket *packet;
} APEFormatJob;

static APEFormatJob *ape_format_job(uint64_t raw)
{
    return (APEFormatJob *)(uintptr_t)raw;
}

static APEFrame *ape_buffer_entry(uint64_t handle, uint64_t index);

static int ape_probe(const AVProbeData *p)
{
    uint64_t score;
    return vive_ape_format_probe(p->buf, p->buf_size, &score) ? (int)score : 0;
}

bool ff_vive_apef_eof(uint64_t raw, uint64_t *result)
{
    *result = !!avio_feof(ape_format_job(raw)->format->pb);
    return true;
}

bool ff_vive_apef_frame(uint64_t raw, uint64_t index, uint64_t *pos, uint64_t *size,
                        uint64_t *skip, uint64_t *pts)
{
    APEContext *ape = ape_format_job(raw)->format->priv_data;
    const APEFrame *frame = ape_buffer_entry((uintptr_t)ape->frame_storage, index);
    if (!frame) return false;
    *pos = frame->pos;
    *size = frame->size;
    *skip = frame->skip;
    *pts = frame->pts;
    return true;
}

bool ff_vive_apef_seek(uint64_t raw, uint64_t pos, uint64_t *status)
{
    *status = avio_seek(ape_format_job(raw)->format->pb, pos, SEEK_SET);
    return true;
}

bool ff_vive_apef_packet(uint64_t raw, uint64_t size, uint64_t *lease, uint64_t *status)
{
    *status = av_new_packet(ape_format_job(raw)->packet, size);
    *lease = raw;
    return true;
}

bool ff_vive_apef_payload(uint64_t raw, uint64_t header, uint64_t size, uint64_t blocks,
                          uint64_t skip, uint64_t *status)
{
    APEFormatJob *job = ape_format_job(raw);
    AVPacket *pkt = job->packet;
    size_t extent = 0;
    if (pkt->buf && pkt->data && pkt->size >= 0) {
        uintptr_t offset = (uintptr_t)pkt->data - (uintptr_t)pkt->buf->data;
        if (offset <= pkt->buf->size)
            extent = FFMIN(pkt->buf->size - offset, (size_t)pkt->size);
    }
    if (!vive_ape_packet_prefix(pkt->data, extent, header, size, blocks, skip)) {
        *status = AVERROR_INVALIDDATA;
        return true;
    }
    *status = avio_read(job->format->pb, pkt->data + header, size);
    return true;
}

bool ff_vive_apef_publish(uint64_t raw, uint64_t size, uint64_t pts, uint64_t stream, uint64_t duration)
{
    AVPacket *pkt = ape_format_job(raw)->packet;
    pkt->size = size;
    pkt->pts = pts;
    pkt->stream_index = stream;
    pkt->duration = duration;
    return true;
}

bool ff_vive_apef_unref(uint64_t raw)
{
    av_packet_unref(ape_format_job(raw)->packet);
    return true;
}

bool ff_vive_apef_bad_size(uint64_t raw, uint64_t size)
{
    av_log(ape_format_job(raw)->format, AV_LOG_ERROR, "invalid packet size: %8"PRId64"\n", (int64_t)size);
    return true;
}

bool ff_vive_apef_find(uint64_t raw, uint64_t stream, uint64_t timestamp, uint64_t flags, uint64_t *index)
{
    *index = av_index_search_timestamp(ape_format_job(raw)->format->streams[stream], timestamp, flags);
    return true;
}

bool ff_vive_apef_index_pos(uint64_t raw, uint64_t stream, uint64_t index, uint64_t *pos)
{
    *pos = ffstream(ape_format_job(raw)->format->streams[stream])->index_entries[index].pos;
    return true;
}

static int ape_read_packet(AVFormatContext *s, AVPacket *pkt)
{
    APEFormatJob job = { s, pkt };
    APEContext *ape = s->priv_data;
    uint64_t status, next;
    if (!vive_ape_read_packet((uintptr_t)&job, ape->currentframe, ape->totalframes,
                              ape->blocksperframe, ape->finalframeblocks, AVERROR_EOF,
                              AVERROR_INVALIDDATA, AVERROR_EXTERNAL, &status, &next))
        return AVERROR_EXTERNAL;
    ape->currentframe = next;
    return (int)status;
}

static int ape_read_seek(AVFormatContext *s, int stream, int64_t ts, int flags)
{
    APEFormatJob job = { s, NULL };
    APEContext *ape = s->priv_data;
    uint64_t status, next;
    if (!vive_ape_read_seek((uintptr_t)&job, stream, ts, flags, ape->currentframe, &status, &next))
        return AVERROR_EXTERNAL;
    ape->currentframe = next;
    return (int)status;
}

#include "ape_header_registered.h"
