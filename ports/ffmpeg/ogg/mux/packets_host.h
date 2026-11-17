/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "packets_abi.h"

typedef struct ViveOggPacket {
    AVStream *stream;
    AVPacket *packet;
    const uint8_t *metadata;
    size_t metadata_size;
} ViveOggPacket;

bool ff_vive_om_stream(uint64_t ctx, uint64_t i, uint64_t *stream)
{
    *stream = (uintptr_t)op_format(ctx)->streams[i]->priv_data;
    return true;
}
bool ff_vive_om_header_size(uint64_t stream, uint64_t i, uint64_t *size)
{
    *size = op_stream(stream)->header_len[i];
    return true;
}
bool ff_vive_om_buffer_header(uint64_t ctx, uint64_t stream, uint64_t i, uint64_t *status)
{
    AVFormatContext *s = op_format(ctx);
    OGGStreamContext *os = op_stream(stream);
    *status = (int64_t)ogg_buffer_data(s, s->streams[os->page.stream_index], os->header[i],
                                       os->header_len[i], 0, 1);
    return true;
}
bool ff_vive_om_bos(uint64_t stream) { op_stream(stream)->page.flags |= 2; return true; }
bool ff_vive_om_start(uint64_t stream, uint64_t value) { op_stream(stream)->page.start_granule = value; return true; }
bool ff_vive_om_pending(uint64_t stream, uint64_t *pending) { *pending = op_stream(stream)->page.segments_count; return true; }

bool ff_vive_om_packet_fields(uint64_t job, uint64_t *kind, uint64_t *pts, uint64_t *duration,
                             uint64_t *key, uint64_t *first, uint64_t *last, uint64_t *anchor,
                             uint64_t *shift, uint64_t *revision, uint64_t *padding, uint64_t *rate,
                             uint64_t *num, uint64_t *den, uint64_t *start)
{
    ViveOggPacket *j = (ViveOggPacket *)(uintptr_t)job;
    AVStream *st = j->stream;
    OGGStreamContext *os = st->priv_data;
    *kind = op_codec_kind(st->codecpar->codec_id);
    *start = os->page.start_granule;
    *pts = j->packet->pts;
    *duration = j->packet->duration;
    *key = j->packet->flags & AV_PKT_FLAG_KEY;
    *first = j->packet->data ? j->packet->data[0] : 0;
    *last = os->last_granule;
    *anchor = os->last_kf_pts;
    *shift = os->kfgshift;
    *revision = os->vrev;
    *padding = (int64_t)st->codecpar->initial_padding;
    *rate = (int64_t)st->codecpar->sample_rate;
    *num = (int64_t)st->time_base.num;
    *den = (int64_t)st->time_base.den;
    return true;
}
bool ff_vive_om_packet_start(uint64_t stream, uint64_t pts, uint64_t anchor)
{
    OGGStreamContext *os = op_stream(stream);
    os->last_kf_pts = anchor;
    os->page.start_granule = pts;
    return true;
}
bool ff_vive_om_sent(uint64_t stream, uint64_t granule)
{
    OGGStreamContext *os = op_stream(stream);
    os->last_granule = granule;
    os->packet_seen = 1;
    return true;
}
bool ff_vive_om_reinitialize(uint64_t ctx, uint64_t *status)
{
    *status = (int64_t)ogg_init(op_format(ctx));
    return true;
}
bool ff_vive_om_metadata(uint64_t job, uint64_t *status)
{
    ViveOggPacket *j = (ViveOggPacket *)(uintptr_t)job;
    av_dict_free(&j->stream->metadata);
    *status = (int64_t)av_packet_unpack_dictionary(j->metadata, j->metadata_size, &j->stream->metadata);
    return true;
}
bool ff_vive_om_warning(uint64_t ctx, uint64_t reason)
{
    av_log(op_format(ctx), AV_LOG_WARNING, "%s", reason == 1
           ? "Multiple streams present: cannot insert new metadata!\n"
           : "Inserting metadata is only supported for vorbis, flac and opus streams!\n");
    return true;
}
bool ff_vive_om_failed(uint64_t ctx, uint64_t failed)
{
    ((OGGContext *)op_format(ctx)->priv_data)->failed = failed;
    return true;
}

static int ogg_write_header(AVFormatContext *s)
{
    uint64_t status;
    return vive_ogg_mux_header((uintptr_t)s, s->nb_streams, &status) ? (int)status : AVERROR_EXTERNAL;
}
static int om_flush(AVFormatContext *s, int mode)
{
    uint64_t status;
    return vive_ogg_mux_flush((uintptr_t)s, s->nb_streams, mode, &status) ? (int)status : AVERROR_EXTERNAL;
}
static int ogg_write_packet(AVFormatContext *s, AVPacket *pkt)
{
    if (!pkt)
        return om_flush(s, 2);
    AVStream *st = s->streams[pkt->stream_index];
    OGGStreamContext *os = st->priv_data;
    OGGContext *ogg = s->priv_data;
    ViveOggPacket j = { .stream = st, .packet = pkt };
    j.metadata = av_packet_get_side_data(pkt, AV_PKT_DATA_STRINGS_METADATA, &j.metadata_size);
    uint64_t status;
    return vive_ogg_mux_packet((uintptr_t)s, (uintptr_t)&j, (uintptr_t)os, pkt->data, pkt->size,
                               s->nb_streams, pkt->side_data_elems, j.metadata != NULL, os->packet_seen,
                               op_codec_kind(st->codecpar->codec_id),
                               ogg->failed, AVERROR_INVALIDDATA, &status) ? (int)status : AVERROR_EXTERNAL;
}
static int ogg_write_trailer(AVFormatContext *s) { return om_flush(s, 1); }
