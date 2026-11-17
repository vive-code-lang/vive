/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "packets_abi.h"

static AVFormatContext *caf_pk_context(uint64_t job)
{
    return (AVFormatContext *)(uintptr_t)job;
}

bool ff_vive_caf_pk_tell(uint64_t job, uint64_t *position)
{
    *position = avio_tell(caf_pk_context(job)->pb);
    return true;
}

bool ff_vive_caf_pk_seek(uint64_t job, uint64_t position, uint64_t *actual)
{
    *actual = avio_seek(caf_pk_context(job)->pb, (int64_t)position, SEEK_SET);
    return true;
}

bool ff_vive_caf_pk_eof(uint64_t job, uint64_t *ended)
{
    *ended = !!avio_feof(caf_pk_context(job)->pb);
    return true;
}

bool ff_vive_caf_pk_get8(uint64_t job, uint64_t *value)
{
    *value = avio_r8(caf_pk_context(job)->pb);
    return true;
}

bool ff_vive_caf_pk_get32(uint64_t job, uint64_t *value)
{
    *value = avio_rb32(caf_pk_context(job)->pb);
    return true;
}

bool ff_vive_caf_pk_get64(uint64_t job, uint64_t *value)
{
    *value = avio_rb64(caf_pk_context(job)->pb);
    return true;
}

bool ff_vive_caf_pk_geometry(uint64_t job, uint64_t *align, uint64_t *step,
                             uint64_t *start, uint64_t *size)
{
    const CafContext *caf = caf_pk_context(job)->priv_data;
    *align = caf->bytes_per_packet;
    *step = caf->frames_per_packet;
    *start = caf->data_start;
    *size = caf->data_size;
    return true;
}

bool ff_vive_caf_pk_clock(uint64_t job, uint64_t *ordinal, uint64_t *timestamp, uint64_t *padding)
{
    AVFormatContext *s = caf_pk_context(job);
    const CafContext *caf = s->priv_data;
    *ordinal = caf->packet_cnt;
    *timestamp = caf->frame_cnt;
    *padding = s->streams[0]->codecpar->initial_padding;
    return true;
}

bool ff_vive_caf_pk_totals(uint64_t job, uint64_t *packets, uint64_t *bytes, uint64_t *frames,
                           uint64_t *remainder, uint64_t *entries)
{
    AVFormatContext *s = caf_pk_context(job);
    const CafContext *caf = s->priv_data;
    *packets = caf->num_packets;
    *bytes = caf->num_bytes;
    *frames = s->streams[0]->duration;
    *remainder = caf->remainder;
    *entries = ffstream(s->streams[0])->nb_index_entries;
    return true;
}

bool ff_vive_caf_pk_frames(uint64_t job, uint64_t frames)
{
    caf_pk_context(job)->streams[0]->nb_frames = frames;
    return true;
}

bool ff_vive_caf_pk_padding(uint64_t job, uint64_t frames, uint64_t first, uint64_t priming,
                            uint64_t remainder, uint64_t *opus, uint64_t *extra)
{
    AVFormatContext *s = caf_pk_context(job);
    CafContext *caf = s->priv_data;
    AVStream *st = s->streams[0];
    caf->remainder = remainder;
    caf->frame_cnt = first;
    st->codecpar->initial_padding = (int32_t)priming;
    st->nb_frames = frames;
    *opus = st->codecpar->codec_id == AV_CODEC_ID_OPUS;
    *extra = st->codecpar->extradata_size;
    return true;
}

bool ff_vive_caf_pk_cookie16(uint64_t job, uint64_t offset, uint64_t value)
{
    AV_WL16A(caf_pk_context(job)->streams[0]->codecpar->extradata + offset, value);
    return true;
}

bool ff_vive_caf_pk_duration(uint64_t job, uint64_t duration)
{
    caf_pk_context(job)->streams[0]->duration = duration;
    return true;
}

bool ff_vive_caf_pk_index_add(uint64_t job, uint64_t pos, uint64_t timestamp, uint64_t *result)
{
    *result = av_add_index_entry(caf_pk_context(job)->streams[0], pos, timestamp, 0, 0, AVINDEX_KEYFRAME);
    return true;
}

bool ff_vive_caf_pk_index_find(uint64_t job, uint64_t timestamp, uint64_t flags, uint64_t *index)
{
    *index = av_index_search_timestamp(caf_pk_context(job)->streams[0], timestamp, flags);
    return true;
}

bool ff_vive_caf_pk_entry(uint64_t job, uint64_t ordinal, uint64_t *pos, uint64_t *timestamp)
{
    const AVIndexEntry *entry = &ffstream(caf_pk_context(job)->streams[0])->index_entries[ordinal];
    *pos = entry->pos;
    *timestamp = entry->timestamp;
    return true;
}

bool ff_vive_caf_pk_bad_table(uint64_t job)
{
    av_log(caf_pk_context(job), AV_LOG_ERROR, "error reading packet table\n");
    return true;
}

bool ff_vive_caf_pk_table_done(uint64_t job, uint64_t packets, uint64_t bytes)
{
    CafContext *caf = caf_pk_context(job)->priv_data;
    caf->num_packets = packets;
    caf->num_bytes = bytes;
    return true;
}

bool ff_vive_caf_pk_get_packet(uint64_t job, uint64_t packet, uint64_t size, uint64_t *result)
{
    *result = av_get_packet(caf_pk_context(job)->pb, (AVPacket *)(uintptr_t)packet, (int)size);
    return true;
}

bool ff_vive_caf_pk_skip_samples(uint64_t packet, uint64_t size, uint64_t counts, uint64_t *made)
{
    uint8_t *side = av_packet_new_side_data((AVPacket *)(uintptr_t)packet, AV_PKT_DATA_SKIP_SAMPLES, size);
    *made = side != NULL;
    if (side)
        AV_WL64(side, counts);
    return true;
}

bool ff_vive_caf_pk_publish(uint64_t packet, uint64_t size, uint64_t duration, uint64_t timestamp)
{
    AVPacket *pkt = (AVPacket *)(uintptr_t)packet;
    pkt->duration = duration;
    pkt->size = size;
    pkt->stream_index = 0;
    pkt->dts = pkt->pts = timestamp;
    return true;
}

bool ff_vive_caf_pk_cursor(uint64_t job, uint64_t ordinal, uint64_t timestamp)
{
    CafContext *caf = caf_pk_context(job)->priv_data;
    caf->packet_cnt = ordinal;
    caf->frame_cnt = timestamp;
    return true;
}

static int read_pakt_chunk(AVFormatContext *s, int64_t size)
{
    uint64_t status;
    return vive_caf_packet_read_table((uintptr_t)s, size, INT32_MAX / sizeof(AVIndexEntry),
                                      AVERROR_INVALIDDATA, &status) ? (int)status : AVERROR_INVALIDDATA;
}

static int read_packet(AVFormatContext *s, AVPacket *pkt)
{
    uint64_t status;
    return vive_caf_packet_read((uintptr_t)s, (uintptr_t)pkt, AVERROR_EOF, AVERROR_INVALIDDATA,
                                AVERROR(ENOMEM), &status) ? (int)status : AVERROR_INVALIDDATA;
}

static int read_seek(AVFormatContext *s, int stream_index, int64_t timestamp, int flags)
{
    uint64_t status;
    return vive_caf_packet_seek((uintptr_t)s, timestamp, flags, &status) ? (int)status : -1;
}
