/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "fields_queue_abi.h"

static int has_decode_delay_been_guessed(AVStream *);

static PacketListEntry *get_next_pkt(AVFormatContext *s, AVStream *st, PacketListEntry *entry)
{
    FormatContextInternal *fci = ff_fc_internal(s);
    uint64_t next;
    av_assert0(vive_dmq_next((uintptr_t)entry, (uintptr_t)entry->next,
                             (uintptr_t)fci->fc.packet_buffer.tail, (uintptr_t)fci->parse_queue.head, &next));
    return (PacketListEntry *)(uintptr_t)next;
}

static inline void dmq_insert_pts(int64_t *window, int delay, int64_t pts)
{
    av_assert0(vive_dmq_insert((uint8_t *)window, (size_t)(FFMAX(delay, 0) + 1) * sizeof(*window),
                               (int64_t)delay, pts, HAVE_BIGENDIAN));
}

static int64_t select_from_pts_buffer(AVStream *st, int64_t *window, int64_t dts)
{
    FFStream *sti = ffstream(st);
    uint64_t out;
    av_assert0(vive_dmq_select((const uint8_t *)window, sizeof(sti->pts_buffer),
                 (uint8_t *)sti->pts_reorder_error, sizeof(sti->pts_reorder_error),
                 sti->pts_reorder_error_count, sizeof(sti->pts_reorder_error_count),
                 (int64_t)sti->avctx->has_b_frames, st->codecpar->codec_id,
                 AV_CODEC_ID_H264, AV_CODEC_ID_HEVC, AV_CODEC_ID_VVC, dts, HAVE_BIGENDIAN, &out));
    return (int64_t)out;
}

static void update_dts_from_pts(AVFormatContext *s, int index, PacketListEntry *head)
{
    AVStream *st = s->streams[index];
    FFStream *sti = ffstream(st);
    int64_t window[MAX_REORDER_DELAY + 1];
    av_assert0(vive_dmq_reorder((uint8_t *)window, sizeof(window),
                 (uint8_t *)sti->pts_reorder_error, sizeof(sti->pts_reorder_error),
                 sti->pts_reorder_error_count, sizeof(sti->pts_reorder_error_count),
                 (uintptr_t)s, (int64_t)index, (uintptr_t)head, (int64_t)sti->avctx->has_b_frames,
                 st->codecpar->codec_id, AV_CODEC_ID_H264, AV_CODEC_ID_HEVC, AV_CODEC_ID_VVC, HAVE_BIGENDIAN));
}

static void update_initial_timestamps(AVFormatContext *s, int index, int64_t dts, int64_t pts, AVPacket *pkt)
{
    av_assert0(vive_dmq_timestamps((uintptr_t)s, (uintptr_t)s->streams[index], (int64_t)index,
                                   dts, pts, (uintptr_t)pkt, RELATIVE_TS_BASE));
}

static void update_initial_durations(AVFormatContext *s, AVStream *st, int index, int64_t duration)
{
    av_assert0(vive_dmq_durations((uintptr_t)s, (uintptr_t)st, (int64_t)index, duration, RELATIVE_TS_BASE));
}

bool ff_vive_dmq_heads(uint64_t context, uint64_t *buffered, uint64_t *parsed)
{
    FormatContextInternal *s = ff_fc_internal((AVFormatContext *)(uintptr_t)context);
    *buffered = (uintptr_t)s->fc.packet_buffer.head;
    *parsed = (uintptr_t)s->parse_queue.head;
    return true;
}

bool ff_vive_dmq_entry(uint64_t context, uint64_t node, uint64_t *next, uint64_t *index,
                       uint64_t *pts, uint64_t *dts, uint64_t *duration)
{
    PacketListEntry *e = (PacketListEntry *)(uintptr_t)node;
    *next = (uintptr_t)get_next_pkt((AVFormatContext *)(uintptr_t)context, NULL, e);
    *index = (int64_t)e->pkt.stream_index;
    *pts = e->pkt.pts;
    *dts = e->pkt.dts;
    *duration = e->pkt.duration;
    return true;
}

bool ff_vive_dmq_write(uint64_t node, uint64_t flags, uint64_t pts, uint64_t dts, uint64_t duration)
{
    AVPacket *p = &((PacketListEntry *)(uintptr_t)node)->pkt;
    if (flags & 1) p->pts = pts;
    if (flags & 2) p->dts = dts;
    if (flags & 4) p->duration = duration;
    return true;
}

bool ff_vive_dmq_history(uint64_t stream, uint64_t *first, uint64_t *current, uint64_t *start, uint64_t *done)
{
    AVStream *st = (AVStream *)(uintptr_t)stream;
    const FFStream *sti = cffstream(st);
    *first = sti->first_dts; *current = sti->cur_dts; *start = st->start_time;
    *done = sti->update_initial_durations_done;
    return true;
}

bool ff_vive_dmq_history_set(uint64_t stream, uint64_t field, uint64_t value)
{
    AVStream *st = (AVStream *)(uintptr_t)stream;
    FFStream *sti = ffstream(st);
    switch (field) {
    case 0: sti->first_dts = value; break;
    case 1: sti->cur_dts = value; break;
    case 2: st->start_time = value; break;
    case 3: sti->update_initial_durations_done = value; break;
    }
    return true;
}

bool ff_vive_dmq_audio(uint64_t stream, uint64_t *audio, uint64_t *rate, uint64_t *skip,
                       uint64_t *num, uint64_t *den)
{
    AVStream *st = (AVStream *)(uintptr_t)stream;
    *audio = st->codecpar->codec_type == AVMEDIA_TYPE_AUDIO;
    *rate = (int64_t)st->codecpar->sample_rate;
    *skip = (int64_t)cffstream(st)->skip_samples;
    *num = (int64_t)st->time_base.num;
    *den = (int64_t)st->time_base.den;
    return true;
}

bool ff_vive_dmq_delay(uint64_t stream, uint64_t *delay)
{
    *delay = (int64_t)cffstream((AVStream *)(uintptr_t)stream)->avctx->has_b_frames;
    return true;
}

bool ff_vive_dmq_guessed(uint64_t stream, uint64_t *yes)
{
    *yes = has_decode_delay_been_guessed((AVStream *)(uintptr_t)stream);
    return true;
}

bool ff_vive_dmq_reorder(uint64_t context, uint64_t index, uint64_t head)
{
    update_dts_from_pts((AVFormatContext *)(uintptr_t)context, index, (PacketListEntry *)(uintptr_t)head);
    return true;
}

bool ff_vive_dmq_discard(uint64_t packet, uint64_t *yes)
{
    *yes = !!(((AVPacket *)(uintptr_t)packet)->flags & AV_PKT_FLAG_DISCARD);
    return true;
}

bool ff_vive_dmq_log(uint64_t context, uint64_t first, uint64_t node)
{
    AVFormatContext *s = (AVFormatContext *)(uintptr_t)context;
    if (!node) {
        av_log(s, AV_LOG_DEBUG, "first_dts %s but no packet with dts in the queue\n", av_ts2str((int64_t)first));
    } else {
        const AVPacket *p = &((PacketListEntry *)(uintptr_t)node)->pkt;
        av_log(s, AV_LOG_DEBUG, "first_dts %s not matching first dts %s (pts %s, duration %"PRId64") in the queue\n",
               av_ts2str((int64_t)first), av_ts2str(p->dts), av_ts2str(p->pts), p->duration);
    }
    return true;
}
