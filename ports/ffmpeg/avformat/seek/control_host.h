/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "control_abi.h"

static AVFormatContext *sc_ctx(uint64_t h) { return (AVFormatContext *)(uintptr_t)h; }
static AVStream *sc_stream(uint64_t h) { return (AVStream *)(uintptr_t)h; }
static AVPacket *sc_packet(uint64_t h) { return (AVPacket *)(uintptr_t)h; }
static AVIndexEntry *sc_entry(uint64_t h) { return (AVIndexEntry *)(uintptr_t)h; }

bool ff_vive_sctl_caps(uint64_t ctx, uint64_t *old, uint64_t *ranged, uint64_t *stamp,
                       uint64_t *flags)
{
    const FFInputFormat *fmt = ffifmt(sc_ctx(ctx)->iformat);
    *old = !!fmt->read_seek;
    *ranged = !!fmt->read_seek2;
    *stamp = !!fmt->read_timestamp;
    *flags = fmt->p.flags;
    return true;
}

bool ff_vive_sctl_stream_count(uint64_t ctx, uint64_t *n)
{
    *n = sc_ctx(ctx)->nb_streams;
    return true;
}

bool ff_vive_sctl_seek_any(uint64_t ctx, uint64_t *any)
{
    *any = sc_ctx(ctx)->seek2any;
    return true;
}

bool ff_vive_sctl_errors(uint64_t *invalid, uint64_t *again)
{
    *invalid = AVERROR(EINVAL);
    *again = AVERROR(EAGAIN);
    return true;
}

bool ff_vive_sctl_default_stream(uint64_t ctx, uint64_t *ordinal)
{
    *ordinal = av_find_default_stream_index(sc_ctx(ctx));
    return true;
}

bool ff_vive_sctl_stream_at(uint64_t ctx, uint64_t ordinal, uint64_t *stream)
{
    *stream = (uintptr_t)sc_ctx(ctx)->streams[ordinal];
    return true;
}

bool ff_vive_sctl_time_base(uint64_t stream, uint64_t *num, uint64_t *den)
{
    const AVRational base = sc_stream(stream)->time_base;
    *num = base.num;
    *den = base.den;
    return true;
}

bool ff_vive_sctl_read_seek(uint64_t ctx, uint64_t ordinal, uint64_t target, uint64_t flags,
                            uint64_t *status)
{
    AVFormatContext *s = sc_ctx(ctx);
    *status = ffifmt(s->iformat)->read_seek(s, ordinal, target, flags);
    return true;
}

bool ff_vive_sctl_read_range(uint64_t ctx, uint64_t ordinal, uint64_t lower, uint64_t target,
                             uint64_t upper, uint64_t flags, uint64_t *status)
{
    AVFormatContext *s = sc_ctx(ctx);
    *status = ffifmt(s->iformat)->read_seek2(s, ordinal, lower, target, upper, flags);
    return true;
}

bool ff_vive_sctl_binary_seek(uint64_t ctx, uint64_t ordinal, uint64_t target, uint64_t flags,
                              uint64_t *status)
{
    *status = ff_seek_frame_binary(sc_ctx(ctx), ordinal, target, flags);
    return true;
}

bool ff_vive_sctl_queue_pictures(uint64_t ctx, uint64_t *status)
{
    *status = avformat_queue_attached_pictures(sc_ctx(ctx));
    return true;
}

bool ff_vive_sctl_data_offset(uint64_t ctx, uint64_t *offset)
{
    *offset = ffformatcontext(sc_ctx(ctx))->data_offset;
    return true;
}

bool ff_vive_sctl_io_size(uint64_t ctx, uint64_t *size)
{
    *size = avio_size(sc_ctx(ctx)->pb);
    return true;
}

bool ff_vive_sctl_io_seek(uint64_t ctx, uint64_t offset, uint64_t *pos)
{
    *pos = avio_seek(sc_ctx(ctx)->pb, offset, SEEK_SET);
    return true;
}

bool ff_vive_sctl_repositioned(uint64_t ctx)
{
    sc_ctx(ctx)->io_repositioned = 1;
    return true;
}

bool ff_vive_sctl_find_index(uint64_t stream, uint64_t target, uint64_t flags, uint64_t *index)
{
    *index = av_index_search_timestamp(sc_stream(stream), target, flags);
    return true;
}

bool ff_vive_sctl_index_count(uint64_t stream, uint64_t *n)
{
    *n = ffstream(sc_stream(stream))->nb_index_entries;
    return true;
}

bool ff_vive_sctl_index_entry(uint64_t stream, uint64_t index, uint64_t *entry)
{
    *entry = (uintptr_t)&ffstream(sc_stream(stream))->index_entries[index];
    return true;
}

bool ff_vive_sctl_entry_position(uint64_t entry, uint64_t *pos)
{
    *pos = sc_entry(entry)->pos;
    return true;
}

bool ff_vive_sctl_entry_time(uint64_t entry, uint64_t *ticks)
{
    *ticks = sc_entry(entry)->timestamp;
    return true;
}

bool ff_vive_sctl_update_dts(uint64_t ctx, uint64_t stream, uint64_t ticks)
{
    avpriv_update_cur_dts(sc_ctx(ctx), sc_stream(stream), (int64_t)ticks);
    return true;
}

bool ff_vive_sctl_packet(uint64_t ctx, uint64_t *packet)
{
    *packet = (uintptr_t)ffformatcontext(sc_ctx(ctx))->pkt;
    return true;
}

bool ff_vive_sctl_read_packet(uint64_t ctx, uint64_t packet, uint64_t *status)
{
    *status = av_read_frame(sc_ctx(ctx), sc_packet(packet));
    return true;
}

bool ff_vive_sctl_packet_fields(uint64_t packet, uint64_t *ordinal, uint64_t *dts, uint64_t *flags)
{
    const AVPacket *p = sc_packet(packet);
    *ordinal = p->stream_index;
    *dts = p->dts;
    *flags = p->flags;
    return true;
}

bool ff_vive_sctl_unref_packet(uint64_t packet)
{
    av_packet_unref(sc_packet(packet));
    return true;
}

bool ff_vive_sctl_cd_graphics(uint64_t stream, uint64_t *yes)
{
    *yes = sc_stream(stream)->codecpar->codec_id == AV_CODEC_ID_CDGRAPHICS;
    return true;
}

bool ff_vive_sctl_missing_keys(uint64_t ctx, uint64_t count)
{
    av_log(sc_ctx(ctx), AV_LOG_ERROR, "seek_frame_generic failed as this stream seems to contain "
           "no keyframes after the target timestamp, %d non keyframes found\n", (int)count);
    return true;
}

bool ff_vive_sctl_flush_packets(uint64_t ctx)
{
    ff_flush_packet_queue(sc_ctx(ctx));
    return true;
}

bool ff_vive_sctl_get_parser(uint64_t stream, uint64_t *parser)
{
    *parser = (uintptr_t)ffstream(sc_stream(stream))->parser;
    return true;
}

bool ff_vive_sctl_close_parser(uint64_t stream, uint64_t parser)
{
    av_parser_close((AVCodecParserContext *)(uintptr_t)parser);
    ffstream(sc_stream(stream))->parser = NULL;
    return true;
}

bool ff_vive_sctl_first_dts(uint64_t stream, uint64_t *ticks)
{
    *ticks = ffstream(sc_stream(stream))->first_dts;
    return true;
}

bool ff_vive_sctl_reset_stream(uint64_t ctx, uint64_t stream, uint64_t missing, uint64_t current,
                               uint64_t *delays)
{
    FFStream *sti = ffstream(sc_stream(stream));
    sti->last_IP_pts = missing;
    sti->last_dts_for_order_check = missing;
    sti->cur_dts = current;
    sti->probe_packets = sc_ctx(ctx)->max_probe_packets;
    *delays = FF_ARRAY_ELEMS(sti->pts_buffer);
    return true;
}

bool ff_vive_sctl_set_delay(uint64_t stream, uint64_t i, uint64_t value)
{
    ffstream(sc_stream(stream))->pts_buffer[i] = value;
    return true;
}

bool ff_vive_sctl_skip_samples(uint64_t stream, uint64_t value)
{
    ffstream(sc_stream(stream))->skip_samples = value;
    return true;
}

bool ff_vive_sctl_interval_load(uint64_t slot, uint64_t *value)
{
    *value = *(int64_t *)(uintptr_t)slot;
    return true;
}

bool ff_vive_sctl_interval_store(uint64_t slot, uint64_t value)
{
    *(int64_t *)(uintptr_t)slot = value;
    return true;
}

int av_seek_frame(AVFormatContext *s, int stream_index, int64_t timestamp, int flags)
{
    uint64_t result;
    return vive_seek_control_frame((uintptr_t)s, stream_index, timestamp, flags, &result)
           ? (int)result : AVERROR_INVALIDDATA;
}

int avformat_seek_file(AVFormatContext *s, int stream_index, int64_t min_ts,
                       int64_t ts, int64_t max_ts, int flags)
{
    uint64_t result;
    return vive_seek_control_file((uintptr_t)s, stream_index, min_ts, ts, max_ts, flags, &result)
           ? (int)result : AVERROR_INVALIDDATA;
}

void ff_read_frame_flush(AVFormatContext *s)
{
    uint64_t result;
    vive_seek_control_flush((uintptr_t)s, &result);
}

int avformat_flush(AVFormatContext *s)
{
    ff_read_frame_flush(s);
    return 0;
}

void ff_rescale_interval(AVRational in, AVRational out, int64_t *lower, int64_t *target, int64_t *upper)
{
    vive_seek_control_rescale_interval(in.num, in.den, out.num, out.den,
                                       (uintptr_t)lower, (uintptr_t)target, (uintptr_t)upper);
}
