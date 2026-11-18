/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "read_abi.h"

static int extract_extradata(FFFormatContext *si, AVStream *st, const AVPacket *pkt);

static AVFormatContext *dr_ctx(uint64_t p) { return (AVFormatContext *)(uintptr_t)p; }
static AVStream *dr_stream(uint64_t p) { return (AVStream *)(uintptr_t)p; }
static FFStream *dr_ff(uint64_t p) { return ffstream(dr_stream(p)); }
static AVPacket *dr_pkt(uint64_t p) { return (AVPacket *)(uintptr_t)p; }
static AVCodecContext *dr_codec(uint64_t p) { return (AVCodecContext *)(uintptr_t)p; }
static AVCodecParameters *dr_par(uint64_t p) { return (AVCodecParameters *)(uintptr_t)p; }
static PacketListEntry *dr_entry(uint64_t p) { return (PacketListEntry *)(uintptr_t)p; }

bool ff_vive_rd_errors(uint64_t *nomem, uint64_t *again, uint64_t *eof, uint64_t *nooption)
{
    *nomem = AVERROR(ENOMEM);
    *again = AVERROR(EAGAIN);
    *eof = AVERROR_EOF;
    *nooption = AVERROR_OPTION_NOT_FOUND;
    return true;
}

bool ff_vive_rd_codec_state(uint64_t stream, uint64_t *old, uint64_t *codec, uint64_t *current, uint64_t *wanted)
{
    AVCodecContext *c = dr_ff(stream)->avctx;
    *old = (uintptr_t)c;
    *codec = (uintptr_t)c->codec;
    *current = c->codec_id;
    *wanted = dr_stream(stream)->codecpar->codec_id;
    return true;
}

bool ff_vive_rd_decoder(uint64_t id, uint64_t *codec)
{
    *codec = (uintptr_t)avcodec_find_decoder(id);
    return true;
}

bool ff_vive_rd_alloc_codec(uint64_t codec, uint64_t *fresh)
{
    *fresh = (uintptr_t)avcodec_alloc_context3((const AVCodec *)(uintptr_t)codec);
    return true;
}

bool ff_vive_rd_alloc_par(uint64_t *par)
{
    *par = (uintptr_t)avcodec_parameters_alloc();
    return true;
}

bool ff_vive_rd_from_codec(uint64_t par, uint64_t old, uint64_t *status)
{
    *status = avcodec_parameters_from_context(dr_par(par), dr_codec(old));
    return true;
}

bool ff_vive_rd_to_codec(uint64_t fresh, uint64_t par, uint64_t *status)
{
    *status = avcodec_parameters_to_context(dr_codec(fresh), dr_par(par));
    return true;
}

bool ff_vive_rd_copy_timebase(uint64_t fresh, uint64_t old)
{
    dr_codec(fresh)->pkt_timebase = dr_codec(old)->pkt_timebase;
    return true;
}

bool ff_vive_rd_replace_codec(uint64_t stream, uint64_t fresh)
{
    FFStream *sti = dr_ff(stream);
    avcodec_free_context(&sti->avctx);
    sti->avctx = dr_codec(fresh);
    return true;
}

bool ff_vive_rd_free_codec(uint64_t fresh)
{
    AVCodecContext *ctx = dr_codec(fresh);
    avcodec_free_context(&ctx);
    return true;
}

bool ff_vive_rd_free_par(uint64_t par)
{
    AVCodecParameters *p = dr_par(par);
    avcodec_parameters_free(&p);
    return true;
}

bool ff_vive_rd_flags(uint64_t ctx, uint64_t *flags, uint64_t *debug, uint64_t *format)
{
    AVFormatContext *s = dr_ctx(ctx);
    *flags = s->flags;
    *debug = s->debug;
    *format = s->iformat->flags;
    return true;
}

bool ff_vive_rd_parse_head(uint64_t ctx, uint64_t *head)
{
    *head = (uintptr_t)ff_fc_internal(dr_ctx(ctx))->parse_queue.head;
    return true;
}

bool ff_vive_rd_read(uint64_t ctx, uint64_t packet, uint64_t *status)
{
    *status = ff_read_packet(dr_ctx(ctx), dr_pkt(packet));
    return true;
}

bool ff_vive_rd_parse_state(uint64_t stream, uint64_t *parser, uint64_t *need, uint64_t *discard, uint64_t *index)
{
    AVStream *st = dr_stream(stream);
    *parser = (uintptr_t)ffstream(st)->parser;
    *need = ffstream(st)->need_parsing;
    *discard = st->discard;
    *index = st->index;
    return true;
}

bool ff_vive_rd_parse(uint64_t ctx, uint64_t packet, uint64_t index, uint64_t flush, uint64_t *status)
{
    *status = parse_packet(dr_ctx(ctx), dr_pkt(packet), index, flush);
    return true;
}

bool ff_vive_rd_packet_fields(uint64_t packet, uint64_t *index, uint64_t *pts, uint64_t *dts, uint64_t *flags)
{
    const AVPacket *p = dr_pkt(packet);
    *index = p->stream_index;
    *pts = p->pts;
    *dts = p->dts;
    *flags = p->flags;
    return true;
}

bool ff_vive_rd_duration(uint64_t packet, uint64_t *ticks)
{
    *ticks = dr_pkt(packet)->duration;
    return true;
}

bool ff_vive_rd_mark_packet(uint64_t stream)
{
    dr_stream(stream)->event_flags |= AVSTREAM_EVENT_FLAG_NEW_PACKETS;
    return true;
}

bool ff_vive_rd_new_extra(uint64_t packet, uint64_t *present)
{
    const AVPacket *p = dr_pkt(packet);
    *present = !!av_packet_side_data_get(p->side_data, p->side_data_elems, AV_PKT_DATA_NEW_EXTRADATA);
    return true;
}

bool ff_vive_rd_mark_update(uint64_t stream)
{
    dr_ff(stream)->need_context_update = 1;
    return true;
}

bool ff_vive_rd_codec_extra(uint64_t stream, uint64_t *present)
{
    *present = (uintptr_t)dr_ff(stream)->avctx->extradata;
    return true;
}

bool ff_vive_rd_reset_extract(uint64_t stream)
{
    dr_ff(stream)->extract_extradata.inited = 0;
    return true;
}

bool ff_vive_rd_extract(uint64_t ctx, uint64_t stream, uint64_t packet, uint64_t *status)
{
    *status = extract_extradata(ffformatcontext(dr_ctx(ctx)), dr_stream(stream), dr_pkt(packet));
    return true;
}

bool ff_vive_rd_unref(uint64_t packet)
{
    av_packet_unref(dr_pkt(packet));
    return true;
}

bool ff_vive_rd_log_invalid(uint64_t ctx, uint64_t packet)
{
    const AVPacket *p = dr_pkt(packet);
    av_log(dr_ctx(ctx), AV_LOG_WARNING, "Invalid timestamps stream=%d, pts=%s, dts=%s, size=%d\n",
           p->stream_index, av_ts2str(p->pts), av_ts2str(p->dts), p->size);
    return true;
}

bool ff_vive_rd_log_frame(uint64_t ctx, uint64_t packet, uint64_t done)
{
    const AVPacket *p = dr_pkt(packet);
    #define VIVE_READ_STAMPS " stream=%d, pts=%s, dts=%s, size=%d, duration=%"PRId64", flags=%d\n"
    av_log(dr_ctx(ctx), AV_LOG_DEBUG, done ? "read_frame_internal" VIVE_READ_STAMPS : "ff_read_packet" VIVE_READ_STAMPS,
           p->stream_index, av_ts2str(p->pts), av_ts2str(p->dts), p->size, p->duration, p->flags);
    #undef VIVE_READ_STAMPS
    return true;
}

bool ff_vive_rd_new_parser(uint64_t stream, uint64_t *parser)
{
    AVStream *st = dr_stream(stream);
    *parser = (uintptr_t)(ffstream(st)->parser = av_parser_init(st->codecpar->codec_id));
    return true;
}

bool ff_vive_rd_no_parser(uint64_t ctx, uint64_t stream)
{
    av_log(dr_ctx(ctx), AV_LOG_VERBOSE, "parser not found for codec %s, packets or times may be invalid.\n",
           avcodec_get_name(dr_stream(stream)->codecpar->codec_id));
    return true;
}

bool ff_vive_rd_disable_parser(uint64_t stream)
{
    dr_ff(stream)->need_parsing = AVSTREAM_PARSE_NONE;
    return true;
}

bool ff_vive_rd_parser_flag(uint64_t parser, uint64_t flag)
{
    ((AVCodecParserContext *)(uintptr_t)parser)->flags |= flag;
    return true;
}

bool ff_vive_rd_compute_fields(uint64_t ctx, uint64_t stream, uint64_t packet, uint64_t missing)
{
    compute_pkt_fields(dr_ctx(ctx), dr_stream(stream), NULL, dr_pkt(packet), (int64_t)missing, (int64_t)missing);
    return true;
}

bool ff_vive_rd_reduce(uint64_t ctx, uint64_t stream)
{
    ff_reduce_index(dr_ctx(ctx), dr_stream(stream)->index);
    return true;
}

bool ff_vive_rd_index_key(uint64_t stream, uint64_t packet)
{
    const AVPacket *p = dr_pkt(packet);
    av_add_index_entry(dr_stream(stream), p->pos, p->dts, 0, 0, AVINDEX_KEYFRAME);
    return true;
}

bool ff_vive_rd_copy_rates(uint64_t stream)
{
    AVStream *st = dr_stream(stream);
    st->codecpar->sample_rate = ffstream(st)->avctx->sample_rate;
    st->codecpar->bit_rate = ffstream(st)->avctx->bit_rate;
    return true;
}

bool ff_vive_rd_copy_layout(uint64_t stream, uint64_t *status)
{
    AVStream *st = dr_stream(stream);
    *status = av_channel_layout_copy(&st->codecpar->ch_layout, &ffstream(st)->avctx->ch_layout);
    return true;
}

bool ff_vive_rd_copy_id(uint64_t stream)
{
    dr_stream(stream)->codecpar->codec_id = dr_ff(stream)->avctx->codec_id;
    return true;
}

bool ff_vive_rd_found_key(uint64_t stream)
{
    dr_ff(stream)->skip_to_keyframe = 0;
    return true;
}

bool ff_vive_rd_await_key(uint64_t stream, uint64_t *skip)
{
    *skip = dr_ff(stream)->skip_to_keyframe;
    return true;
}

bool ff_vive_rd_dequeue_parsed(uint64_t ctx, uint64_t packet, uint64_t *status)
{
    *status = avpriv_packet_list_get(&ff_fc_internal(dr_ctx(ctx))->parse_queue, dr_pkt(packet));
    return true;
}

bool ff_vive_rd_padding(uint64_t stream, uint64_t *first, uint64_t *last, uint64_t *start, uint64_t *skip)
{
    const FFStream *sti = dr_ff(stream);
    *first = sti->first_discard_sample;
    *last = sti->last_discard_sample;
    *start = sti->start_skip_samples;
    *skip = sti->skip_samples;
    return true;
}

bool ff_vive_rd_samples(uint64_t stream, uint64_t ticks, uint64_t *count)
{
    *count = ts_to_samples(dr_stream(stream), (int64_t)ticks);
    return true;
}

bool ff_vive_rd_set_skip(uint64_t stream, uint64_t count)
{
    dr_ff(stream)->skip_samples = count;
    return true;
}

bool ff_vive_rd_skip_side(uint64_t packet, uint64_t *data)
{
    *data = (uintptr_t)av_packet_new_side_data(dr_pkt(packet), AV_PKT_DATA_SKIP_SAMPLES, 10);
    return true;
}

bool ff_vive_rd_little32(uint64_t data, uint64_t offset, uint64_t value)
{
    AV_WL32((uint8_t *)(uintptr_t)data + offset, value);
    return true;
}

bool ff_vive_rd_log_skip(uint64_t ctx, uint64_t skip, uint64_t discard)
{
    av_log(dr_ctx(ctx), AV_LOG_DEBUG, "demuxer injecting skip %u / discard %u\n",
           (unsigned)skip, (unsigned)discard);
    return true;
}

bool ff_vive_rd_metafree(uint64_t ctx, uint64_t *value)
{
    *value = ff_fc_internal(dr_ctx(ctx))->metafree;
    return true;
}

bool ff_vive_rd_query_tags(uint64_t ctx, uint64_t *status, uint64_t *tags)
{
    AVDictionary *metadata = NULL;
    *status = av_opt_get_dict_val(dr_ctx(ctx), "metadata", AV_OPT_SEARCH_CHILDREN, &metadata);
    *tags = (uintptr_t)metadata;
    return true;
}

bool ff_vive_rd_updated_tags(uint64_t ctx)
{
    dr_ctx(ctx)->event_flags |= AVFMT_EVENT_FLAG_METADATA_UPDATED;
    return true;
}

bool ff_vive_rd_copy_tags(uint64_t ctx, uint64_t tags)
{
    av_dict_copy(&dr_ctx(ctx)->metadata, (AVDictionary *)(uintptr_t)tags, 0);
    return true;
}

bool ff_vive_rd_free_tags(uint64_t tags)
{
    AVDictionary *metadata = (AVDictionary *)(uintptr_t)tags;
    av_dict_free(&metadata);
    return true;
}

bool ff_vive_rd_clear_tags(uint64_t ctx)
{
    av_opt_set_dict_val(dr_ctx(ctx), "metadata", NULL, AV_OPT_SEARCH_CHILDREN);
    return true;
}

bool ff_vive_rd_set_metafree(uint64_t ctx, uint64_t value)
{
    ff_fc_internal(dr_ctx(ctx))->metafree = value;
    return true;
}

bool ff_vive_rd_io_status(uint64_t ctx, uint64_t *error)
{
    AVIOContext *pb = dr_ctx(ctx)->pb;
    *error = pb ? pb->error : 0;
    return true;
}

bool ff_vive_rd_buffered(uint64_t ctx, uint64_t *head)
{
    *head = (uintptr_t)ffformatcontext(dr_ctx(ctx))->packet_buffer.head;
    return true;
}

bool ff_vive_rd_entry(uint64_t node, uint64_t *packet, uint64_t *next)
{
    PacketListEntry *e = dr_entry(node);
    *packet = (uintptr_t)&e->pkt;
    *next = (uintptr_t)e->next;
    return true;
}

bool ff_vive_rd_drain(uint64_t ctx, uint64_t packet, uint64_t *status)
{
    *status = avpriv_packet_list_get(&ffformatcontext(dr_ctx(ctx))->packet_buffer, dr_pkt(packet));
    return true;
}

bool ff_vive_rd_buffer(uint64_t ctx, uint64_t packet, uint64_t *status)
{
    *status = avpriv_packet_list_put(&ffformatcontext(dr_ctx(ctx))->packet_buffer, dr_pkt(packet), NULL, 0);
    return true;
}

bool ff_vive_rd_timestamp_bits(uint64_t stream, uint64_t *bits)
{
    *bits = dr_stream(stream)->pts_wrap_bits;
    return true;
}

bool ff_vive_rd_set_pts(uint64_t packet, uint64_t value)
{
    dr_pkt(packet)->pts = (int64_t)value;
    return true;
}

bool ff_vive_rd_set_times(uint64_t packet, uint64_t pts, uint64_t dts)
{
    AVPacket *p = dr_pkt(packet);
    p->pts = (int64_t)pts;
    p->dts = (int64_t)dts;
    return true;
}

static int codec_close(FFStream *sti)
{
    uint64_t status;
    return vive_demux_read_close_codec((uintptr_t)&sti->pub, &status) ? (int)status : AVERROR_INVALIDDATA;
}

static int read_frame_internal(AVFormatContext *s, AVPacket *pkt)
{
    uint64_t status;
    return vive_demux_read_internal((uintptr_t)s, (uintptr_t)pkt, &status) ? (int)status : AVERROR_INVALIDDATA;
}

int av_read_frame(AVFormatContext *s, AVPacket *pkt)
{
    uint64_t status;
    return vive_demux_read_frame((uintptr_t)s, (uintptr_t)pkt, &status) ? (int)status : AVERROR_INVALIDDATA;
}
