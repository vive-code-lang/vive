/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "read_parser_abi.h"

static AVFormatContext *dp_ctx(uint64_t p) { return (AVFormatContext *)(uintptr_t)p; }
static AVStream *dp_stream(uint64_t p) { return (AVStream *)(uintptr_t)p; }
static FFStream *dp_ff(uint64_t p) { return ffstream(dp_stream(p)); }
static AVPacket *dp_pkt(uint64_t p) { return (AVPacket *)(uintptr_t)p; }
static AVCodecParserContext *dp_parser(uint64_t p) { return (AVCodecParserContext *)(uintptr_t)p; }
static const AVPacketSideData *dp_side(uint64_t p) { return (const AVPacketSideData *)(uintptr_t)p; }

bool ff_vive_rp_nomem(uint64_t *status)
{
    *status = AVERROR(ENOMEM);
    return true;
}

bool ff_vive_rp_state(uint64_t stream, uint64_t *parser, uint64_t *out, uint64_t *extra, uint64_t *length)
{
    FFStream *sti = dp_ff(stream);
    *parser = (uintptr_t)sti->parser;
    *out = (uintptr_t)sti->parse_pkt;
    *extra = (uintptr_t)sti->avctx->extradata;
    *length = sti->avctx->extradata_size;
    return true;
}

bool ff_vive_rp_source(uint64_t packet, uint64_t *data, uint64_t *size)
{
    const AVPacket *p = dp_pkt(packet);
    *data = (uintptr_t)p->data;
    *size = p->size;
    return true;
}

bool ff_vive_rp_times(uint64_t packet, uint64_t *pts, uint64_t *dts)
{
    const AVPacket *p = dp_pkt(packet);
    *pts = p->pts;
    *dts = p->dts;
    return true;
}

bool ff_vive_rp_parser_flags(uint64_t parser, uint64_t *flags)
{
    *flags = dp_parser(parser)->flags;
    return true;
}

bool ff_vive_rp_codec(uint64_t stream, uint64_t *id, uint64_t *kind)
{
    const AVCodecParameters *p = dp_stream(stream)->codecpar;
    *id = p->codec_id;
    *kind = p->codec_type;
    return true;
}

bool ff_vive_rp_fields(uint64_t ctx, uint64_t stream, uint64_t parser, uint64_t packet, uint64_t dts, uint64_t pts)
{
    compute_pkt_fields(dp_ctx(ctx), dp_stream(stream), dp_parser(parser), dp_pkt(packet), (int64_t)dts, (int64_t)pts);
    return true;
}

bool ff_vive_rp_enqueue(uint64_t ctx, uint64_t packet, uint64_t *status)
{
    *status = avpriv_packet_list_put(&ff_fc_internal(dp_ctx(ctx))->parse_queue, dp_pkt(packet), NULL, 0);
    return true;
}

bool ff_vive_rp_side_count(uint64_t packet, uint64_t *count)
{
    *count = dp_pkt(packet)->side_data_elems;
    return true;
}

bool ff_vive_rp_lookup_extra(uint64_t packet, uint64_t *sd)
{
    const AVPacket *p = dp_pkt(packet);
    *sd = (uintptr_t)av_packet_side_data_get(p->side_data, p->side_data_elems, AV_PKT_DATA_NEW_EXTRADATA);
    return true;
}

bool ff_vive_rp_valid_extra(uint64_t size, uint64_t flush)
{
    av_assert1(size && !flush);
    return true;
}

bool ff_vive_rp_extra_data(uint64_t sd, uint64_t *data, uint64_t *size)
{
    *data = (uintptr_t)dp_side(sd)->data;
    *size = dp_side(sd)->size;
    return true;
}

bool ff_vive_rp_set_extra(uint64_t stream, uint64_t data, uint64_t size)
{
    AVCodecContext *c = dp_ff(stream)->avctx;
    c->extradata = (uint8_t *)(uintptr_t)data;
    c->extradata_size = size;
    return true;
}

bool ff_vive_rp_split(uint64_t stream, uint64_t parser, uint64_t src, uint64_t out, uint64_t data, uint64_t size, uint64_t *count)
{
    AVPacket *p = dp_pkt(src);
    AVPacket *frame = dp_pkt(out);
    *count = av_parser_parse2(dp_parser(parser), dp_ff(stream)->avctx, &frame->data, &frame->size,
                              (const uint8_t *)(uintptr_t)data, size, p->pts, p->dts, p->pos);
    return true;
}

bool ff_vive_rp_clear_times(uint64_t packet)
{
    AVPacket *p = dp_pkt(packet);
    p->pts = p->dts = AV_NOPTS_VALUE;
    p->pos = -1;
    return true;
}

bool ff_vive_rp_valid_consumed(uint64_t data, uint64_t used)
{
    av_assert1(data || !used);
    return true;
}

bool ff_vive_rp_side_list(uint64_t packet, uint64_t *list)
{
    *list = (uintptr_t)dp_pkt(packet)->side_data;
    return true;
}

bool ff_vive_rp_attach_side(uint64_t out, uint64_t packet)
{
    AVPacket *o = dp_pkt(out), *p = dp_pkt(packet);
    o->side_data = p->side_data;
    o->side_data_elems = p->side_data_elems;
    return true;
}

bool ff_vive_rp_side_at(uint64_t packet, uint64_t index, uint64_t *kind, uint64_t *size, uint64_t *source)
{
    const AVPacketSideData *sd = &dp_pkt(packet)->side_data[index];
    *kind = sd->type;
    *size = sd->size;
    *source = (uintptr_t)sd->data;
    return true;
}

bool ff_vive_rp_add_side(uint64_t packet, uint64_t kind, uint64_t size, uint64_t *dest)
{
    *dest = (uintptr_t)av_packet_new_side_data(dp_pkt(packet), kind, size);
    return true;
}

bool ff_vive_rp_copy(uint64_t dest, uint64_t source, uint64_t size)
{
    memcpy((uint8_t *)(uintptr_t)dest, (const uint8_t *)(uintptr_t)source, size);
    return true;
}

bool ff_vive_rp_detach_side(uint64_t packet)
{
    AVPacket *p = dp_pkt(packet);
    p->side_data = NULL;
    p->side_data_elems = 0;
    return true;
}

bool ff_vive_rp_ownership(uint64_t packet, uint64_t *buffer, uint64_t *data)
{
    *buffer = (uintptr_t)dp_pkt(packet)->buf;
    *data = (uintptr_t)dp_pkt(packet)->data;
    return true;
}

bool ff_vive_rp_reference(uint64_t out, uint64_t buffer, uint64_t *ref)
{
    *ref = (uintptr_t)(dp_pkt(out)->buf = av_buffer_ref((AVBufferRef *)(uintptr_t)buffer));
    return true;
}

bool ff_vive_rp_retain(uint64_t out, uint64_t *status)
{
    *status = av_packet_make_refcounted(dp_pkt(out));
    return true;
}

bool ff_vive_rp_timing(uint64_t parser, uint64_t stream, uint64_t packet, uint64_t *complete, uint64_t *source, uint64_t *samples, uint64_t *rate, uint64_t *num, uint64_t *den)
{
    const AVCodecParserContext *p = dp_parser(parser);
    AVStream *st = dp_stream(stream);
    *complete = p->flags & PARSER_FLAG_COMPLETE_FRAMES;
    *source = dp_pkt(packet)->duration;
    *samples = p->duration;
    *rate = ffstream(st)->avctx->sample_rate;
    *num = st->time_base.num;
    *den = st->time_base.den;
    return true;
}

bool ff_vive_rp_parser_fields(uint64_t stream, uint64_t parser, uint64_t *index, uint64_t *pts, uint64_t *dts, uint64_t *pos, uint64_t *offset, uint64_t *need, uint64_t *key, uint64_t *picture)
{
    const AVCodecParserContext *p = dp_parser(parser);
    *index = dp_stream(stream)->index;
    *pts = p->pts;
    *dts = p->dts;
    *pos = p->pos;
    *offset = p->frame_offset;
    *need = dp_ff(stream)->need_parsing;
    *key = p->key_frame;
    *picture = p->pict_type;
    return true;
}

bool ff_vive_rp_flags(uint64_t packet, uint64_t *flags)
{
    *flags = dp_pkt(packet)->flags;
    return true;
}

bool ff_vive_rp_write_fields(uint64_t packet, uint64_t duration, uint64_t index, uint64_t pts, uint64_t dts, uint64_t pos, uint64_t flags)
{
    AVPacket *p = dp_pkt(packet);
    p->duration = (int64_t)duration;
    p->stream_index = index;
    p->pts = (int64_t)pts;
    p->dts = (int64_t)dts;
    p->pos = (int64_t)pos;
    p->flags |= flags;
    return true;
}

bool ff_vive_rp_close(uint64_t stream, uint64_t parser)
{
    av_parser_close(dp_parser(parser));
    dp_ff(stream)->parser = NULL;
    return true;
}

bool ff_vive_rp_unref(uint64_t packet)
{
    av_packet_unref(dp_pkt(packet));
    return true;
}

static int parse_packet(AVFormatContext *s, AVPacket *pkt, int index, int flush)
{
    uint64_t status;
    return vive_demux_read_parser_packet((uintptr_t)s, (uintptr_t)pkt,
                                         (uintptr_t)s->streams[index], flush, &status)
           ? (int)status : AVERROR_INVALIDDATA;
}
