/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "pages_abi.h"

static AVFormatContext *op_format(uint64_t raw) { return (AVFormatContext *)(uintptr_t)raw; }
static OGGStreamContext *op_stream(uint64_t raw) { return (OGGStreamContext *)(uintptr_t)raw; }
static OGGPageList *op_node(uint64_t raw) { return (OGGPageList *)(uintptr_t)raw; }
static OGGPageList **op_link(uint64_t raw) { return (OGGPageList **)(uintptr_t)raw; }

static int op_codec_kind(enum AVCodecID codec)
{
    switch (codec) {
    case AV_CODEC_ID_FLAC:   return 0;
    case AV_CODEC_ID_SPEEX:  return 1;
    case AV_CODEC_ID_OPUS:   return 2;
    case AV_CODEC_ID_VP8:    return 3;
    case AV_CODEC_ID_VORBIS: return 4;
    case AV_CODEC_ID_THEORA: return 5;
    default:                 return 6;
    }
}

bool ff_vive_op_stream(uint64_t ctx, uint64_t stream, uint64_t *kind, uint64_t *shift,
                       uint64_t *vp8, uint64_t *last, uint64_t *num, uint64_t *den,
                       uint64_t *preferred, uint64_t *duration)
{
    OGGContext *ogg = op_format(ctx)->priv_data;
    OGGStreamContext *os = op_stream(stream);
    AVStream *st = op_format(ctx)->streams[os->page.stream_index];
    *kind = op_codec_kind(st->codecpar->codec_id);
    *shift = os->kfgshift;
    *vp8 = os->isvp8;
    *last = os->last_granule;
    *num = (int64_t)st->time_base.num;
    *den = (int64_t)st->time_base.den;
    *preferred = FFMAX(ogg->pref_size, 0);
    *duration = FFMAX(ogg->pref_duration, 0);
    return true;
}

bool ff_vive_op_state(uint64_t stream, uint64_t *size, uint64_t *count, uint64_t *granule, uint64_t *start)
{
    OGGPage *page = &op_stream(stream)->page;
    *size = page->size;
    *count = page->segments_count;
    *granule = page->granule;
    *start = page->start_granule;
    return true;
}

bool ff_vive_op_clone(uint64_t stream, uint64_t *node)
{
    OGGPageList *copy = av_mallocz(sizeof(*copy));
    if (copy)
        copy->page = op_stream(stream)->page;
    *node = (uintptr_t)copy;
    return true;
}

bool ff_vive_op_reset(uint64_t stream, uint64_t start)
{
    OGGStreamContext *os = op_stream(stream);
    os->page.start_granule = start;
    os->page.granule = -1;
    os->page.flags = os->page.segments_count = os->page.size = 0;
    os->page_count++;
    return true;
}

bool ff_vive_op_first_link(uint64_t ctx, uint64_t *slot)
{
    OGGContext *ogg = op_format(ctx)->priv_data;
    *slot = (uintptr_t)&ogg->page_list;
    return true;
}
bool ff_vive_op_load_link(uint64_t slot, uint64_t *node) { *node = (uintptr_t)*op_link(slot); return true; }
bool ff_vive_op_next_link(uint64_t node, uint64_t *slot) { *slot = (uintptr_t)&op_node(node)->next; return true; }
bool ff_vive_op_link(uint64_t slot, uint64_t node)
{
    op_node(node)->next = *op_link(slot);
    *op_link(slot) = op_node(node);
    return true;
}
bool ff_vive_op_release(uint64_t node, uint64_t *next)
{
    *next = (uintptr_t)op_node(node)->next;
    av_free(op_node(node));
    return true;
}
bool ff_vive_op_store_link(uint64_t slot, uint64_t node) { *op_link(slot) = op_node(node); return true; }

bool ff_vive_op_node_clock(uint64_t ctx, uint64_t node, uint64_t *granule, uint64_t *shift,
                           uint64_t *vp8, uint64_t *num, uint64_t *den)
{
    OGGPage *page = &op_node(node)->page;
    AVStream *st = op_format(ctx)->streams[page->stream_index];
    OGGStreamContext *os = st->priv_data;
    *granule = page->granule;
    *shift = os->kfgshift;
    *vp8 = os->isvp8;
    *num = (int64_t)st->time_base.num;
    *den = (int64_t)st->time_base.den;
    return true;
}

bool ff_vive_op_node_count(uint64_t ctx, uint64_t node, uint64_t *count)
{
    OGGStreamContext *os = op_format(ctx)->streams[op_node(node)->page.stream_index]->priv_data;
    *count = os->page_count;
    return true;
}

bool ff_vive_op_piece(uint64_t stream, const uint8_t *packet, size_t size, uint64_t remaining,
                      uint64_t flags, uint64_t granule, uint64_t *laces, uint64_t *consumed)
{
    OGGPage *p = &op_stream(stream)->page;
    if (!vive_ogg_mux_page_append(packet, size, p->segments, sizeof(p->segments),
                                  p->data, sizeof(p->data), p->segments_count, p->size,
                                  remaining, laces, consumed))
        return false;
    p->flags |= flags;
    p->granule = granule;
    p->size += *consumed;
    p->segments_count += *laces;
    return true;
}

bool ff_vive_op_emit(uint64_t ctx, uint64_t node, uint64_t flags)
{
    AVFormatContext *s = op_format(ctx);
    OGGPage *p = &op_node(node)->page;
    OGGStreamContext *os = s->streams[p->stream_index]->priv_data;
    uint8_t head[27 + 255];
    uint64_t size;
    if (!vive_ogg_mux_page_seal(head, sizeof(head), p->segments, p->segments_count, p->data, p->size,
                                os->serial_num, os->page_counter++, p->flags | flags, p->granule, &size))
        return false;
    avio_write(s->pb, head, size);
    avio_write(s->pb, p->data, p->size);
    avio_write_marker(s->pb, AV_NOPTS_VALUE, AVIO_DATA_MARKER_FLUSH_POINT);
    os->page_count--;
    return true;
}

static int ogg_buffer_data(AVFormatContext *s, AVStream *st, const uint8_t *data,
                           unsigned size, int64_t granule, int header)
{
    uint64_t status;
    return vive_ogg_mux_page_buffer((uintptr_t)s, (uintptr_t)st->priv_data, data, size, granule,
                                    header, &status) ? (int)status : AVERROR_EXTERNAL;
}
