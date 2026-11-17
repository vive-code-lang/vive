/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "extradata_abi.h"

static FFStream *xd_stream(uint64_t stream) { return ffstream((AVStream *)(uintptr_t)stream); }
static AVPacket *xd_packet(uint64_t packet) { return (AVPacket *)(uintptr_t)packet; }
static AVCodecParameters *xd_par(uint64_t par) { return (AVCodecParameters *)(uintptr_t)par; }

bool ff_vive_xd_lookup(uint64_t *filter)
{
    *filter = (uintptr_t)av_bsf_get_by_name("extract_extradata");
    return true;
}

bool ff_vive_xd_ids(uint64_t filter, uint64_t *ids)
{
    *ids = (uintptr_t)((const AVBitStreamFilter *)(uintptr_t)filter)->codec_ids;
    return true;
}

bool ff_vive_xd_id(uint64_t ids, uint64_t index, uint64_t *id)
{
    *id = ((const enum AVCodecID *)(uintptr_t)ids)[index];
    return true;
}

bool ff_vive_xd_codec(uint64_t stream, uint64_t *id)
{
    *id = ((AVStream *)(uintptr_t)stream)->codecpar->codec_id;
    return true;
}

bool ff_vive_xd_bsf_free(uint64_t stream)
{
    av_bsf_free(&xd_stream(stream)->extract_extradata.bsf);
    return true;
}

bool ff_vive_xd_bsf_alloc(uint64_t stream, uint64_t filter, uint64_t *status)
{
    *status = av_bsf_alloc((const AVBitStreamFilter *)(uintptr_t)filter, &xd_stream(stream)->extract_extradata.bsf);
    return true;
}

bool ff_vive_xd_copy_input(uint64_t stream, uint64_t *status)
{
    AVStream *st = (AVStream *)(uintptr_t)stream;
    *status = avcodec_parameters_copy(ffstream(st)->extract_extradata.bsf->par_in, st->codecpar);
    return true;
}

bool ff_vive_xd_time_base(uint64_t stream)
{
    AVStream *st = (AVStream *)(uintptr_t)stream;
    ffstream(st)->extract_extradata.bsf->time_base_in = st->time_base;
    return true;
}

bool ff_vive_xd_init(uint64_t stream, uint64_t *status)
{
    *status = av_bsf_init(xd_stream(stream)->extract_extradata.bsf);
    return true;
}

bool ff_vive_xd_mark(uint64_t stream)
{
    xd_stream(stream)->extract_extradata.inited = 1;
    return true;
}

bool ff_vive_xd_state(uint64_t stream, uint64_t *ready, uint64_t *bsf)
{
    FFStream *sti = xd_stream(stream);
    *ready = sti->extract_extradata.inited;
    *bsf = (uintptr_t)sti->extract_extradata.bsf;
    return true;
}

bool ff_vive_xd_scratch(uint64_t context, uint64_t *packet)
{
    *packet = (uintptr_t)((FFFormatContext *)(uintptr_t)context)->parse_pkt;
    return true;
}

bool ff_vive_xd_ref(uint64_t to, uint64_t from, uint64_t *status)
{
    *status = av_packet_ref(xd_packet(to), xd_packet(from));
    return true;
}

bool ff_vive_xd_unref(uint64_t packet)
{
    av_packet_unref(xd_packet(packet));
    return true;
}

bool ff_vive_xd_send(uint64_t filter, uint64_t packet, uint64_t *status)
{
    *status = av_bsf_send_packet((AVBSFContext *)(uintptr_t)filter, xd_packet(packet));
    return true;
}

bool ff_vive_xd_receive(uint64_t filter, uint64_t packet, uint64_t *status)
{
    *status = av_bsf_receive_packet((AVBSFContext *)(uintptr_t)filter, xd_packet(packet));
    return true;
}

bool ff_vive_xd_attached(uint64_t stream, uint64_t *extra)
{
    *extra = (uintptr_t)xd_stream(stream)->avctx->extradata;
    return true;
}

bool ff_vive_xd_sides(uint64_t packet, uint64_t *count)
{
    *count = xd_packet(packet)->side_data_elems;
    return true;
}

bool ff_vive_xd_side(uint64_t packet, uint64_t index, uint64_t *kind)
{
    *kind = xd_packet(packet)->side_data[index].type;
    return true;
}

bool ff_vive_xd_transfer(uint64_t stream, uint64_t packet, uint64_t index)
{
    AVPacketSideData *side = &xd_packet(packet)->side_data[index];
    AVCodecContext *avctx = xd_stream(stream)->avctx;
    avctx->extradata = side->data;
    avctx->extradata_size = side->size;
    side->data = NULL;
    side->size = 0;
    return true;
}

bool ff_vive_xd_errors(uint64_t *nomem, uint64_t *again, uint64_t *eof)
{
    *nomem = AVERROR(ENOMEM);
    *again = AVERROR(EAGAIN);
    *eof = AVERROR_EOF;
    return true;
}

bool ff_vive_xd_par_alloc(uint64_t *par)
{
    *par = (uintptr_t)avcodec_parameters_alloc();
    return true;
}

bool ff_vive_xd_par_copy(uint64_t to, uint64_t from, uint64_t *status)
{
    *status = avcodec_parameters_copy(xd_par(to), xd_par(from));
    return true;
}

bool ff_vive_xd_par_read(uint64_t par, uint64_t codec, uint64_t *status)
{
    *status = avcodec_parameters_from_context(xd_par(par), (const AVCodecContext *)(uintptr_t)codec);
    return true;
}

bool ff_vive_xd_par_free(uint64_t par)
{
    AVCodecParameters *p = xd_par(par);
    avcodec_parameters_free(&p);
    return true;
}

bool ff_vive_xd_colors(uint64_t par, uint64_t *range, uint64_t *primaries, uint64_t *trc, uint64_t *space, uint64_t *chroma)
{
    const AVCodecParameters *p = xd_par(par);
    *range = p->color_range;
    *primaries = p->color_primaries;
    *trc = p->color_trc;
    *space = p->color_space;
    *chroma = p->chroma_location;
    return true;
}

bool ff_vive_xd_range(uint64_t par, uint64_t range)
{
    xd_par(par)->color_range = range;
    return true;
}

bool ff_vive_xd_color(uint64_t par, uint64_t primaries, uint64_t trc, uint64_t space)
{
    AVCodecParameters *p = xd_par(par);
    p->color_primaries = primaries;
    p->color_trc = trc;
    p->color_space = space;
    return true;
}

bool ff_vive_xd_chroma(uint64_t par, uint64_t chroma)
{
    xd_par(par)->chroma_location = chroma;
    return true;
}

static int extract_extradata(FFFormatContext *si, AVStream *st, const AVPacket *pkt)
{
    uint64_t err;
    bool ok = vive_demux_extra_extract((uintptr_t)si, (uintptr_t)st, (uintptr_t)pkt, &err);
    av_assert0(ok);
    return (int)err;
}

static int parameters_from_context(AVFormatContext *ic, AVCodecParameters *par, const AVCodecContext *avctx)
{
    uint64_t err;
    bool ok = vive_demux_extra_parameters((uintptr_t)par, (uintptr_t)avctx, &err);
    av_assert0(ok);
    return (int)err;
}
